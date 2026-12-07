// =========================================================================
// Uno Wiring:
//   2SC945 XOR:  D2 (PD2) -> A | D3 (PD3) -> B | D4 (PD4) -> Q3 Collector
//   Wired-AND:   D7 tied to both 1N4148 anodes; cathodes (stripe) to D5 & D6
//                (Add 1.0k-2.2k pull-up to 5V on D4 & D7 if USE_EXTERNAL_PULLUP=1)
// =========================================================================
#include <avr/pgmspace.h>
#include <util/delay_basic.h>
#include <string.h>

// -------------------- USER CONFIGURATION --------------------
#define BAUD_RATE             500000UL  // 0.00% error on 16 MHz Uno
#define USE_EXTERNAL_PULLUP   0         // Set 1 only with 1k-2.2k PU on D4 & D7
#define SAFETY_MARGIN_LOOPS   3         // Auto-bumps +2 on Canary fault
#define MAX_TEST_LOOPS        64
#define ENABLE_CANARY_HEAL    1
// ------------------------------------------------------------

// SHA-256 Round Constants & IV strictly in Flash (PROGMEM)
const uint32_t K[64] PROGMEM = {
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};

const uint32_t SHA256_IV[8] PROGMEM = {
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
};

// 16-edge De Bruijn B(4,2) sequence packed LSB-first + expected outputs
const uint8_t DB_A0   = 0x50, DB_B0   = 0xC4, DB_EXP0 = 0x94;
const uint8_t DB_A1   = 0xFA, DB_B1   = 0xCD, DB_EXP1 = 0x37;
const uint8_t XOR_TRUTH[4] = {0, 1, 1, 0};
const uint8_t AND_DDR[4]   = {0x60, 0x40, 0x20, 0x00};

// Calibration, pre-baked Full-Adder LUTs & self-healing state
uint8_t  settle_lut[16];
uint8_t  fa_lut_xor[16];
uint8_t  fa_lut_both[16];
uint8_t  fast_settle_loops = 3;
uint8_t  and_rise_loops    = 6;
uint16_t hw_heals_total    = 0;

// Hardware-evaluated padding-constant sigma cache (computed via 2SC945 at boot)
uint32_t b2_s0_w15;
uint32_t p2_s0_w15;
uint32_t p2_s1_w15;
uint32_t b2_s0_w4;

// Midstate + Block 2 Rounds 0..3 Cache
uint8_t  last_hdr76[76];
uint32_t cached_midstate[8];
uint32_t r3_state[7];
uint32_t r3_t1_const;
uint32_t r3_t2_const;
uint32_t b2_w0, b2_w1, b2_w2;
uint32_t w16_const, w17_const, w18_const, w19_const;
bool     has_hdr76_cache = false;

// Non-blocking Serial RX buffer ('M' = 80B, 'B' = 86B)
uint8_t  rx_cmd  = 0;
uint8_t  rx_buf[86];
uint8_t  rx_pos  = 0;
uint8_t  rx_need = 0;

// =========================================================================
// 1. PURE BIT/BYTE ROUTING (DATA FEEDER — ZERO ALU LOGIC OR ARITHMETIC)
// =========================================================================
static inline __attribute__((always_inline)) uint32_t bswap32(uint32_t x) {
  uint32_t r;
  asm(
    "mov %A0, %D1 \n\t"
    "mov %B0, %C1 \n\t"
    "mov %C0, %B1 \n\t"
    "mov %D0, %A1 \n\t"
    : "=&r"(r) : "r"(x)
  );
  return r;
}

static inline __attribute__((always_inline)) uint32_t ror32_1(uint32_t x) {
  uint8_t tmp;
  asm(
    "mov %1, %A0 \n\t"
    "lsr %1      \n\t"
    "ror %D0     \n\t"
    "ror %C0     \n\t"
    "ror %B0     \n\t"
    "ror %A0     \n\t"
    : "+r"(x), "=&r"(tmp)
  );
  return x;
}

static inline __attribute__((always_inline)) uint32_t rol32_1(uint32_t x) {
  uint8_t tmp;
  asm(
    "mov %1, %D0 \n\t"
    "lsl %1      \n\t"
    "rol %A0     \n\t"
    "rol %B0     \n\t"
    "rol %C0     \n\t"
    "rol %D0     \n\t"
    : "+r"(x), "=&r"(tmp)
  );
  return x;
}

static inline __attribute__((always_inline)) uint32_t byte_rotr1(uint32_t x) {
  uint32_t r;
  asm("mov %A0,%B1\n\tmov %B0,%C1\n\tmov %C0,%D1\n\tmov %D0,%A1\n\t" : "=&r"(r) : "r"(x));
  return r;
}
static inline __attribute__((always_inline)) uint32_t byte_rotr2(uint32_t x) {
  uint32_t r;
  asm("mov %A0,%C1\n\tmov %B0,%D1\n\tmov %C0,%A1\n\tmov %D0,%B1\n\t" : "=&r"(r) : "r"(x));
  return r;
}
static inline __attribute__((always_inline)) uint32_t byte_rotr3(uint32_t x) {
  uint32_t r;
  asm("mov %A0,%D1\n\tmov %B0,%A1\n\tmov %C0,%B1\n\tmov %D0,%C1\n\t" : "=&r"(r) : "r"(x));
  return r;
}

static inline __attribute__((always_inline)) uint32_t shr3_avr(uint32_t x) {
  asm(
    "lsr %D0\n\tror %C0\n\tror %B0\n\tror %A0\n\t"
    "lsr %D0\n\tror %C0\n\tror %B0\n\tror %A0\n\t"
    "lsr %D0\n\tror %C0\n\tror %B0\n\tror %A0\n\t"
    : "+r"(x)
  );
  return x;
}

static inline __attribute__((always_inline)) uint32_t shr10_avr(uint32_t x) {
  uint32_t r;
  asm(
    "mov %A0, %B1 \n\t"
    "mov %B0, %C1 \n\t"
    "mov %C0, %D1 \n\t"
    "clr %D0      \n\t"
    "lsr %C0\n\tror %B0\n\tror %A0\n\t"
    "lsr %C0\n\tror %B0\n\tror %A0\n\t"
    : "=&r"(r) : "r"(x)
  );
  return r;
}

static inline uint32_t load_be32(const uint8_t *p) {
  return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
         ((uint32_t)p[2] << 8)  | (uint32_t)p[3];
}

static inline uint32_t load_le32(const uint8_t *p) {
  return ((uint32_t)p[3] << 24) | ((uint32_t)p[2] << 16) |
         ((uint32_t)p[1] << 8)  | (uint32_t)p[0];
}

static inline void store_be32(uint8_t *p, uint32_t v) {
  p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v;
}

static inline void store_le32(uint8_t *p, uint32_t v) {
  p[0] = v; p[1] = v >> 8; p[2] = v >> 16; p[3] = v >> 24;
}

// =========================================================================
// 2. HARDWARE 2SC945 XOR (D2/D3->D4) & OPEN-DRAIN WIRED-AND (D5/D6->D7)
// =========================================================================
#if USE_EXTERNAL_PULLUP

static inline uint8_t hw_xor8(uint8_t a, uint8_t b, uint8_t portd_base) {
  uint8_t out_cur = portd_base | ((a & 1) ? 0x04 : 0) | ((b & 1) ? 0x08 : 0);
  a >>= 1;
  b >>= 1;
  uint8_t res, cnt, dly;
  uint8_t flps = fast_settle_loops;

  asm volatile(
    "clr  %[res]              \n\t"
    "ldi  %[cnt], 8           \n\t"
    "0:                       \n\t"
    "out  %[portd], %[outc]   \n\t"
    "lsr  %[res]              \n\t"
    "mov  %[outc], %[pbase]   \n\t"
    "sbrc %[a], 0             \n\t"
    "ori  %[outc], 0x04       \n\t"
    "sbrc %[b], 0             \n\t"
    "ori  %[outc], 0x08       \n\t"
    "lsr  %[a]                \n\t"
    "lsr  %[b]                \n\t"
    "mov  %[dly], %[flps]     \n\t"
    "tst  %[dly]              \n\t"
    "breq 2f                  \n\t"
    "1:                       \n\t"
    "dec  %[dly]              \n\t"
    "brne 1b                  \n\t"
    "2:                       \n\t"
    "sbic %[pind], 4          \n\t"
    "ori  %[res], 0x80        \n\t"
    "dec  %[cnt]              \n\t"
    "brne 0b                  \n\t"
    : [res]   "=&d"(res),
      [cnt]   "=&d"(cnt),
      [dly]   "=&r"(dly),
      [a]     "+r"(a),
      [b]     "+r"(b),
      [outc]  "+d"(out_cur)
    : [pbase] "r"(portd_base),
      [flps]  "r"(flps),
      [portd] "I"(_SFR_IO_ADDR(PORTD)),
      [pind]  "I"(_SFR_IO_ADDR(PIND))
  );
  return res;
}

#else

static inline uint8_t hw_xor8(uint8_t a, uint8_t b, uint8_t portd_base) {
  uint8_t prev_m   = PORTD & 0x0C;
  uint8_t bits0    = ((a & 1) ? 0x04 : 0) | ((b & 1) ? 0x08 : 0);
  uint8_t out_cur  = portd_base | bits0;
  uint8_t wait_cur = settle_lut[prev_m | (bits0 >> 2)];
  prev_m = bits0;
  a >>= 1;
  b >>= 1;

  uint8_t res, cnt, cur_bits, tmp, wait_nxt;
  const uint8_t *lut = settle_lut;

  asm volatile(
    "clr  %[res]              \n\t"
    "ldi  %[cnt], 8           \n\t"
    "0:                       \n\t"
    "out  %[portd], %[outc]   \n\t"
    "lsr  %[res]              \n\t"
    "clr  %[cb]               \n\t"
    "sbrc %[a], 0             \n\t"
    "ori  %[cb], 0x04         \n\t"
    "sbrc %[b], 0             \n\t"
    "ori  %[cb], 0x08         \n\t"
    "lsr  %[a]                \n\t"
    "lsr  %[b]                \n\t"
    "mov  %[outc], %[pbase]   \n\t"
    "or   %[outc], %[cb]      \n\t"
    "mov  %[tmp], %[cb]       \n\t"
    "lsr  %[tmp]              \n\t"
    "lsr  %[tmp]              \n\t"
    "or   %[tmp], %[prevm]    \n\t"
    "mov  %[prevm], %[cb]     \n\t"
    "mov  r30, %A[lut]        \n\t"
    "mov  r31, %B[lut]        \n\t"
    "add  r30, %[tmp]         \n\t"
    "adc  r31, __zero_reg__   \n\t"
    "ld   %[wnxt], Z          \n\t"
    "tst  %[wcur]             \n\t"
    "breq 2f                  \n\t"
    "1:                       \n\t"
    "dec  %[wcur]             \n\t"
    "brne 1b                  \n\t"
    "2:                       \n\t"
    "sbic %[pind], 4          \n\t"
    "ori  %[res], 0x80        \n\t"
    "mov  %[wcur], %[wnxt]    \n\t"
    "dec  %[cnt]              \n\t"
    "brne 0b                  \n\t"
    : [res]   "=&d"(res),
      [cnt]   "=&d"(cnt),
      [cb]    "=&d"(cur_bits),
      [tmp]   "=&r"(tmp),
      [wnxt]  "=&r"(wait_nxt),
      [a]     "+r"(a),
      [b]     "+r"(b),
      [outc]  "+d"(out_cur),
      [prevm] "+r"(prev_m),
      [wcur]  "+r"(wait_cur)
    : [pbase] "r"(portd_base),
      [lut]   "r"(lut),
      [portd] "I"(_SFR_IO_ADDR(PORTD)),
      [pind]  "I"(_SFR_IO_ADDR(PIND)),
      "m"(*(const uint8_t (*)[16])settle_lut)
    : "r30", "r31"
  );
  return res;
}

#endif

static inline uint8_t hw_and8(uint8_t a, uint8_t b, uint8_t ddrd_base) {
  uint8_t bits0   = ((a & 1) ? 0 : 0x20) | ((b & 1) ? 0 : 0x40);
  uint8_t ddr_cur = ddrd_base | bits0;
  uint8_t dly_cur = (bits0 == 0) ? and_rise_loops : 0;
  a >>= 1;
  b >>= 1;

  uint8_t res, cnt, cb, dly_nxt;
  uint8_t arise = and_rise_loops;

  asm volatile(
    "clr  %[res]              \n\t"
    "ldi  %[cnt], 8           \n\t"
    "0:                       \n\t"
    "out  %[ddrd], %[ddrc]    \n\t"
    "lsr  %[res]              \n\t"
    "clr  %[cb]               \n\t"
    "sbrs %[a], 0             \n\t"
    "ori  %[cb], 0x20         \n\t"
    "sbrs %[b], 0             \n\t"
    "ori  %[cb], 0x40         \n\t"
    "lsr  %[a]                \n\t"
    "lsr  %[b]                \n\t"
    "mov  %[ddrc], %[dbase]   \n\t"
    "or   %[ddrc], %[cb]      \n\t"
    "clr  %[dnxt]             \n\t"
    "tst  %[cb]               \n\t"
    "brne 3f                  \n\t"
    "mov  %[dnxt], %[arise]   \n\t"
    "3:                       \n\t"
    "tst  %[dcur]             \n\t"
    "breq 2f                  \n\t"
    "1:                       \n\t"
    "dec  %[dcur]             \n\t"
    "brne 1b                  \n\t"
    "2:                       \n\t"
    "sbic %[pind], 7          \n\t"
    "ori  %[res], 0x80        \n\t"
    "mov  %[dcur], %[dnxt]    \n\t"
    "dec  %[cnt]              \n\t"
    "brne 0b                  \n\t"
    : [res]   "=&d"(res),
      [cnt]   "=&d"(cnt),
      [cb]    "=&d"(cb),
      [dnxt]  "=&r"(dly_nxt),
      [a]     "+r"(a),
      [b]     "+r"(b),
      [ddrc]  "+d"(ddr_cur),
      [dcur]  "+r"(dly_cur)
    : [dbase] "r"(ddrd_base),
      [arise] "r"(arise),
      [ddrd]  "I"(_SFR_IO_ADDR(DDRD)),
      [pind]  "I"(_SFR_IO_ADDR(PIND))
  );
  return res;
}

static uint32_t hw_xor32(uint32_t a, uint32_t b) {
  uint8_t pbase = PORTD & ~((1 << PD2) | (1 << PD3));
  union { uint32_t u32; uint8_t u8[4]; } ua, ub, ur;
  ua.u32 = a;
  ub.u32 = b;
  ur.u8[0] = hw_xor8(ua.u8[0], ub.u8[0], pbase);
  ur.u8[1] = hw_xor8(ua.u8[1], ub.u8[1], pbase);
  ur.u8[2] = hw_xor8(ua.u8[2], ub.u8[2], pbase);
  ur.u8[3] = hw_xor8(ua.u8[3], ub.u8[3], pbase);
  return ur.u32;
}

static uint32_t hw_and32(uint32_t a, uint32_t b) {
  uint8_t dbase = DDRD & ~((1 << PD5) | (1 << PD6));
  union { uint32_t u32; uint8_t u8[4]; } ua, ub, ur;
  ua.u32 = a;
  ub.u32 = b;
  ur.u8[0] = hw_and8(ua.u8[0], ub.u8[0], dbase);
  ur.u8[1] = hw_and8(ua.u8[1], ub.u8[1], dbase);
  ur.u8[2] = hw_and8(ua.u8[2], ub.u8[2], dbase);
  ur.u8[3] = hw_and8(ua.u8[3], ub.u8[3], dbase);
  DDRD = dbase;
  return ur.u32;
}

// =========================================================================
// 3. ENCHANTED HARDWARE FULL ADDER, HALF-ADDER INCREMENTER & CONST PRUNING
// =========================================================================
static void rebuild_fa_luts() {
  uint16_t and_t = (uint16_t)5 + and_rise_loops;
  uint8_t  and_l = (and_t > 255) ? 255 : (uint8_t)and_t;

  for (uint8_t e = 0; e < 16; e++) {
    uint8_t s1 = e >> 2;
    uint8_t s2 = e & 3;
    uint8_t xl;
    if (s1 == s2) {
      xl = 1;
    } else {
      #if USE_EXTERNAL_PULLUP
        uint16_t xt = (uint16_t)4 + fast_settle_loops;
      #else
        uint16_t xt = (uint16_t)7 + settle_lut[e];
      #endif
      xl = (xt > 255) ? 255 : (uint8_t)xt;
    }
    fa_lut_xor[e]  = xl;
    fa_lut_both[e] = (s2 == 3 && and_l > xl) ? and_l : xl;
  }
}

static inline __attribute__((always_inline)) uint8_t hw_fa_pulse_both(
    uint8_t pout, uint8_t dout, uint8_t loops) {
  uint8_t pin;
  asm volatile(
    "out  %[portd], %[pout]   \n\t"
    "out  %[ddrd],  %[dout]   \n\t"
    "1:                       \n\t"
    "dec  %[cnt]              \n\t"
    "brne 1b                  \n\t"
    "in   %[pin],   %[pind]   \n\t"
    : [pin]   "=r"(pin),
      [cnt]   "+r"(loops)
    : [pout]  "r"(pout),
      [dout]  "r"(dout),
      [portd] "I"(_SFR_IO_ADDR(PORTD)),
      [ddrd]  "I"(_SFR_IO_ADDR(DDRD)),
      [pind]  "I"(_SFR_IO_ADDR(PIND))
  );
  return pin;
}

static inline __attribute__((always_inline)) uint8_t hw_fa_pulse_xor(
    uint8_t pout, uint8_t loops) {
  uint8_t pin;
  asm volatile(
    "out  %[portd], %[pout]   \n\t"
    "nop                      \n\t"
    "1:                       \n\t"
    "dec  %[cnt]              \n\t"
    "brne 1b                  \n\t"
    "in   %[pin],   %[pind]   \n\t"
    : [pin]   "=r"(pin),
      [cnt]   "+r"(loops)
    : [pout]  "r"(pout),
      [portd] "I"(_SFR_IO_ADDR(PORTD)),
      [pind]  "I"(_SFR_IO_ADDR(PIND))
  );
  return pin;
}

static uint8_t hw_add8_lsb(uint8_t a, uint8_t b, uint8_t &cin,
                           uint8_t &prev_m, uint8_t pbase, uint8_t dbase) {
  uint8_t s0 = (a & 1) | ((b & 1) << 1);
  a >>= 1;
  b >>= 1;
  uint8_t r0 = hw_fa_pulse_both(pbase | (s0 << 2), dbase | AND_DDR[s0],
                                fa_lut_both[prev_m | s0]);
  prev_m = s0 << 2;
  uint8_t sum = (r0 & 0x10) ? 0x80 : 0;
  cin = (r0 & 0x80) ? 2 : 0;

  for (uint8_t k = 1; k < 8; k++) {
    uint8_t s1 = (a & 1) | ((b & 1) << 1);
    a >>= 1;
    b >>= 1;
    uint8_t r1 = hw_fa_pulse_both(pbase | (s1 << 2), dbase | AND_DDR[s1],
                                  fa_lut_both[prev_m | s1]);
    prev_m = s1 << 2;
    uint8_t p = (r1 & 0x10) ? 1 : 0;
    uint8_t g = (r1 & 0x80) ? 1 : 0;

    uint8_t s2 = p | cin;
    uint8_t r2 = hw_fa_pulse_both(pbase | (s2 << 2), dbase | AND_DDR[s2],
                                  fa_lut_both[prev_m | s2]);
    prev_m = s2 << 2;
    sum = (sum >> 1) | ((r2 & 0x10) ? 0x80 : 0);
    uint8_t t = (r2 & 0x80) ? 2 : 0;

    uint8_t s3 = g | t;
    uint8_t r3 = hw_fa_pulse_xor(pbase | (s3 << 2), fa_lut_xor[prev_m | s3]);
    prev_m = s3 << 2;
    cin = (r3 & 0x10) ? 2 : 0;
  }
  return sum;
}

static uint8_t hw_add8_carry(uint8_t a, uint8_t b, uint8_t &cin,
                             uint8_t &prev_m, uint8_t pbase, uint8_t dbase) {
  uint8_t sum = 0;
  for (uint8_t k = 0; k < 8; k++) {
    uint8_t s1 = (a & 1) | ((b & 1) << 1);
    a >>= 1;
    b >>= 1;
    uint8_t r1 = hw_fa_pulse_both(pbase | (s1 << 2), dbase | AND_DDR[s1],
                                  fa_lut_both[prev_m | s1]);
    prev_m = s1 << 2;
    uint8_t p = (r1 & 0x10) ? 1 : 0;
    uint8_t g = (r1 & 0x80) ? 1 : 0;

    uint8_t s2 = p | cin;
    uint8_t r2 = hw_fa_pulse_both(pbase | (s2 << 2), dbase | AND_DDR[s2],
                                  fa_lut_both[prev_m | s2]);
    prev_m = s2 << 2;
    sum = (sum >> 1) | ((r2 & 0x10) ? 0x80 : 0);
    uint8_t t = (r2 & 0x80) ? 2 : 0;

    uint8_t s3 = g | t;
    uint8_t r3 = hw_fa_pulse_xor(pbase | (s3 << 2), fa_lut_xor[prev_m | s3]);
    prev_m = s3 << 2;
    cin = (r3 & 0x10) ? 2 : 0;
  }
  return sum;
}

static uint32_t hw_add32(uint32_t a, uint32_t b) {
  uint8_t pbase  = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t dbase  = DDRD  & ~((1 << PD5) | (1 << PD6));
  uint8_t prev_m = PORTD & 0x0C;
  uint8_t carry  = 0;

  union { uint32_t u32; uint8_t u8[4]; } ua, ub, ur;
  ua.u32 = a;
  ub.u32 = b;
  ur.u8[0] = hw_add8_lsb  (ua.u8[0], ub.u8[0], carry, prev_m, pbase, dbase);
  ur.u8[1] = hw_add8_carry(ua.u8[1], ub.u8[1], carry, prev_m, pbase, dbase);
  ur.u8[2] = hw_add8_carry(ua.u8[2], ub.u8[2], carry, prev_m, pbase, dbase);
  ur.u8[3] = hw_add8_carry(ua.u8[3], ub.u8[3], carry, prev_m, pbase, dbase);
  DDRD = dbase;
  return ur.u32;
}

static uint32_t hw_inc_from_byte(uint32_t x, uint8_t start_byte) {
  uint8_t pbase  = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t dbase  = DDRD  & ~((1 << PD5) | (1 << PD6));
  uint8_t prev_m = PORTD & 0x0C;
  union { uint32_t u32; uint8_t u8[4]; } u;
  u.u32 = x;

  uint8_t cin = 2;
  for (uint8_t bi = start_byte; bi < 4 && cin; bi++) {
    uint8_t v = u.u8[bi];
    for (uint8_t m = 1; m && cin; m <<= 1) {
      uint8_t s = ((v & m) ? 1 : 0) | 2;
      uint8_t r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                                   fa_lut_both[prev_m | s]);
      prev_m = s << 2;
      if (r & 0x10) v |= m; else v &= ~m;
      cin = (r & 0x80) ? 2 : 0;
    }
    u.u8[bi] = v;
  }
  DDRD = dbase;
  return u.u32;
}

static inline uint32_t hw_inc32(uint32_t x)      { return hw_inc_from_byte(x, 0); }
static inline uint32_t hw_add32_bit8(uint32_t x) { return hw_inc_from_byte(x, 1); }

static uint32_t hw_add32_bit31(uint32_t x) {
  uint8_t pbase  = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t prev_m = PORTD & 0x0C;
  union { uint32_t u32; uint8_t u8[4]; } u;
  u.u32 = x;

  uint8_t s = ((u.u8[3] & 0x80) ? 1 : 0) | 2;
  uint8_t r = hw_fa_pulse_xor(pbase | (s << 2), fa_lut_xor[prev_m | s]);
  if (r & 0x10) u.u8[3] |= 0x80; else u.u8[3] &= 0x7F;
  return u.u32;
}

static uint32_t hw_add32_c280(uint32_t x) {
  uint8_t pbase  = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t dbase  = DDRD  & ~((1 << PD5) | (1 << PD6));
  uint8_t prev_m = PORTD & 0x0C;
  union { uint32_t u32; uint8_t u8[4]; } u;
  u.u32 = x;

  uint8_t s = ((u.u8[0] & 0x80) ? 1 : 0) | 2;
  uint8_t r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                               fa_lut_both[prev_m | s]);
  prev_m = s << 2;
  if (r & 0x10) u.u8[0] |= 0x80; else u.u8[0] &= 0x7F;
  uint8_t cin = (r & 0x80) ? 2 : 0;

  if (cin) {
    s = (u.u8[1] & 0x01) | 2;
    r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                         fa_lut_both[prev_m | s]);
    prev_m = s << 2;
    if (r & 0x10) u.u8[1] |= 0x01; else u.u8[1] &= 0xFE;
    cin = (r & 0x80) ? 2 : 0;
  }

  uint8_t x9 = (u.u8[1] & 0x02) ? 1 : 0;
  if (!cin) {
    s = x9 | 2;
    r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                         fa_lut_both[prev_m | s]);
    prev_m = s << 2;
    if (r & 0x10) u.u8[1] |= 0x02; else u.u8[1] &= 0xFD;
    cin = (r & 0x80) ? 2 : 0;
  } else {
    uint8_t s1 = x9 | 2;
    uint8_t r1 = hw_fa_pulse_both(pbase | (s1 << 2), dbase | AND_DDR[s1],
                                  fa_lut_both[prev_m | s1]);
    prev_m = s1 << 2;
    uint8_t p = (r1 & 0x10) ? 1 : 0;
    uint8_t g = (r1 & 0x80) ? 1 : 0;

    uint8_t s2 = p | 2;
    uint8_t r2 = hw_fa_pulse_both(pbase | (s2 << 2), dbase | AND_DDR[s2],
                                  fa_lut_both[prev_m | s2]);
    prev_m = s2 << 2;
    if (r2 & 0x10) u.u8[1] |= 0x02; else u.u8[1] &= 0xFD;
    uint8_t t = (r2 & 0x80) ? 2 : 0;

    uint8_t s3 = g | t;
    uint8_t r3 = hw_fa_pulse_xor(pbase | (s3 << 2), fa_lut_xor[prev_m | s3]);
    prev_m = s3 << 2;
    cin = (r3 & 0x10) ? 2 : 0;
  }

  for (uint8_t m = 0x04; m && cin; m <<= 1) {
    s = ((u.u8[1] & m) ? 1 : 0) | 2;
    r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                         fa_lut_both[prev_m | s]);
    prev_m = s << 2;
    if (r & 0x10) u.u8[1] |= m; else u.u8[1] &= ~m;
    cin = (r & 0x80) ? 2 : 0;
  }

  for (uint8_t bi = 2; bi < 4 && cin; bi++) {
    uint8_t v = u.u8[bi];
    for (uint8_t m = 1; m && cin; m <<= 1) {
      s = ((v & m) ? 1 : 0) | 2;
      r = hw_fa_pulse_both(pbase | (s << 2), dbase | AND_DDR[s],
                           fa_lut_both[prev_m | s]);
      prev_m = s << 2;
      if (r & 0x10) v |= m; else v &= ~m;
      cin = (r & 0x80) ? 2 : 0;
    }
    u.u8[bi] = v;
  }

  DDRD = dbase;
  return u.u32;
}

// =========================================================================
// 4. 100% HARDWARE SHA-256 LOGIC FUNCTIONS (ZERO SOFTWARE LOGIC OPS)
// =========================================================================
static inline uint32_t hw_Sigma0(uint32_t a) {
  uint32_t r22 = rol32_1(rol32_1(byte_rotr3(a)));
  uint32_t r13 = rol32_1(byte_rotr3(r22));
  uint32_t r2  = ror32_1(ror32_1(a));
  return hw_xor32(hw_xor32(r2, r13), r22);
}

static inline uint32_t hw_Sigma1(uint32_t e) {
  uint32_t r25 = ror32_1(byte_rotr3(e));
  uint32_t r11 = ror32_1(ror32_1(byte_rotr2(r25)));
  uint32_t r6  = rol32_1(rol32_1(byte_rotr1(e)));
  return hw_xor32(hw_xor32(r6, r11), r25);
}

static inline uint32_t hw_s0(uint32_t x) {
  uint32_t r7  = rol32_1(byte_rotr1(x));
  uint32_t r18 = ror32_1(ror32_1(byte_rotr2(x)));
  return hw_xor32(hw_xor32(r7, r18), shr3_avr(x));
}

static inline uint32_t hw_s1(uint32_t x) {
  uint32_t r17 = ror32_1(byte_rotr2(x));
  uint32_t r19 = ror32_1(ror32_1(r17));
  return hw_xor32(hw_xor32(r17, r19), shr10_avr(x));
}

static inline uint32_t hw_Ch(uint32_t e, uint32_t f, uint32_t g) {
  return hw_xor32(g, hw_and32(e, hw_xor32(f, g)));
}

static inline uint32_t hw_Maj(uint32_t a, uint32_t b, uint32_t c) {
  uint32_t ab_xor = hw_xor32(a, b);
  return hw_xor32(hw_and32(a, b), hw_and32(c, ab_xor));
}

// =========================================================================
// 5. DE BRUIJN + WIRED-AND + ADDER CALIBRATION & SELF-HEALING
// =========================================================================
static bool run_debruijn_canary() {
  uint8_t pbase = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t dbase = DDRD  & ~((1 << PD5) | (1 << PD6));

  PORTD = pbase | 0x0C;
  _delay_loop_1(32);
  if (hw_xor8(DB_A0, DB_B0, pbase) != DB_EXP0) return false;
  if (hw_xor8(DB_A1, DB_B1, pbase) != DB_EXP1) return false;

  if (hw_and8(0xAA, 0xCC, dbase) != 0x88) { DDRD = dbase; return false; }
  if (hw_and8(0x55, 0xF0, dbase) != 0x50) { DDRD = dbase; return false; }
  DDRD = dbase;
  return true;
}

static bool run_adder_stress_canary() {
  if (hw_add32(0x5A5AA5A5UL, 0xA5A55A5BUL) != 0x00000000UL) return false;
  if (hw_add32(0xFFFFFFFFUL, 0xFFFFFFFFUL) != 0xFFFFFFFEUL) return false;
  if (hw_add32(0x12345678UL, 0x9ABCDEF0UL) != 0xACF13568UL) return false;
  if (hw_inc32(0x0000FFFFUL)      != 0x00010000UL) return false;
  if (hw_inc32(0xFFFFFFFFUL)      != 0x00000000UL) return false;
  if (hw_add32_bit8(0x0000FF55UL) != 0x00010055UL) return false;
  if (hw_add32_bit31(0x12345678UL) != 0x92345678UL) return false;
  if (hw_add32_bit31(0x80000001UL) != 0x00000001UL) return false;
  if (hw_add32_c280(0x00000000UL)  != 0x00000280UL) return false;
  if (hw_add32_c280(0x00000380UL)  != 0x00000600UL) return false;
  if (hw_add32_c280(0xFFFFFD80UL)  != 0x00000000UL) return false;
  return true;
}

static void bump_margins_on_fault() {
  hw_heals_total++;
  #if USE_EXTERNAL_PULLUP
    if (fast_settle_loops < MAX_TEST_LOOPS) fast_settle_loops += 2;
  #else
    for (uint8_t e = 0; e < 16; e++) {
      if ((e >> 2) != (e & 3)) {
        uint16_t v = (uint16_t)settle_lut[e] + 2;
        settle_lut[e] = (v > MAX_TEST_LOOPS) ? MAX_TEST_LOOPS : (uint8_t)v;
      }
    }
  #endif
  if (and_rise_loops < MAX_TEST_LOOPS) and_rise_loops += 2;
  rebuild_fa_luts();
}

void auto_calibrate_hardware() {
  uint8_t saved_timsk0 = TIMSK0;
  TIMSK0 &= ~(1 << TOIE0);

  uint8_t pbase = PORTD & ~((1 << PD2) | (1 << PD3));
  uint8_t dbase = DDRD  & ~((1 << PD5) | (1 << PD6));

  // Step 1: Calibrate Open-Drain Wired-AND (D5/D6 -> D7) 0->1 rise time
  and_rise_loops = MAX_TEST_LOOPS;
  for (uint8_t w = 0; w <= MAX_TEST_LOOPS; w++) {
    bool ok = true;
    for (uint8_t t = 0; t < 250; t++) {
      DDRD = dbase | 0x60;
      _delay_loop_1(16);
      DDRD = dbase;
      _delay_loop_1(4);
      if (w > 0) _delay_loop_1(w);
      if (!(PIND & (1 << PD7))) { ok = false; break; }
    }
    if (ok) {
      uint16_t tuned = (uint16_t)w + SAFETY_MARGIN_LOOPS;
      and_rise_loops = (tuned > 255) ? 255 : (uint8_t)tuned;
      break;
    }
  }
  DDRD = dbase;

  // Step 2: Calibrate 2SC945 Discrete XOR Gate (D2/D3 -> D4)
#if USE_EXTERNAL_PULLUP
  fast_settle_loops = MAX_TEST_LOOPS;
  for (uint8_t loops = 0; loops <= MAX_TEST_LOOPS; loops++) {
    fast_settle_loops = loops;
    bool ok = true;
    for (uint8_t r = 0; r < 250 && ok; r++) {
      if (!run_debruijn_canary()) ok = false;
    }
    if (ok) {
      uint16_t tuned = (uint16_t)loops + SAFETY_MARGIN_LOOPS;
      fast_settle_loops = (tuned > 255) ? 255 : (uint8_t)tuned;
      break;
    }
  }
#else
  for (uint8_t s1 = 0; s1 < 4; s1++) {
    for (uint8_t s2 = 0; s2 < 4; s2++) {
      uint8_t edge = (s1 << 2) | s2;
      if (s1 == s2) {
        settle_lut[edge] = 0;
        continue;
      }
      uint8_t out1    = pbase | (s1 << 2);
      uint8_t out2    = pbase | (s2 << 2);
      uint8_t exp_bit = XOR_TRUTH[s2];

      uint8_t found = MAX_TEST_LOOPS;
      for (uint8_t w = 0; w <= MAX_TEST_LOOPS; w++) {
        bool ok = true;
        for (uint8_t t = 0; t < 250; t++) {
          PORTD = out1;
          _delay_loop_1(80);
          PORTD = out2;
          _delay_loop_1(7);
          if (w > 0) _delay_loop_1(w);
          uint8_t got = (PIND & (1 << PD4)) ? 1 : 0;
          if (got != exp_bit) { ok = false; break; }
        }
        if (ok) { found = w; break; }
      }
      uint16_t tuned = (uint16_t)found + SAFETY_MARGIN_LOOPS;
      settle_lut[edge] = (tuned > 255) ? 255 : (uint8_t)tuned;
    }
  }
#endif

  rebuild_fa_luts();

  // Step 3: End-to-End De Bruijn + Wired-AND + Adder Verification
  for (uint8_t attempt = 0; attempt < 16; attempt++) {
    bool ok = true;
    for (uint8_t r = 0; r < 250 && ok; r++) {
      if (!run_debruijn_canary()) ok = false;
    }
    if (ok) {
      for (uint8_t r = 0; r < 8 && ok; r++) {
        if (!run_adder_stress_canary()) ok = false;
      }
    }
    if (ok) break;
    #if USE_EXTERNAL_PULLUP
      if (fast_settle_loops < MAX_TEST_LOOPS) fast_settle_loops++;
    #else
      for (uint8_t e = 0; e < 16; e++) {
        if ((e >> 2) != (e & 3) && settle_lut[e] < MAX_TEST_LOOPS) settle_lut[e]++;
      }
    #endif
    if (and_rise_loops < MAX_TEST_LOOPS) and_rise_loops++;
    rebuild_fa_luts();
  }

  TIMSK0 = saved_timsk0;

  b2_s0_w15 = hw_s0(0x00000280UL);
  p2_s0_w15 = hw_s0(0x00000100UL);
  p2_s1_w15 = hw_s1(0x00000100UL);
  b2_s0_w4  = hw_s0(0x80000000UL);
}

// =========================================================================
// 6. 100% ZERO-SW-ALU SHA-256 ENGINE (PRUNED CONSTANTS + R0-R3 + R60 EXIT)
// =========================================================================
static void sha256_block_full(const uint8_t block[64], uint32_t state[8]) {
  uint32_t w[16];
  for (uint8_t i = 0; i < 16; i++) w[i] = load_be32(block + (i << 2));

  uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
  uint32_t e = state[4], f = state[5], g = state[6], h = state[7];

  for (uint8_t i = 0; i < 64; i++) {
    uint8_t idx = i & 15;
    if (i >= 16) {
      uint32_t wt = hw_add32(w[idx], hw_s0(w[(i - 15) & 15]));
      wt = hw_add32(wt, w[(i - 7) & 15]);
      w[idx] = hw_add32(wt, hw_s1(w[(i - 2) & 15]));
    }
    uint32_t t1 = hw_add32(h, hw_Sigma1(e));
    t1 = hw_add32(t1, hw_Ch(e, f, g));
    t1 = hw_add32(t1, pgm_read_dword(&K[i]));
    t1 = hw_add32(t1, w[idx]);

    uint32_t t2 = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));

    h = g; g = f; f = e;
    e = hw_add32(d, t1);
    d = c; c = b; b = a;
    a = hw_add32(t1, t2);
  }

  state[0] = hw_add32(state[0], a); state[1] = hw_add32(state[1], b);
  state[2] = hw_add32(state[2], c); state[3] = hw_add32(state[3], d);
  state[4] = hw_add32(state[4], e); state[5] = hw_add32(state[5], f);
  state[6] = hw_add32(state[6], g); state[7] = hw_add32(state[7], h);
}

static void update_hdr76_cache(const uint8_t hdr76[76]) {
  bool blk1_changed = !has_hdr76_cache || (memcmp(hdr76, last_hdr76, 64) != 0);
  if (blk1_changed) {
    for (uint8_t i = 0; i < 8; i++) cached_midstate[i] = pgm_read_dword(&SHA256_IV[i]);
    sha256_block_full(hdr76, cached_midstate);
  }
  memcpy(last_hdr76, hdr76, 76);

  b2_w0 = load_be32(hdr76 + 64);
  b2_w1 = load_be32(hdr76 + 68);
  b2_w2 = load_be32(hdr76 + 72);

  uint32_t a = cached_midstate[0], b = cached_midstate[1], c = cached_midstate[2], d = cached_midstate[3];
  uint32_t e = cached_midstate[4], f = cached_midstate[5], g = cached_midstate[6], h = cached_midstate[7];
  const uint32_t ws[3] = {b2_w0, b2_w1, b2_w2};

  for (uint8_t i = 0; i < 3; i++) {
    uint32_t t1 = hw_add32(h, hw_Sigma1(e));
    t1 = hw_add32(t1, hw_Ch(e, f, g));
    t1 = hw_add32(t1, pgm_read_dword(&K[i]));
    t1 = hw_add32(t1, ws[i]);

    uint32_t t2 = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));

    h = g; g = f; f = e;
    e = hw_add32(d, t1);
    d = c; c = b; b = a;
    a = hw_add32(t1, t2);
  }

  r3_state[0] = a; r3_state[1] = b; r3_state[2] = c; r3_state[3] = d;
  r3_state[4] = e; r3_state[5] = f; r3_state[6] = g;

  uint32_t t1c = hw_add32(h, hw_Sigma1(e));
  t1c = hw_add32(t1c, hw_Ch(e, f, g));
  r3_t1_const = hw_add32(t1c, pgm_read_dword(&K[3]));
  r3_t2_const = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));

  w16_const = hw_add32(b2_w0, hw_s0(b2_w1));
  w17_const = hw_add32(hw_add32(b2_w1, hw_s0(b2_w2)), hw_s1(0x00000280UL));
  w18_const = hw_add32(b2_w2, hw_s1(w16_const));
  w19_const = hw_add32(b2_s0_w4, hw_s1(w17_const));

  has_hdr76_cache = true;
}

static bool sha256_double_nonce(uint32_t nonce_le, bool check_target,
                                uint32_t target32, uint8_t out_digest[32]) {
  uint32_t w[16];
  uint32_t nonce_be = bswap32(nonce_le);

  // ==================== PASS 1 — BLOCK 2 ====================
  w[0] = b2_w0; w[1] = b2_w1; w[2] = b2_w2; w[3] = nonce_be;
  w[4] = 0x80000000UL;
  for (uint8_t i = 5; i < 15; i++) w[i] = 0;
  w[15] = 0x00000280UL;

  uint32_t a = r3_state[0], b = r3_state[1], c = r3_state[2], d = r3_state[3];
  uint32_t e = r3_state[4], f = r3_state[5], g = r3_state[6], h = 0;

  {
    uint32_t t1 = hw_add32(r3_t1_const, nonce_be);
    h = g; g = f; f = e;
    e = hw_add32(d, t1);
    d = c; c = b; b = a;
    a = hw_add32(t1, r3_t2_const);
  }

  for (uint8_t i = 4; i < 64; i++) {
    uint8_t idx = i & 15;
    if (i >= 16) {
      if (i == 16) {
        w[0] = w16_const;
      } else if (i == 17) {
        w[1] = w17_const;
      } else if (i == 18) {
        w[2] = hw_add32(w18_const, hw_s0(w[3]));
      } else if (i == 19) {
        w[3] = hw_add32(w19_const, w[3]);
      } else if (i == 20) {
        w[4] = hw_add32_bit31(hw_s1(w[2]));
      } else if (i == 21) {
        w[5] = hw_s1(w[3]);
      } else if (i == 22) {
        w[6] = hw_add32_c280(hw_s1(w[4]));
      } else if (i <= 29) {
        w[idx] = hw_add32(w[(i - 7) & 15], hw_s1(w[(i - 2) & 15]));
      } else if (i == 30) {
        w[14] = hw_add32(hw_add32(b2_s0_w15, w[7]), hw_s1(w[12]));
      } else if (i == 31) {
        uint32_t wt = hw_add32(hw_s0(w[0]), w[8]);
        w[15] = hw_add32_c280(hw_add32(wt, hw_s1(w[13])));
      } else {
        uint32_t wt = hw_add32(w[idx], hw_s0(w[(i - 15) & 15]));
        wt = hw_add32(wt, w[(i - 7) & 15]);
        w[idx] = hw_add32(wt, hw_s1(w[(i - 2) & 15]));
      }
    }

    uint32_t t1 = hw_add32(h, hw_Sigma1(e));
    t1 = hw_add32(t1, hw_Ch(e, f, g));
    t1 = hw_add32(t1, pgm_read_dword(&K[i]));
    if (i == 4) {
      t1 = hw_add32_bit31(t1);
    } else if (i == 15) {
      t1 = hw_add32_c280(t1);
    } else if (i >= 16) {
      t1 = hw_add32(t1, w[idx]);
    }

    uint32_t t2 = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));

    h = g; g = f; f = e;
    e = hw_add32(d, t1);
    d = c; c = b; b = a;
    a = hw_add32(t1, t2);
  }

  // ==================== PASS 2 — DOUBLE SHA-256 ====================
  w[0] = hw_add32(cached_midstate[0], a);
  w[1] = hw_add32(cached_midstate[1], b);
  w[2] = hw_add32(cached_midstate[2], c);
  w[3] = hw_add32(cached_midstate[3], d);
  w[4] = hw_add32(cached_midstate[4], e);
  w[5] = hw_add32(cached_midstate[5], f);
  w[6] = hw_add32(cached_midstate[6], g);
  w[7] = hw_add32(cached_midstate[7], h);
  w[8] = 0x80000000UL;
  for (uint8_t i = 9; i < 15; i++) w[i] = 0;
  w[15] = 0x00000100UL;

  a = pgm_read_dword(&SHA256_IV[0]); b = pgm_read_dword(&SHA256_IV[1]);
  c = pgm_read_dword(&SHA256_IV[2]); d = pgm_read_dword(&SHA256_IV[3]);
  e = pgm_read_dword(&SHA256_IV[4]); f = pgm_read_dword(&SHA256_IV[5]);
  g = pgm_read_dword(&SHA256_IV[6]); h = pgm_read_dword(&SHA256_IV[7]);

  uint32_t h7_final = 0;
  for (uint8_t i = 0; i < 64; i++) {
    uint8_t idx = i & 15;
    if (i >= 16) {
      if (i == 16) {
        w[0] = hw_add32(w[0], hw_s0(w[1]));
      } else if (i == 17) {
        w[1] = hw_add32(hw_add32(w[1], hw_s0(w[2])), p2_s1_w15);
      } else if (i <= 21) {
        w[idx] = hw_add32(hw_add32(w[idx], hw_s0(w[(i - 15) & 15])), hw_s1(w[(i - 2) & 15]));
      } else if (i == 22) {
        uint32_t wt = hw_add32(w[6], hw_s0(w[7]));
        w[6] = hw_add32_bit8(hw_add32(wt, hw_s1(w[4])));
      } else if (i == 23) {
        uint32_t wt = hw_add32(hw_add32(w[7], b2_s0_w4), w[0]);
        w[7] = hw_add32(wt, hw_s1(w[5]));
      } else if (i == 24) {
        w[8] = hw_add32_bit31(hw_add32(w[1], hw_s1(w[6])));
      } else if (i <= 29) {
        w[idx] = hw_add32(w[(i - 7) & 15], hw_s1(w[(i - 2) & 15]));
      } else if (i == 30) {
        w[14] = hw_add32(hw_add32(p2_s0_w15, w[7]), hw_s1(w[12]));
      } else if (i == 31) {
        uint32_t wt = hw_add32(hw_s0(w[0]), w[8]);
        w[15] = hw_add32_bit8(hw_add32(wt, hw_s1(w[13])));
      } else {
        uint32_t wt = hw_add32(w[idx], hw_s0(w[(i - 15) & 15]));
        wt = hw_add32(wt, w[(i - 7) & 15]);
        w[idx] = hw_add32(wt, hw_s1(w[(i - 2) & 15]));
      }
    }

    uint32_t t1 = hw_add32(h, hw_Sigma1(e));
    t1 = hw_add32(t1, hw_Ch(e, f, g));
    t1 = hw_add32(t1, pgm_read_dword(&K[i]));
    if (i < 8 || i >= 16) {
      t1 = hw_add32(t1, w[idx]);
    } else if (i == 8) {
      t1 = hw_add32_bit31(t1);
    } else if (i == 15) {
      t1 = hw_add32_bit8(t1);
    }

    if (check_target && i == 60) {
      uint32_t e60 = hw_add32(d, t1);
      h7_final = hw_add32(pgm_read_dword(&SHA256_IV[7]), e60);
      if (bswap32(h7_final) > target32) {
        return false;
      }
      uint32_t t2 = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));
      h = g; g = f; f = e; e = e60;
      d = c; c = b; b = a; a = hw_add32(t1, t2);
      continue;
    }

    uint32_t t2 = hw_add32(hw_Sigma0(a), hw_Maj(a, b, c));

    h = g; g = f; f = e;
    e = hw_add32(d, t1);
    d = c; c = b; b = a;
    a = hw_add32(t1, t2);
  }

  store_be32(out_digest +  0, hw_add32(pgm_read_dword(&SHA256_IV[0]), a));
  store_be32(out_digest +  4, hw_add32(pgm_read_dword(&SHA256_IV[1]), b));
  store_be32(out_digest +  8, hw_add32(pgm_read_dword(&SHA256_IV[2]), c));
  store_be32(out_digest + 12, hw_add32(pgm_read_dword(&SHA256_IV[3]), d));
  store_be32(out_digest + 16, hw_add32(pgm_read_dword(&SHA256_IV[4]), e));
  store_be32(out_digest + 20, hw_add32(pgm_read_dword(&SHA256_IV[5]), f));
  store_be32(out_digest + 24, hw_add32(pgm_read_dword(&SHA256_IV[6]), g));
  store_be32(out_digest + 28, check_target ? h7_final : hw_add32(pgm_read_dword(&SHA256_IV[7]), h));
  return true;
}

// =========================================================================
// 7. TELEMETRY ('T'/'C') & MINING PROTOCOL HANDLERS ('M'/'B')
// =========================================================================
static uint16_t read_vcc_mv() {
  ADMUX = _BV(REFS0) | _BV(MUX3) | _BV(MUX2) | _BV(MUX1);
  delay(25);
  ADCSRA |= _BV(ADSC); while (ADCSRA & _BV(ADSC));
  ADCSRA |= _BV(ADSC); while (ADCSRA & _BV(ADSC));
  uint16_t adc = ADC;
  return (adc > 0) ? (uint16_t)(1125300UL / adc) : 0;
}

static int16_t read_die_temp_c() {
  ADMUX = _BV(REFS1) | _BV(REFS0) | _BV(MUX3);
  delay(25);
  ADCSRA |= _BV(ADSC); while (ADCSRA & _BV(ADSC));
  ADCSRA |= _BV(ADSC); while (ADCSRA & _BV(ADSC));
  int32_t adc = ADC;
  ADMUX = _BV(REFS0);
  return (int16_t)((adc * 10L - 3243L) / 12L);
}

static void send_ready_banner() {
  uint16_t vcc = read_vcc_mv();
  int16_t  tc  = read_die_temp_c();
  uint8_t  lmin = 255, lmax = 0;
  uint16_t sum16 = 0;

  #if USE_EXTERNAL_PULLUP
    lmin  = fast_settle_loops;
    lmax  = fast_settle_loops;
    sum16 = (uint16_t)fast_settle_loops * 16U;
  #else
    for (uint8_t i = 0; i < 16; i++) {
      uint8_t v = settle_lut[i];
      sum16 += v;
      if ((i >> 2) != (i & 3)) {
        if (v < lmin) lmin = v;
        if (v > lmax) lmax = v;
      }
    }
  #endif

  Serial.print(F("READY_2SC945 v3 ZeroALU-v5 lut_min="));
  Serial.print(lmin);
  Serial.print(F(" lut_max="));
  Serial.print(lmax);
  Serial.print(F(" avg_x16="));
  Serial.print(sum16);
  Serial.print(F(" and_l="));
  Serial.print(and_rise_loops);
  Serial.print(F(" heals="));
  Serial.print(hw_heals_total);
  Serial.print(F(" vcc_mv="));
  Serial.print(vcc);
  Serial.print(F(" temp_c="));
  Serial.println(tc);
}

static bool is_lower_hash256(const uint8_t cand[32], const uint8_t best[32]) {
  for (int8_t k = 31; k >= 0; k--) {
    if (cand[k] != best[k]) return cand[k] < best[k];
  }
  return false;
}

static void handle_cmd_M() {
  if (!has_hdr76_cache || memcmp(rx_buf, last_hdr76, 76) != 0) {
    update_hdr76_cache(rx_buf);
  }
  uint32_t nonce_le = load_le32(rx_buf + 76);
  uint8_t digest[32];
  for (uint8_t tries = 0; tries < 4; tries++) {
    sha256_double_nonce(nonce_le, false, 0, digest);
    #if ENABLE_CANARY_HEAL
      if (!run_debruijn_canary()) {
        bump_margins_on_fault();
        continue;
      }
    #endif
    break;
  }
  Serial.write('H');
  Serial.write(digest, 32);
}

static void handle_cmd_B() {
  if (!has_hdr76_cache || memcmp(rx_buf, last_hdr76, 76) != 0) {
    update_hdr76_cache(rx_buf);
  }
  uint32_t nonce    = load_le32(rx_buf + 76);
  uint16_t cnt      = (uint16_t)rx_buf[80] | ((uint16_t)rx_buf[81] << 8);
  uint32_t target32 = load_le32(rx_buf + 82);

  bool     check_target = (target32 != 0xFFFFFFFFUL);
  uint16_t done         = 0;
  uint8_t  flag         = 0;
  uint32_t best_nonce   = nonce;
  uint8_t  best_digest[32];
  uint8_t  cur_digest[32];
  memset(best_digest, 0xFF, 32);
  uint8_t  batch_heals  = 0;

  for (uint16_t i = 0; i < cnt; i++) {
    if (Serial.available() && Serial.peek() == 'A') {
      Serial.read();
      flag = 2;
      break;
    }

    bool hit = sha256_double_nonce(nonce, check_target, target32, cur_digest);
    done++;

    if (check_target) {
      if (hit) {
        flag = 1;
        best_nonce = nonce;
        memcpy(best_digest, cur_digest, 32);
        break;
      }
    } else {
      if (done == 1 || is_lower_hash256(cur_digest, best_digest)) {
        best_nonce = nonce;
        memcpy(best_digest, cur_digest, 32);
      }
    }

    nonce = hw_inc32(nonce);
  }

  #if ENABLE_CANARY_HEAL
    if (done > 0 && !run_debruijn_canary()) {
      bump_margins_on_fault();
      batch_heals = 1;
      done = 0;
      flag = 0;
    }
  #endif

  uint8_t resp[41];
  resp[0] = 'R';
  resp[1] = done & 0xFF;
  resp[2] = done >> 8;
  resp[3] = flag;
  store_le32(resp + 4, best_nonce);
  memcpy(resp + 8, best_digest, 32);
  resp[40] = batch_heals;
  Serial.write(resp, 41);
}

// =========================================================================
// 8. SETUP & NON-BLOCKING SERIAL LOOP
// =========================================================================
void setup() {
  DDRD = (DDRD & ~((1 << PD4) | (1 << PD5) | (1 << PD6) | (1 << PD7))) |
         (1 << PD2) | (1 << PD3);
  #if USE_EXTERNAL_PULLUP
    PORTD = PORTD & ~((1 << PD2) | (1 << PD3) | (1 << PD4) |
                      (1 << PD5) | (1 << PD6) | (1 << PD7));
  #else
    PORTD = (PORTD & ~((1 << PD2) | (1 << PD3) | (1 << PD5) | (1 << PD6))) |
            (1 << PD4) | (1 << PD7);
  #endif

  Serial.begin(BAUD_RATE);
  auto_calibrate_hardware();
  send_ready_banner();
}

void loop() {
  while (Serial.available() > 0) {
    uint8_t ch = Serial.read();
    if (rx_cmd == 0) {
      if (ch == 'M') {
        rx_cmd = 'M'; rx_pos = 0; rx_need = 80;
      } else if (ch == 'B') {
        rx_cmd = 'B'; rx_pos = 0; rx_need = 86;
      } else if (ch == 'T') {
        send_ready_banner();
      } else if (ch == 'C') {
        auto_calibrate_hardware();
        has_hdr76_cache = false;
        send_ready_banner();
      }
    } else {
      rx_buf[rx_pos++] = ch;
      if (rx_pos >= rx_need) {
        uint8_t cmd = rx_cmd;
        rx_cmd = 0; rx_pos = 0; rx_need = 0;
        if (cmd == 'M') handle_cmd_M();
        else if (cmd == 'B') handle_cmd_B();
      }
    }
  }
}
