#!/usr/bin/env python3
"""
Standalone pure-Python 3 stdlib zero-float verifier for Turan's pure power sum
constant C_42a (Erdos problem #519) uniform lower bound:

    R_n >= 5039/10000 = 0.5039  for all n >= 1,
    hence  C_42 >= 5039/10000 = 0.5039.

Strictly zero-float, zero-math: uses only exact Python arbitrary-precision `int`
directed interval arithmetic (scale SC = 2^40 = 1,099,511,627,776). Verifies:
  1. All global constants and algebraic identities in exact integer arithmetic:
     - q = 5039/10000, xi = q^2 - 1/4, c = 9653/10000
     - q^2 < 4*c^2*(1 - c^2)  (h >= c induction hypothesis)
     - t_max = (q - 1/2)/r < 5516/10^6  (where r = 1/sqrt(2))
     - Harmonic bound with alpha = 5/8, lambda = 17/200:
       * r*(r + lambda) + sqrt(xi) <= 5/8
       * (8*j + 5)^8 >= 8^8 * j^3 * (j + 1)^5  (all coeffs >= 0)
       * 8^8 * j * (j + 1)^5 * (j^2 + 1) >= (8*j + 5)^8  for all j >= 1
       * cHarm(100)^8 / (101^5 * (1 - 2/101)) <= 97/40
     - Shifted monotone variance SOS identity at c = 5/9:
       sum_{j=1}^{k-1} X_{j-1}*(j - 5k/9)^2 <= (s/108 + 25*vM/324) * k^3 * A
     - Exact Abel identity V1 = V1m + k*A*(s - v) adding (2/r)*(s - v)/k to wSub
     - Exact theta lower bound th >= max(1/k, t / (2*((1 - r)*(s + q) + t)))
  2. Per-slab verification across 18 contiguous slabs covering [0, 5516/10^6]:
     - Exact big-int 5th-vs-8th power harmonic check of iHi
     - Monotone fixed-point v-bounds check (vLo, vHi)
     - Outer-arc exclusion check (forcing |Im(y)| <= 44/100, Re(y) > 0)
     - Complete preorder binary split tree coverage of [0, 1]^8 with Rules 0-3
  3. AST zero-float / zero-math self-audit + 7 planted-error negative controls.
"""

import ast
import gzip
import hashlib
import multiprocessing
import os
import resource
import sys
import time

SH = 40
SC = 1 << SH
SC_M1 = SC - 1


def isqrt_floor(n: int) -> int:
    """Pure-integer exact floor(sqrt(n)) for n >= 0 (no math module)."""
    if n <= 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n: int) -> int:
    if n <= 0:
        return 0
    f = isqrt_floor(n)
    return f if f * f == n else f + 1


def floor_div(a: int, b: int) -> int:
    return a // b


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def iv_pt(x: int):
    return (x, x)


def iv_const(num: int, den: int):
    return ((num << SH) // den, -((-(num << SH)) // den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_clamp_nn(a):
    return (0 if a[0] < 0 else a[0], 0 if a[1] < 0 else a[1])


def iv_mul(a, b):
    alo, ahi = a
    blo, bhi = b
    if alo >= 0 and blo >= 0:
        return ((alo * blo) >> SH, (ahi * bhi + SC_M1) >> SH)
    p1 = alo * blo
    p2 = alo * bhi
    p3 = ahi * blo
    p4 = ahi * bhi
    mn = p1
    if p2 < mn:
        mn = p2
    if p3 < mn:
        mn = p3
    if p4 < mn:
        mn = p4
    mx = p1
    if p2 > mx:
        mx = p2
    if p3 > mx:
        mx = p3
    if p4 > mx:
        mx = p4
    return (mn >> SH, (mx + SC_M1) >> SH)


def iv_sq(a):
    alo, ahi = a
    if alo >= 0:
        return ((alo * alo) >> SH, (ahi * ahi + SC_M1) >> SH)
    if ahi <= 0:
        return ((ahi * ahi) >> SH, (alo * alo + SC_M1) >> SH)
    p1 = alo * alo
    p2 = ahi * ahi
    mx = p1 if p1 > p2 else p2
    return (0, (mx + SC_M1) >> SH)


def iv_div_pos(a, b):
    alo, ahi = a
    blo, bhi = b
    if blo <= 0:
        raise ValueError("iv_div_pos requires strictly positive denominator")
    lo = (alo << SH) // bhi if alo >= 0 else (alo << SH) // blo
    hi = -((-(ahi << SH)) // blo) if ahi >= 0 else -((-(ahi << SH)) // bhi)
    return (lo, hi)


def iv_sqrt_nn(a):
    alo = 0 if a[0] < 0 else a[0]
    ahi = 0 if a[1] < 0 else a[1]
    return (isqrt_floor(alo << SH), isqrt_ceil(ahi << SH))


def iv_sqrt_hi(a) -> int:
    if a[1] <= 0:
        return 0
    return isqrt_ceil(a[1] << SH)


# Global constants for q = 5039/10000 = 0.5039
Q_NUM = 5039
Q_DEN = 10000
XI_NUM = 4 * Q_NUM * Q_NUM - Q_DEN * Q_DEN
XI_DEN = 4 * Q_DEN * Q_DEN
C_NUM = 9653
C_DEN = 10000
T_MAX_NUM = 5516  # in units of 10^-6 (since 0.0039*sqrt(2) = 0.00551543... < 5516/10^6)

Q_IV = iv_const(Q_NUM, Q_DEN)
Q2_IV = iv_const(Q_NUM * Q_NUM, Q_DEN * Q_DEN)
R_IV = iv_sqrt_nn(iv_const(1, 2))
XI_IV = iv_const(XI_NUM, XI_DEN)
C_IV = iv_const(C_NUM, C_DEN)
ONE_IV = (SC, SC)
TWO_IV = (2 * SC, 2 * SC)
HALF_IV = (SC >> 1, SC >> 1)
FOUR_IV = (4 * SC, 4 * SC)
FIVE_IV = (5 * SC, 5 * SC)
ONE_PLUS_R_IV = iv_add(ONE_IV, R_IV)
ONE_MINUS_R_IV = iv_sub(ONE_IV, R_IV)
TWO_R_IV = iv_mul(TWO_IV, R_IV)
TWO_DIV_R_IV = iv_div_pos(TWO_IV, R_IV)
R_PLUS_INV_R_IV = iv_add(R_IV, iv_div_pos(ONE_IV, R_IV))

INV108_IV = iv_const(1, 108)
F25_324_IV = iv_const(25, 324)
INV48_IV = iv_const(1, 48)
INV16_IV = iv_const(1, 16)

# c0 = (r + 17/200) / (5/8) + max(1/(1 - r), 800/221)
_c0_t1 = iv_div_pos(iv_add(R_IV, iv_const(17, 200)), iv_const(5, 8))
_c0_t2a = iv_div_pos(ONE_IV, ONE_MINUS_R_IV)
_c0_t2b = iv_const(800, 221)
C0_HI = _c0_t1[1] + (_c0_t2a[1] if _c0_t2a[1] > _c0_t2b[1] else _c0_t2b[1])

M2A_C_IV = (
    iv_const(1, 4),
    iv_const(1, 2),
    iv_const(3, 4),
    iv_const(1, 1),
)
M2A_V_IV = (
    iv_const(7, 48),
    iv_const(1, 12),
    iv_const(7, 48),
    iv_const(1, 3),
)
NINETEEN_100_IV = iv_const(19, 100)


def verify_global_identities() -> None:
    """Exact integer verification of all analytic constants & algebraic identities."""
    # 1. q^2 < 4 * c^2 * (1 - c^2)  (for h >= c induction)
    assert Q_NUM * Q_NUM * (C_DEN**4) < 4 * (C_NUM**2) * (C_DEN**2 - C_NUM**2) * (Q_DEN**2)

    # 2. t_max = (q - 1/2)/r < T_MAX_NUM/10^6
    #    <=> 2 * (2*Q_NUM - Q_DEN)^2 * 10^12 < T_MAX_NUM^2 * (2*Q_DEN)^2
    assert 2 * ((2 * Q_NUM - Q_DEN) ** 2) * (10**12) < (T_MAX_NUM**2) * ((2 * Q_DEN) ** 2)

    # 3. Harmonic exponent alpha = 5/8, lambda = 17/200:
    #    Need r*(r + 17/200) + sqrt(xi) <= 5/8  <=>  (17/200)*r + sqrt(xi) <= 1/8
    lhs = iv_add(iv_mul(iv_const(17, 200), R_IV), iv_sqrt_nn(XI_IV))
    assert lhs[1] <= iv_const(1, 8)[0], f"alpha=5/8 condition failed: {lhs}"

    # 4. Verify (1/(2*lam))/(1 + 5/8) = 800/221 > 1/(1 - r)
    assert _c0_t2b[0] > _c0_t2a[1]

    # 5. Verify polynomial identities for cHarm(m) = prod_{j=1}^m (1 + 5/(8*j))
    def comb(n: int, k: int) -> int:
        res = 1
        for i in range(k):
            res = res * (n - i) // (i + 1)
        return res

    p1 = [comb(5, a) for a in range(6)]
    rhs = [comb(8, a) * (8**a) * (5 ** (8 - a)) for a in range(9)]
    lhs_mono = [0] * 9
    for a in range(6):
        lhs_mono[a + 3] = (8**8) * p1[a]
    for a in range(9):
        assert rhs[a] - lhs_mono[a] >= 0

    p2 = [0] * 8
    for a in range(6):
        p2[a] += p1[a]
        p2[a + 2] += p1[a]
    lhs_step = [0] * 9
    for a in range(8):
        lhs_step[a + 1] = (8**8) * p2[a]
    diff = [lhs_step[a] - rhs[a] for a in range(9)]
    shift = [0] * 9
    for a in range(9):
        for b in range(a + 1):
            shift[b] += diff[a] * comb(a, b)
    for c in shift:
        assert c >= 0

    # Exact big-int check at m = 100: cHarm(100)^8 / (101^5 * (1 - 2/101)) <= 97/40
    num, den = 1, 1
    for j in range(1, 101):
        num *= 8 * j + 5
        den *= 8 * j
    assert 40 * (num**8) <= 97 * (den**8) * (101**4) * 99

    # 6. Verify shifted monotone variance SOS polynomial identity at c = 5/9:
    #    For k = m + r (m >= 1, r >= 1):
    #    108 * ((1/108)*k^3 + (25/324)*k^2*r - sum_{j=m}^{k-1} (j - 5k/9)^2)
    #    = (m - 1)*(m - 5*r)^2 + m^2 + 38*m*r + 19*r*(r - 1) + r > 0.
    #    Verify degree-3 bivariate polynomial equality at 4x4 grid (uniquely determines cubic).
    for m in range(1, 5):
        for r in range(1, 5):
            k = m + r
            # 324 * ((1/108)*k^3 + (25/324)*k^2*r - sum_{j=m}^{k-1} (j - 5k/9)^2)
            # = 3*k^3 + 25*k^2*r - 4 * sum_{j=m}^{k-1} (9*j - 5*k)^2
            lhs_sos = 3 * (k**3) + 25 * (k**2) * r - 4 * sum((9 * j - 5 * k) ** 2 for j in range(m, k))
            rhs_sos = 3 * ((m - 1) * ((m - 5 * r) ** 2) + m * m + 38 * m * r + 19 * r * (r - 1) + r)
            assert lhs_sos == rhs_sos and rhs_sos > 0


def check_iHi(tHiNum: int, iHi: int) -> bool:
    """Exact big-int check: (iHi/SC)^5 >= (97/40) * ((C0_HI/SC) * (tHiNum/10^6))^8."""
    if iHi < 0:
        return False
    if iHi >= (SC >> 1):
        return True
    lhs = 40 * (iHi**5) * (SC**3) * (10**48)
    rhs = 97 * ((C0_HI * tHiNum) ** 8)
    return lhs >= rhs


def check_v_bounds(tHiNum: int, iHi: int, vLo: int, vHi: int) -> bool:
    """Verify vLo <= v <= vHi via valid fixed-point step from vh_0 = (r + tHi).hi."""
    if vLo <= 0 or vLo > vHi:
        return False
    tHiIv = iv_const(tHiNum, 1000000)
    vh = iv_add(R_IV, tHiIv)[1]
    for _ in range(25):
        vhIv = (vh, vh)
        dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))))
        num = iv_add(
            ONE_IV,
            iv_add(
                dv,
                iv_add(
                    iv_div_pos(tHiIv, R_IV),
                    iv_mul(R_IV, iv_mul(iv_add(R_IV, tHiIv), (iHi, iHi))),
                ),
            ),
        )
        nxt = iv_div_pos(num, R_PLUS_INV_R_IV)[1]
        if nxt < vh:
            vh = nxt
        else:
            break
    if vh > vHi:
        return False
    vhIv = (vHi, vHi)
    dv = iv_sqrt_nn(iv_mul(vhIv, iv_add(iv_mul(TWO_IV, iv_mul(XI_IV, vhIv)), iv_mul(TWO_IV, tHiIv))))
    vLo_calc = iv_div_pos(iv_sub(ONE_IV, dv), R_PLUS_INV_R_IV)[0]
    return vLo <= vLo_calc


def check_outer_arc(tLoNum: int, tHiNum: int, iHi: int, vLo: int, vHi: int) -> bool:
    """Verify Re(y) <= 9/10 implies |w0| > q, forcing |Im(y)| <= 44/100 and Re(y) > 0."""
    if vLo <= 0:
        return False
    tIv = ((tLoNum << SH) // 1000000, -((-(tHiNum << SH)) // 1000000))
    sIv = iv_add(R_IV, tIv)
    rV = iv_div_pos(sIv, (vLo, vHi))
    baseSqLo = iv_mul(NINETEEN_100_IV, iv_sq(rV))[0]
    baseLo = isqrt_floor(baseSqLo << SH) if baseSqLo > 0 else 0
    shiftHi = iv_div_pos(iv_mul((iHi, iHi), iv_add(sIv, Q_IV)), (vLo, vLo))[1]
    return baseLo - shiftHi > Q_IV[1]


def select_m2(mode: int, s, vM, mNorm, gamM, q0Hi: int, remNumHi: int, wSubLo: int, tTermHi: int) -> int:
    if mode == 0:
        return mNorm[1]
    if mode == 1:
        rg = iv_mul(R_IV, gamM)
        if rg[0] <= 0:
            return mNorm[1]
        cg = iv_div_pos(TWO_IV, rg)
        varFac = iv_add(iv_mul(s, INV108_IV), iv_mul(vM, F25_324_IV))
        rn = 0 if remNumHi < 0 else remNumHi
        sq = iv_sqrt_hi(iv_mul(varFac, (rn, rn)))
        base = SC - wSubLo + tTermHi
        num = (base + ((cg[0] * sq) >> SH), base + ((cg[1] * sq + SC_M1) >> SH))
        den = (SC + cg[0], SC + cg[1])
        return iv_div_pos(num, den)[1]
    if mode == 7:
        rg = iv_mul(R_IV, gamM)
        if rg[0] <= 0:
            return mNorm[1]
        cg = iv_div_pos(TWO_IV, rg)
        varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV))
        rn = 0 if remNumHi < 0 else remNumHi
        sq = iv_sqrt_hi(iv_mul(varFac, (rn, rn)))
        base = SC - wSubLo + tTermHi
        num = (base + ((cg[0] * sq) >> SH), base + ((cg[1] * sq + SC_M1) >> SH))
        den = (SC + cg[0], SC + cg[1])
        return iv_div_pos(num, den)[1]
    if mode == 2:
        varFac = iv_add(iv_mul(s, INV48_IV), iv_mul(vM, INV16_IV))
        q0p = 0 if q0Hi < 0 else q0Hi
        sq = iv_sqrt_hi(iv_mul(varFac, (q0p, q0p)))
        lin = iv_mul(HALF_IV, iv_mul(iv_sub(gamM, R_IV), vM))
        b2r_hi = lin[1] + sq
        num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi
        return -((-num_hi) // 5)
    if 3 <= mode <= 6:
        k = mode - 3
        q0p = 0 if q0Hi < 0 else q0Hi
        sq = iv_sqrt_hi(iv_mul(iv_mul(s, M2A_V_IV[k]), (q0p, q0p)))
        lin = iv_mul(M2A_C_IV[k], iv_mul(iv_sub(gamM, R_IV), vM))
        b2r_hi = lin[1] + sq
        num_hi = SC - wSubLo + tTermHi + 4 * b2r_hi
        return -((-num_hi) // 5)
    raise ValueError(f"Invalid m2Mode: {mode}")


def check_leaf(ranges, idx, sh, leaf_tokens) -> bool:
    rule = int(leaf_tokens[1])
    # Map dyadic intervals inline
    r0_lo, r0_w = ranges[0]
    i0, s0 = idx[0], sh[0]
    v = (r0_lo + ((r0_w * i0) >> s0), r0_lo + ((r0_w * (i0 + 1) + (1 << s0) - 1) >> s0))

    r1_lo, r1_w = ranges[1]
    i1, s1 = idx[1], sh[1]
    invK = (r1_lo + ((r1_w * i1) >> s1), r1_lo + ((r1_w * (i1 + 1) + (1 << s1) - 1) >> s1))

    r2_lo, r2_w = ranges[2]
    i2, s2 = idx[2], sh[2]
    th = (r2_lo + ((r2_w * i2) >> s2), r2_lo + ((r2_w * (i2 + 1) + (1 << s2) - 1) >> s2))

    r3_lo, r3_w = ranges[3]
    i3, s3 = idx[3], sh[3]
    z = (r3_lo + ((r3_w * i3) >> s3), r3_lo + ((r3_w * (i3 + 1) + (1 << s3) - 1) >> s3))

    r4_lo, r4_w = ranges[4]
    i4, s4 = idx[4], sh[4]
    uRe = (r4_lo + ((r4_w * i4) >> s4), r4_lo + ((r4_w * (i4 + 1) + (1 << s4) - 1) >> s4))

    r5_lo, r5_w = ranges[5]
    i5, s5 = idx[5], sh[5]
    h = (r5_lo + ((r5_w * i5) >> s5), r5_lo + ((r5_w * (i5 + 1) + (1 << s5) - 1) >> s5))

    r6_lo, r6_w = ranges[6]
    i6, s6 = idx[6], sh[6]
    yIm = (r6_lo + ((r6_w * i6) >> s6), r6_lo + ((r6_w * (i6 + 1) + (1 << s6) - 1) >> s6))

    r7_lo, r7_w = ranges[7]
    i7, s7 = idx[7], sh[7]
    tIv = (r7_lo + ((r7_w * i7) >> s7), r7_lo + ((r7_w * (i7 + 1) + (1 << s7) - 1) >> s7))

    s = (R_IV[0] + tIv[0], R_IV[1] + tIv[1])

    # Tightening 2: th >= max(invK, t / (2 * ((1 - r)*(s + q) + t)))
    cEta = iv_mul(ONE_MINUS_R_IV, (s[0] + Q_IV[0], s[1] + Q_IV[1]))
    thLb2 = (tIv[0] << SH) // (2 * (cEta[1] + tIv[1]))
    thMinLo = invK[0] if invK[0] > thLb2 else thLb2
    if th[1] < thMinLo:
        return rule == 0
    if th[0] < thMinLo:
        th = (thMinLo, th[1])

    sInvK = iv_mul(s, invK)
    vM = (v[0] - sInvK[1], v[1] - sInvK[0])
    if vM[1] <= 0:
        return rule == 0
    if vM[0] <= 0:
        return False

    v_div_r = iv_div_pos(v, R_IV)
    th_t_div_r = iv_div_pos(iv_mul(th, tIv), R_IV)
    mNorm = (SC - v_div_r[1] + th_t_div_r[0], SC - v_div_r[0] + th_t_div_r[1])
    if mNorm[1] <= 0:
        return rule == 0
    if mNorm[0] <= 0:
        return False

    gamM = iv_div_pos(mNorm, vM)
    if gamM[0] <= 0:
        return False

    oneMinusTh = (SC - th[1], SC - th[0])
    thMinusInvK = iv_clamp_nn((th[0] - invK[1], th[1] - invK[0]))
    q0_t1 = iv_mul(TWO_IV, iv_mul(XI_IV, vM))
    q0_t2 = iv_mul(TWO_IV, iv_mul(oneMinusTh, tIv))
    q0_t3 = iv_mul(TWO_IV, iv_mul(Q2_IV, iv_mul(ONE_PLUS_R_IV, iv_mul(thMinusInvK, tIv))))
    Q0 = (q0_t1[0] + q0_t2[0] - q0_t3[1], q0_t1[1] + q0_t2[1] - q0_t3[0])

    # Exact: mNorm - r*vM = 1 - (r + 1/r)*v + th*t/r + r*s*invK
    rpv = iv_mul(R_PLUS_INV_R_IV, v)
    rsinv = iv_mul(R_IV, sInvK)
    diffM = (SC - rpv[1] + th_t_div_r[0] + rsinv[0], SC - rpv[0] + th_t_div_r[1] + rsinv[1])
    remSub = iv_div_pos(iv_sq(diffM), vM)
    remNum = (Q0[0] - remSub[1], Q0[1] - remSub[0])
    if rule == 0:
        if remNum[1] < 0:
            return True
        half_s2 = iv_mul(HALF_IV, iv_sq(s))
        return (Q2_IV[1] - half_s2[0]) <= 0

    half_s2 = iv_mul(HALF_IV, iv_sq(s))
    PVal = (Q2_IV[0] - half_s2[1], Q2_IV[1] - half_s2[0])
    if PVal[1] <= 0:
        return False
    PValNN = (0 if PVal[0] < 0 else PVal[0], PVal[1])

    twoZP = iv_mul(TWO_IV, iv_mul(z, PValNN))
    sq2zP = iv_sqrt_nn(twoZP)
    uSq2 = iv_mul(uRe, sq2zP)
    reMu = iv_div_pos((s[0] + uSq2[0], s[1] + uSq2[1]), TWO_R_IV)
    uReSq = iv_sq(uRe)
    imMuSq = iv_add(iv_mul(HALF_IV, iv_sq((s[0] - uSq2[1], s[1] - uSq2[0]))), iv_mul((SC - uReSq[1], SC - uReSq[0]), twoZP))
    imMu = iv_sqrt_nn(imMuSq)

    yImSq = iv_sq(yIm)
    yRe = iv_sqrt_nn((SC - yImSq[1], SC - yImSq[0]))
    rV = iv_div_pos(s, v)
    tauK = iv_div_pos(invK, v)

    r_reMu = iv_mul(R_IV, reMu)
    r_imMu = iv_mul(R_IV, imMu)
    smuRe = (s[0] - r_reMu[1], s[1] - r_reMu[0])
    smuIm = (-r_imMu[1], -r_imMu[0])
    ysmuRe = iv_sub(iv_mul(yRe, smuRe), iv_mul(yIm, smuIm))
    ysmuIm = iv_add(iv_mul(yRe, smuIm), iv_mul(yIm, smuRe))
    rVyRe = iv_mul(rV, yRe)
    rVyIm = iv_mul(rV, yIm)
    tk_re = iv_mul(tauK, ysmuRe)
    tk_im = iv_mul(tauK, ysmuIm)
    w0Re = (2 * h[0] - rVyRe[1] - tk_re[1], 2 * h[1] - rVyRe[0] - tk_re[0])
    w0Im = (-rVyIm[1] - tk_im[1], -rVyIm[0] - tk_im[0])
    w0Sq = iv_add(iv_sq(w0Re), iv_sq(w0Im))

    if rule == 1:
        return w0Sq[0] > Q2_IV[1]

    m2Mode = int(leaf_tokens[2])
    # Tightening 1: exact V1 = V1m + k*A*(s - v) adds (2/r)*max(0, s - v)*invK to wSubLo
    th_t = iv_mul(th, tIv)
    wSubBase = iv_div_pos((v[0] - th_t[1], v[1] - th_t[0]), R_IV)[0]
    if wSubBase < 0:
        wSubBase = 0
    wSubLo = (wSubBase * invK[0]) >> SH
    svDiff = iv_clamp_nn((s[0] - v[1], s[1] - v[0]))
    v1SubLo = iv_mul(TWO_DIV_R_IV, iv_mul(svDiff, invK))[0]
    if v1SubLo > 0:
        wSubLo += v1SubLo

    minHtHi = th[1] if th[1] < (SC >> 1) else (SC >> 1)
    tTermHi = iv_div_pos(iv_mul(TWO_IV, iv_mul((minHtHi, minHtHi), (tIv[1], tIv[1]))), R_IV)[1]

    m2Hi = select_m2(m2Mode, s, vM, mNorm, gamM, Q0[1], remNum[1], wSubLo, tTermHi)

    hyRe = iv_mul(h, yRe)
    hyIm = iv_mul(h, yIm)
    rhyRe = (rV[0] - hyRe[1], rV[1] - hyRe[0])
    rhyIm = (-hyIm[1], -hyIm[0])

    # Exact v^2 * |R - h*y|^2 = (s - v*h*yRe)^2 + (v*h*yIm)^2
    vhIv = iv_mul(v, h)
    vhyRe = iv_mul(vhIv, yRe)
    vhyIm = iv_mul(vhIv, yIm)
    vrhyRe = (s[0] - vhyRe[1], s[1] - vhyRe[0])
    vrhyIm = (-vhyIm[1], -vhyIm[0])
    vdSqLo = iv_add(iv_sq(vrhyRe), iv_sq(vrhyIm))[0]
    if vdSqLo < 0:
        vdSqLo = 0
    sig2Hi = iv_mul((SC - z[1], SC - z[0]), PValNN)[1]
    if sig2Hi < 0:
        sig2Hi = 0
    radArgHi = m2Hi - vdSqLo
    if radArgHi < 0:
        radArgHi = 0

    remVar = iv_div_pos(iv_clamp_nn(remNum), v)
    s_tauK = iv_mul(s, tauK)
    scaleV = (0 if (SC - s_tauK[1]) < 0 else (SC - s_tauK[1]), SC - s_tauK[0])
    bUHi = iv_mul(tauK, iv_mul(s, Q_IV))[1]
    sr_hi = iv_sqrt_hi(((sig2Hi * radArgHi) >> SH, (sig2Hi * radArgHi + SC_M1) >> SH))
    bHi = iv_div_pos(((scaleV[0] * sr_hi) >> SH, (scaleV[1] * sr_hi + SC_M1) >> SH), mNorm)[1] + bUHi
    vM_div_mNorm = iv_div_pos(vM, mNorm)
    rv_hi = iv_sqrt_hi(remVar)
    kHi = (vM_div_mNorm[1] * rv_hi + SC_M1) >> SH
    if kHi < 0:
        kHi = 0

    fac1 = iv_mul(vM_div_mNorm, R_IV)
    c1Re = iv_mul(fac1, iv_sub(iv_mul(reMu, rhyRe), iv_mul(imMu, rhyIm)))
    c1Im = iv_mul(fac1, iv_add(iv_mul(reMu, rhyIm), iv_mul(imMu, rhyRe)))
    c2Re = iv_mul(h, w0Re)
    c2Im = iv_mul(h, w0Im)
    hSq = iv_sq(h)
    r2Hi = iv_sqrt_hi(iv_clamp_nn(iv_mul((SC - hSq[1], SC - hSq[0]), (Q2_IV[0] - w0Sq[1], Q2_IV[1] - w0Sq[0]))))

    if rule == 2:
        dRe = (c1Re[0] - c2Re[1], c1Re[1] - c2Re[0])
        dIm = (c1Im[0] - c2Im[1], c1Im[1] - c2Im[0])
        dist = iv_sqrt_nn(iv_add(iv_sq(dRe), iv_sq(dIm)))
        c2Norm = iv_sqrt_nn(iv_add(iv_sq(c2Re), iv_sq(c2Im)))
        mMin = c2Norm[0] - r2Hi
        if mMin < 0:
            mMin = 0
        mMinSq = iv_sq((mMin, mMin))
        sqTerm = iv_sqrt_hi(iv_clamp_nn((Q2_IV[0] - mMinSq[1], Q2_IV[1] - mMinSq[0])))
        kTerm = (kHi * sqTerm + SC_M1) >> SH
        return (dist[0] - r2Hi - bHi - kTerm) > 0

    if rule == 3:
        exI = int(leaf_tokens[3])
        eyI = int(leaf_tokens[4])
        m0xI = int(leaf_tokens[5])
        m0yI = int(leaf_tokens[6])
        if exI == 0 and eyI == 0:
            return False
        eNorm = iv_sqrt_nn(iv_const(exI * exI + eyI * eyI, 100000000))
        eRe = iv_div_pos(iv_const(exI, 10000), eNorm)
        eIm = iv_div_pos(iv_const(eyI, 10000), eNorm)
        m0Re = iv_const(m0xI, 10000)
        m0Im = iv_const(m0yI, 10000)
        m0Sq = iv_add(iv_sq(m0Re), iv_sq(m0Im))
        s0Sq = (Q2_IV[0] - m0Sq[1], Q2_IV[1] - m0Sq[0])
        if s0Sq[0] <= 0:
            return False
        s0 = iv_sqrt_nn(s0Sq)
        if s0[0] <= 0:
            return False
        ks = iv_div_pos((kHi, kHi), s0)
        kmx = iv_mul(ks, m0Re)
        kmy = iv_mul(ks, m0Im)
        wRe = (eRe[0] - kmx[1], eRe[1] - kmx[0])
        wIm = (eIm[0] - kmy[1], eIm[1] - kmy[0])
        wNorm = iv_sqrt_nn(iv_add(iv_sq(wRe), iv_sq(wIm)))
        term1 = iv_add(iv_mul(c1Re, eRe), iv_mul(c1Im, eIm))
        term2 = iv_add(iv_mul(c2Re, wRe), iv_mul(c2Im, wIm))
        term3 = iv_mul(ks, Q2_IV)
        term4 = ((r2Hi * wNorm[0]) >> SH, (r2Hi * wNorm[1] + SC_M1) >> SH)
        return (term1[0] - term2[1] - term3[1] - term4[1] - bHi) > 0

    return False


def _verify_slab_worker(args):
    """Verify complete preorder binary split tree for a single slab."""
    s_idx, tLoNum, tHiNum, iHi, vLo, vHi, slab_lines = args
    tIv = ((tLoNum << SH) // 1000000, -((-(tHiNum << SH)) // 1000000))
    y_lim = (44 * SC) // 100
    ranges = (
        (vLo, vHi - vLo),
        (0, iHi),
        (0, SC),
        (0, SC),
        (-SC, 2 * SC),
        (C_IV[0], SC - C_IV[0]),
        (-y_lim, 2 * y_lim),
        (tIv[0], tIv[1] - tIv[0]),
    )
    stack = [([0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0])]
    rule_counts = [0, 0, 0, 0]
    leaves = 0
    pos = 0
    n_lines = len(slab_lines)
    while stack:
        if pos >= n_lines:
            raise AssertionError(f"Unexpected EOF in slab {s_idx}")
        idx, sh = stack.pop()
        tok = slab_lines[pos].split()
        pos += 1
        if not tok:
            raise AssertionError(f"Empty line inside slab {s_idx}")
        t0 = tok[0]
        if t0 == "S":
            d = int(tok[1])
            if not (0 <= d < 8):
                raise AssertionError(f"Invalid split dim {d}")
            l_idx = idx[:]
            l_sh = sh[:]
            l_sh[d] += 1
            l_idx[d] = idx[d] << 1
            r_idx = idx[:]
            r_sh = sh[:]
            r_sh[d] += 1
            r_idx[d] = (idx[d] << 1) | 1
            stack.append((r_idx, r_sh))
            stack.append((l_idx, l_sh))
        elif t0 == "L":
            if not check_leaf(ranges, idx, sh, tok):
                raise AssertionError(f"Leaf check failed at slab {s_idx}, idx={idx}, sh={sh}, tok={tok}")
            r = int(tok[1])
            rule_counts[r] += 1
            leaves += 1
        else:
            raise AssertionError(f"Unknown node token: {tok}")

    while pos < n_lines:
        if slab_lines[pos].strip():
            raise AssertionError(f"Unexpected trailing line in slab {s_idx}: {slab_lines[pos].strip()}")
        pos += 1
    return leaves, rule_counts


def verify_certificate_lines(lines, workers: int = 1):
    """Verify full certificate given a list of lines. Returns stats dict or raises AssertionError."""
    verify_global_identities()

    if not lines:
        raise AssertionError("Empty certificate")
    header = lines[0].strip().split()
    if len(header) != 4 or header[0] != "C42A_LB_CERT":
        raise AssertionError(f"Bad header: {header}")
    q_num, q_den, num_slabs = int(header[1]), int(header[2]), int(header[3])
    if q_num != Q_NUM or q_den != Q_DEN:
        raise AssertionError(f"Header q={q_num}/{q_den} does not match certified {Q_NUM}/{Q_DEN}")

    # Pass 1: validate all slab headers for contiguity, coverage >= T_MAX_NUM, iHi, vBounds, outerArc
    slab_positions = [i for i, ln in enumerate(lines) if ln.startswith("SLAB ")]
    if len(slab_positions) != num_slabs:
        raise AssertionError(f"Expected {num_slabs} SLAB headers, found {len(slab_positions)}")
    if slab_positions[0] != 1:
        raise AssertionError(f"Unexpected lines before slab 0 at line {slab_positions[0]}")

    expected_t_lo = 0
    slab_tasks = []
    for s_idx, pos in enumerate(slab_positions):
        s_line = lines[pos].strip().split()
        if len(s_line) != 6:
            raise AssertionError(f"Malformed SLAB header at slab {s_idx}: {s_line}")
        tLoNum, tHiNum, iHi, vLo, vHi = (int(x) for x in s_line[1:])
        if tLoNum != expected_t_lo or tHiNum <= tLoNum:
            raise AssertionError(f"Non-contiguous slab {s_idx}: [{tLoNum}, {tHiNum}] vs expected {expected_t_lo}")
        if not check_iHi(tHiNum, iHi):
            raise AssertionError(f"Slab {s_idx}: iHi={iHi} fails exact harmonic bound")
        if not check_v_bounds(tHiNum, iHi, vLo, vHi):
            raise AssertionError(f"Slab {s_idx}: v bounds [{vLo}, {vHi}] fail")
        if not check_outer_arc(tLoNum, tHiNum, iHi, vLo, vHi):
            raise AssertionError(f"Slab {s_idx}: outer arc check failed")
        end_pos = slab_positions[s_idx + 1] if (s_idx + 1 < num_slabs) else len(lines)
        slab_tasks.append((s_idx, tLoNum, tHiNum, iHi, vLo, vHi, lines[pos + 1 : end_pos]))
        expected_t_lo = tHiNum
    if expected_t_lo < T_MAX_NUM:
        raise AssertionError(f"Slabs end at {expected_t_lo} < T_MAX_NUM={T_MAX_NUM}")

    # Pass 2: verify every preorder binary split tree covering [0, 1]^8 in each slab
    total_leaves = 0
    rule_counts = [0, 0, 0, 0]
    if workers > 1 and num_slabs > 1:
        with multiprocessing.Pool(processes=workers) as pool:
            results = pool.map(_verify_slab_worker, slab_tasks)
    else:
        results = [_verify_slab_worker(t) for t in slab_tasks]

    for leaves, rc in results:
        total_leaves += leaves
        for i in range(4):
            rule_counts[i] += rc[i]

    return {
        "q_num": q_num,
        "q_den": q_den,
        "num_slabs": num_slabs,
        "t_covered": expected_t_lo,
        "total_leaves": total_leaves,
        "rule_counts": rule_counts,
    }


def ast_zero_float_audit(script_path: str) -> None:
    """AST-audit this script to certify zero floats, zero math/numpy imports, zero `/`."""
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    banned_imports = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "gmpy2", "flint"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    raise AssertionError(f"Banned import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_imports:
                raise AssertionError(f"Banned import-from: {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError(f"Reference to float at line {node.lineno}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True-division `/` operator found at line {node.lineno}")


def run_negative_controls(raw_lines):
    """Run 7 planted-error negative controls; every control MUST be rejected."""
    slab_idxs = [i for i, l in enumerate(raw_lines) if l.startswith("SLAB ")]
    controls = []

    # Control 1: Tamper header q (5040/10000 instead of 5039/10000)
    c1 = list(raw_lines)
    c1[0] = "C42A_LB_CERT 5040 10000 " + raw_lines[0].split()[3] + "\n"
    controls.append(("NC1_tampered_q_header", c1))

    # Control 2: Gap in slab coverage (shift slab 1 tLoNum by +1)
    c2 = list(raw_lines)
    p = c2[slab_idxs[1]].split()
    p[1] = str(int(p[1]) + 1)
    c2[slab_idxs[1]] = " ".join(p) + "\n"
    controls.append(("NC2_slab_coverage_gap", c2))

    # Control 3: Truncate last slab below t_max (tHiNum = 5500 < 5516)
    c3 = list(raw_lines)
    p = c3[slab_idxs[-1]].split()
    p[2] = "5500"
    c3[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC3_truncated_t_max", c3))

    # Control 4: Forge too-small iHi on last slab (violates exact harmonic bound)
    c4 = list(raw_lines)
    p = c4[slab_idxs[-1]].split()
    p[3] = str(int(p[3]) // 2)
    c4[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC4_forged_small_iHi", c4))

    # Control 5: Forge too-narrow vHi on last slab (violates v_step_bounds)
    c5 = list(raw_lines)
    p = c5[slab_idxs[-1]].split()
    p[5] = str(int(p[5]) - (SC // 100))
    c5[slab_idxs[-1]] = " ".join(p) + "\n"
    controls.append(("NC5_forged_vHi", c5))

    # Control 6: Drop a leaf from slab 0 split tree (incomplete [0,1]^8 cover)
    c6 = list(raw_lines)
    first_leaf = next(i for i, l in enumerate(c6) if l.startswith("L "))
    del c6[first_leaf]
    controls.append(("NC6_missing_leaf_incomplete_tree", c6))

    # Control 7: Flip sign of separating-hyperplane witness e on a Rule-3 leaf in slab 0
    c7 = list(raw_lines)
    first_r3 = next(i for i, l in enumerate(c7) if l.startswith("L 3 "))
    p = c7[first_r3].split()
    p[3] = str(-int(p[3]))
    p[4] = str(-int(p[4]))
    c7[first_r3] = " ".join(p) + "\n"
    controls.append(("NC7_flipped_hyperplane_witness", c7))

    passed = 0
    for name, mod_lines in controls:
        try:
            verify_certificate_lines(mod_lines, workers=1)
        except (AssertionError, ValueError) as exc:
            passed += 1
            print(f"  [PASS] {name}: rejected ({exc})")
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return passed, len(controls)


def load_cert_bytes(path: str) -> bytes:
    with open(path, "rb") as f:
        return f.read()


def main():
    default_cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_5039_10000.txt.gz")
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    cert_path = args[0] if args else default_cert
    run_ctrls = "--no-controls" not in sys.argv
    single_thread = "--single-thread" in sys.argv
    cpu_cnt = os.cpu_count() or 1
    workers = 1 if single_thread else (8 if cpu_cnt >= 8 else cpu_cnt)

    ast_zero_float_audit(__file__)
    print("[OK] AST zero-float / zero-math audit passed.")

    t0 = time.monotonic_ns()
    file_bytes = load_cert_bytes(cert_path)
    file_sha256 = hashlib.sha256(file_bytes).hexdigest()
    if cert_path.endswith(".gz"):
        raw_bytes = gzip.decompress(file_bytes)
    else:
        raw_bytes = file_bytes
    raw_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    raw_lines = raw_bytes.decode("ascii").splitlines(keepends=True)

    stats = verify_certificate_lines(raw_lines, workers=workers)
    verify_ms = (time.monotonic_ns() - t0) // 1_000_000

    print(
        f"[CERTIFIED] R_n >= {stats['q_num']}/{stats['q_den']} (0.5039) "
        f"for all n >= 1; C_42 >= 5039/10000 = 0.5039"
    )
    print(f"  File SHA-256        : {file_sha256}")
    if cert_path.endswith(".gz"):
        print(f"  Raw cert SHA-256    : {raw_sha256}")
    print(f"  Slabs / t_max       : {stats['num_slabs']} slabs covering [0, {stats['t_covered']}/10^6]")
    print(
        f"  Total leaves        : {stats['total_leaves']} "
        f"(R0={stats['rule_counts'][0]}, R1={stats['rule_counts'][1]}, "
        f"R2={stats['rule_counts'][2]}, R3={stats['rule_counts'][3]})"
    )
    print(f"  Verify runtime      : {verify_ms} ms (workers={workers})")

    if run_ctrls:
        print("Running planted-error negative controls...")
        passed, total = run_negative_controls(raw_lines)
        total_ms = (time.monotonic_ns() - t0) // 1_000_000
        print(f"[OK] Negative controls: {passed}/{total} rejected (total runtime: {total_ms} ms).")

    rss_raw = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mb = rss_raw // (1024 * 1024) if sys.platform == "darwin" else rss_raw // 1024
    print(f"  Peak RSS            : {rss_mb} MB")


if __name__ == "__main__":
    main()
