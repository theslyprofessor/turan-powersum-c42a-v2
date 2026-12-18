# C_42a (Turan's Pure Power Sum Constant / Erdos Problem #519) Lower Bound v2

## Result

Uniform lower bound for all positive integers $n \ge 1$:

$$R_n \ge \frac{5039}{10000} = 0.5039, \qquad C_{42} \ge \frac{5039}{10000} = 0.5039.$$

- Gain over live `constants/42a.md` record (`0.5037`, `[Tir2026-42a]`): `+0.0002` (`+5.41%` in margin above `1/2`).
- Gain over PR #1078 (`0.50385`): `+0.00005` (`+1.30%` in margin above `1/2`).

## Analytic Tightenings over v1 (`0.5037`)

Building on the Biro first-escape framework (`r = 1/sqrt(2)`, harmonic `alpha = 5/8`, `lambda = 17/200`, exact Abel summation in `Q0`):

1. **Exact index-shift identity for `V1 = sum_{j=0}^{k-1} j X_j`**:
   Replacing the loose monotonicity drop `V1 >= V1m` by the exact identity
   $$V_1 = V_{1m} + k X_{k-1} - V = V_{1m} + k A (s - v)$$
   adds the nonnegative exact term $(2/r)(s - v)/k$ to the subtracted `wSub` term in both `m2a` and `m2b`.

2. **Exact lower bound on the defect-distribution parameter `theta`**:
   For every $1 \le j \le k - 1$, triangle inequality and Newton identity `N1` give
   $$0 \le \delta_j - \delta_{j-1} \le (1 - r) a_j \le \frac{(1 - r)(s + q) A}{j} = \frac{c_\eta A}{j}.$$
   Summing $(k - j)(\delta_j - \delta_{j-1})$ with cutoff $M = \lfloor k y \rfloor + 1$ at $y = t / (c_\eta + t)$ yields
   $$\theta \ge \max\left(\frac{1}{k},\ \frac{t}{2((1 - r)(s + q) + t)}\right)$$
   for every $k \ge 2$, cutting off the worst-case `theta = 1/k` corner in `Q0` and `mNorm`.

3. **Shifted monotone variance SOS identity at `c = 5/9`**:
   Because `X_{j-1}` is non-decreasing with center of mass above `k/2`, shifting the second-moment center from `1/2` to `5/9` gives the exact sum-of-squares identity for all integers $m \ge 1, r \ge 1$ ($k = m + r$):
   $$108 \left(\frac{1}{108} k^3 + \frac{25}{324} k^2 r - \sum_{j=m}^{k-1} \left(j - \frac{5}{9} k\right)^2\right) = (m - 1)(m - 5r)^2 + m^2 + 38mr + 19r(r - 1) + r > 0.$$
   By Abel summation over non-decreasing $0 \le X_0 \le \dots \le X_{k-2} \le sA$ with $\sum X_{j-1} = k A v_M$,
   $$\sum_{j=1}^{k-1} X_{j-1} \left(j - \frac{5}{9} k\right)^2 \le \left(\frac{s}{108} + \frac{25 v_M}{324}\right) k^3 A,$$
   reducing the `m2b` variance factor by ~4.3% at the bottleneck.

4. **Tighter induction constant `c = 9653/10000` and wrapping-free exact interval identities**:
   - Exact check $q^2 < 4 c^2 (1 - c^2)$ holds for $q = 5039/10000$ and $c = 9653/10000$.
   - Exact algebraic rewrites (`gam * v = mNorm`, `scaleV / gam = vM / mNorm`, `v^2 |R - h y|^2 = (s - v h Re(y))^2 + (v h Im(y))^2`, `mNorm - r vM = 1 - (r + 1/r)v + th t/r + r s/k`) eliminate interval dependency bloat in `v`.

## Files

- `verify_c42a_v2.py`: Standalone pure-Python 3 stdlib zero-float verifier (exact `int` directed interval arithmetic at scale $2^{40}$, AST zero-float/zero-math/zero-`/` self-audit, 7/7 planted-error negative controls).
- `cert_5039_10000.txt.gz`: Compressed 18-slab adaptive-8D preorder binary split tree certificate (1,946,042 leaves covering $t \in [0, 5516/10^6]$).
  - Gzipped SHA-256: `ed29875bf2a2ce4f42c4e2def09c6ca75f0c47b53d56c321c1a39a0d814de70e`
  - Raw SHA-256: `d7492d978ea07f4095cae97029e2a5ecfc40805d1786457a8000e2a693d5ff09`

## Verification

```bash
python3 -W error verify_c42a_v2.py
```

Verified output:
- Exit code: `0` (0 warnings under `-W error`, 0 floats)
- Bound certified: `R_n >= 5039/10000 = 0.5039` for all `n >= 1`
- Leaves: `1,946,042` (`R0=3200, R1=105, R2=18913, R3=1923824`) across `18` slabs
- Negative controls: `7/7` rejected
- Total runtime: `22.5 s` (`20.5 s` verification + `2.0 s` negative controls)
