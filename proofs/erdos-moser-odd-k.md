# Erdős–Moser: no solution for odd exponents

## Statement

For every odd `k ≥ 2`, the equation

    1^k + 2^k + ... + (m-1)^k = m^k

has no solution with `m ≥ 2`.

Together with the `k = 1` case (where `1 + 2 = 3` is the only solution), every
odd exponent is settled.

## Attribution

This is not a new theorem. Moser proved in 1953 that any nontrivial solution
must have even `k`, and the result is quoted in that form throughout the
literature (for example in the introduction of Gallot, Moree and Zudilin,
[arXiv:0907.1356](https://arxiv.org/abs/0907.1356)). What is new here, as far
as could be determined, is the machine-checked proof: the statement is absent
from mathlib and from DeepMind's formal-conjectures.

## Why it matters

The Erdős–Moser conjecture says the equation has no solution with `k ≥ 2` at
all. Settling odd `k` means the entire open content sits in the even case, and
it is the even case that the heavy machinery addresses: the current record
bound `m > 2.7139·10^1667658416` assumes nothing about parity but is proved by
continued fractions, not by the elementary argument below.

## The idea in a paragraph

The interval `{0, 1, ..., m-1}` is symmetric in two different ways at once. It
is symmetric under `i ↦ m-1-i`, and after the zero term is dropped it is also
symmetric under `i ↦ m-i`. For odd `k` the identity `(x+y) | (x^k + y^k)` turns
each symmetry into a divisibility: pairing `i` with `m-i` shows `m` divides
twice the power sum, and pairing `i` with `m-1-i` shows `m-1` does too.
Consecutive integers are coprime, so the product `m(m-1)` divides twice the
power sum. On a solution the power sum is `m^k`, which is almost coprime to
`m-1`, and the divisibility collapses to `m-1 | 2`. That leaves `m ≤ 3`, and
both survivors fail by inspection.

Steps 1 to 3 below are the classical fact that for odd `k` the triangular
number `n(n+1)/2` divides `1^k + ... + n^k`, specialised to `n = m-1`.

## Proof

Write `S = Σ_{i=0}^{m-1} i^k`. Since `k ≥ 1` the `i = 0` term vanishes, so
`S` is the left side of the equation.

**Step 1: `m | 2S`.**
For odd `k` and any `x, y ≥ 0` we have `(x+y) | (x^k + y^k)`. Apply this with
`x = i` and `y = m-i`, whose sum is `m`, to get `m | i^k + (m-i)^k` for every
`1 ≤ i ≤ m-1`. The map `i ↦ m-i` permutes `{1, ..., m-1}`, so

    2S = Σ_{i=1}^{m-1} ( i^k + (m-i)^k ),

a sum of multiples of `m`.

**Step 2: `(m-1) | 2S`.**
The map `i ↦ (m-1)-i` permutes `{0, 1, ..., m-1}`, and each pair sums to
`m-1`, so the same identity gives `(m-1) | i^k + ((m-1)-i)^k` and

    2S = Σ_{i=0}^{m-1} ( i^k + ((m-1)-i)^k ),

a sum of multiples of `m-1`.

**Step 3: `m(m-1) | 2S`.**
Consecutive integers are coprime, so Steps 1 and 2 combine.

**Step 4: the equation forces `m-1 | 2`.**
Assume `S = m^k`. Write `m = t+1` with `t = m-1 ≥ 1`, and `k = j+1` with
`j ≥ 1` (possible since `k ≥ 2`). Step 3 reads

    t(t+1) | 2(t+1)^(j+1).

Both sides carry a factor `t+1 > 0`; cancelling it leaves `t | 2(t+1)^j`. Now
`gcd(t, t+1) = 1`, hence `gcd(t, (t+1)^j) = 1`, and therefore `t | 2`.

**Step 5: check `m = 2` and `m = 3`.**
Step 4 gives `t ≤ 2`, so `m ∈ {2, 3}`.

* `m = 2`: the left side is `1^k = 1`, the right side is `2^k ≥ 4` for
  `k ≥ 2`. No.
* `m = 3`: the left side is `1 + 2^k`, the right side is `3^k`. For `k ≥ 2`,
  `1 + 2^k < 3^k`. Induction: at `k = 2` this is `5 < 9`; and if
  `1 + 2^k < 3^k` then
  `1 + 2^(k+1) = 2(1 + 2^k) - 1 < 2·3^k < 3^(k+1)`. No.

Both fail, so no solution with `m ≥ 2` exists. ∎

## What Lean checked

File `OpenProblemsLab/ErdosMoser.lean`.

| theorem | statement |
|---|---|
| `pair_dvd` | `m ∣ i^k + (m-i)^k` for odd `k`, `i ≤ m` |
| `two_mul_sum_dvd` | Step 1 |
| `two_mul_sum_dvd_pred` | Step 2 |
| `no_solution_odd` | the theorem above |

`#print axioms no_solution_odd` reports `[propext, Classical.choice,
Quot.sound]`, the standard three. No `sorry` anywhere in the file, and the
project builds with no warnings.

## What Lean did not check

* Nothing about **even** `k`, which is the whole open problem. The
  mod-`m²` machinery in the same file (`pair_congr_sq`, `dvd_of_solution`,
  `sum_pow_range_mod`) targets that case and proves no part of it.
* The statement is about `∑ i ∈ Finset.range m, i^k = m^k` over `ℕ`. Reading
  that as the Erdős–Moser equation uses `0^k = 0`, which holds because
  `k ≥ 2`, but the identification itself is a human reading of the formal
  statement.
* The claim that this result is Moser's and not new. That rests on the
  literature check described above, not on Lean.
