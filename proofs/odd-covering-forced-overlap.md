# Odd covering systems: coprime moduli must pay for their overlap

## Statement

Let a covering system of `ℤ` have moduli all dividing `L`, and suppose two of
its moduli `m₁, m₂` are coprime. Then

    L + L/(m₁ m₂)  ≤  Σ_i L/m_i.

In words: the density budget `Σ 1/m_i` has to cover `1`, plus the forced
overlap `1/(m₁ m₂)` on top. The overlap is the same whatever residues the
system picks, so it cannot be arranged away.

Iterating this over a set `T` of **pairwise** coprime moduli gives the screen
used computationally:

    Σ_{m | L, m > 1} 1/m  ≥  Σ_{m ∈ T} 1/m + Π_{m ∈ T} (1 - 1/m),

and with `T` the set of primes dividing `L` that reduces to the compact form

    Σ 1/φ(m) ≥ 1,  summed over the divisors m > 1 of L that are not prime.

## Why it matters

Erdős problem [#7](https://www.erdosproblems.com/7) asks whether a covering
system of `ℤ` exists with all moduli odd, distinct and greater than 1. Erdős
offered $25 for "no", Selfridge $2000 for an example. The question is open.

Any covering with lcm `L` uses only divisors of `L`, and using more
congruences never hurts, so the maximal system (one class per odd divisor
`m > 1`) is the best possible attempt at that lcm. Each `L` is therefore a
finite, decidable question, and the screen above decides it without any
search.

## The idea in a paragraph

Two congruence classes whose moduli are coprime always meet. By the Chinese
remainder theorem the pair of conditions `n ≡ a₁ (mod m₁)`, `n ≡ a₂ (mod m₂)`
is equivalent to a single condition `n ≡ c (mod m₁m₂)`, which is a full class
and so has density exactly `1/(m₁m₂)`, independent of `a₁` and `a₂`. The
adversary choosing residues has no say in it. A covering must therefore pay
for that intersection twice over, and in a system of odd moduli the density
budget is too thin to afford it: odd divisors clear density `1` by so little
that a single forced overlap is fatal. Extending the argument to a pairwise
coprime family replaces the one overlap by an exact product (CRT makes the
whole family independent), which is what turns a near miss into a decision.

## Proof

Work inside one period `P = {0, 1, ..., L-1}`.

**Exact class count.** For `m | L` and any `a`, the class
`C = {n ∈ P : n ≡ a (mod m)}` has exactly `L/m` elements. The map `n ↦ n/m`
sends `C` into `{0, ..., L/m - 1}`, with inverse `t ↦ (a mod m) + mt`; both
directions land where claimed because `m | L`, and they invert each other by
`n = m(n/m) + (n mod m)` together with `n mod m = a mod m`.

**Exact overlap.** Suppose `gcd(m₁, m₂) = 1` with `m₁ | L` and `m₂ | L`. Then
`m₁m₂ | L`. By CRT there is `c` with `c ≡ a₁ (mod m₁)` and `c ≡ a₂ (mod m₂)`,
and for any `n`,

    n ≡ a₁ (mod m₁) and n ≡ a₂ (mod m₂)   ⟺   n ≡ c (mod m₁m₂).

So `C₁ ∩ C₂` is itself a class modulo `m₁m₂` intersected with `P`, and the
count above gives `|C₁ ∩ C₂| = L/(m₁m₂)`. The value does not depend on `a₁` or
`a₂`.

**Counting.** The system covers `ℤ`, so in particular it covers `P`, that is
`P = ⋃_i C_i`. Split off the coprime pair:

    L = |P| ≤ |C₁ ∪ C₂| + Σ_{i ≠ 1,2} |C_i|
            = |C₁| + |C₂| - |C₁ ∩ C₂| + Σ_{i ≠ 1,2} |C_i|
            = Σ_i L/m_i - L/(m₁ m₂).

Rearranging gives the statement. ∎

**The pairwise coprime version.** If `T` is pairwise coprime, CRT makes the
classes of `T` independent, so the set they cover has density exactly
`1 - Π_{m ∈ T}(1 - 1/m)`, again for any choice of residues. Every other
modulus adds at most `1/m`. Requiring the total to reach `1` and rearranging
gives the displayed inequality. Taking `T` to be the primes dividing `L`, the
share of the `T`-uncovered region that a modulus `m` can reach works out to

    (1/m) · Π_{p | m} p/(p-1) = 1/φ(m),

which is where the `Σ 1/φ(m) ≥ 1` form comes from.

## The computational consequence

A covering with lcm `L` needs density at least 1, and the maximal system has
density `σ(L)/L - 1`, so `σ(L) ≥ 2L`: **the lcm must be an abundant number**.
For odd `L` that is an odd abundant number, and those are sparse: 43 below
20,000 and 1,996 below 10^6. (This direction is standard; "covering number" is
established terminology, and [arXiv:2507.23041](https://arxiv.org/abs/2507.23041)
studies exactly the relation `c(n) ≤ σ(n)/n`. It is recorded because it makes
the computation self-contained, with no appeal to the Balister–Bollobás–Morris–
Sahasrabudhe–Tiba 9-or-15 theorem.)

Every one of those 1,996 candidates fails the screen, in 49 seconds with no
search:

> **No odd covering system has lcm at most 10^6.**

Pushed to 10^7 the screen kills 20,649 of 20,661 candidates, leaving twelve
explicit values, all divisible by 11.

The screen also has a ceiling that can be computed rather than guessed.
`Σ 1/φ(m)` over divisors is multiplicative, so

    g(L) = Π_{p^e || L} (1 + S(p,e)) - 1 - Σ_{p | L} 1/(p-1),
    S(p,e) = p/(p-1)^2 · (1 - p^(-e)),

and `S(p,e) < p/(p-1)^2` for every `e`. So `g` is bounded by a quantity
depending only on the **set** of primes dividing `L`. Where that supremum is
below 1, every `L` with that prime set is killed whatever the exponents:

| prime set | supremum | consequence |
|---|---|---|
| {3,5,7} | 0.8268 | no odd covering with lcm `3^a 5^b 7^c` |
| {3,5,7,13} | 0.9912 | no odd covering with lcm `3^a 5^b 7^c 13^d` |
| {3,5,7,11} | 1.0286 | beyond reach, for every exponent choice |

Those are infinite families, not bounded searches. The last row explains the
twelve survivors exactly: each has prime support containing `{3,5,7,11}`, so
they sit above the criterion's ceiling and no amount of computation moves
them.

## What Lean checked

File `OpenProblemsLab/OddCovering.lean`.

| theorem | statement |
|---|---|
| `isCovering_of_covers_period` | moduli dividing `L` cover `ℤ` iff they cover one period |
| `card_le_sum_of_covers_period` | `L ≤ Σ L/m_i` (the density bound) |
| `card_class_eq` | the exact class count `L/m` |
| `card_inter_coprime` | the exact forced overlap `L/(m₁m₂)` |
| `card_le_sum_sub_overlap` | the theorem above |
| `not_covers_of_budget_lt` | its contrapositive, the form the computation applies |

All report axioms `[propext, Classical.choice, Quot.sound]`. No `sorry`.

At `L = 945`, the smallest odd abundant number, the budget is
`Σ 945/m = 975` over the fifteen odd divisors while the pair `(3,5)` forces an
overlap of `945/15 = 63`. Since `945 + 63 = 1008 > 975`, no covering exists:
one line of arithmetic, where a SAT solver needed 47 seconds.

## What Lean did not check

* **The sweep.** "No odd covering system has lcm at most 10^6" is a Python
  computation (`computations/odd_covering/dfs_cover.py`), gated but not
  formal. Lean has the two-modulus inequality only.
* **The pairwise coprime family and the coprime-group partition.** Both are
  argued on paper and implemented in Python. Only the single-pair case is
  formal.
* **The closed form and the ceiling.** `reach.py` computes them in exact
  rationals and checks the closed form against the direct sum on all 391 odd
  abundant `L ≤ 200,000`, but none of it is in Lean.
* **That the maximal system is WLOG optimal.** Used throughout, proved
  nowhere formally; it is the one-line observation that adding congruences
  only enlarges the covered set.
