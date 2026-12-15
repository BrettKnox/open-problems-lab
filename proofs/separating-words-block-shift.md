# Separating words: a k-state DFA cannot see a block shifted by lcm(1..k)

## Statement

Let `L` be a common multiple of `1, 2, ..., k` (so `L = lcm(1, ..., k)`
qualifies). If `a ≥ k-1` and `b ≥ k-1`, then no DFA with at most `k` states
separates the two words

    1^a 0^(b+L)      and      1^(a+L) 0^b,

both of length `a + b + L`. Taking `a = b = k-1` gives

    N(k)  ≤  2k - 3 + lcm(1, ..., k),

where `N(k)` is the largest `n` such that some `k`-state DFA separates every
pair of distinct binary words of length `n`.

## Attribution

This is **Theorem 1 of Demaine, Eisenstat, Shallit and Wilson**,
[arXiv:1103.4513](https://arxiv.org/abs/1103.4513) (DCFS 2011), stated there
as: no DFA of at most `n` states separates `0^(n-1) 1^(n-1+lcm(1..n))` from
`0^(n-1+lcm(1..n)) 1^(n-1)`. Same construction, letters swapped. The
asymptotic content, the classical `Ω(log n)` lower bound on the separating
words function, is theirs as well.

It was re-derived here by searching two-block words before the source was
found. Recording that plainly: the theorem is not new, and the Lean proof is
the only part of this page that appears to be.

## Why it matters

The separating words problem asks for the least number of DFA states that
always suffices to distinguish two distinct binary words of length `n`, written
`sep(n)` or `D∃(n)`. The gap is wide: `Ω(log n)` below, `O(n^(1/3) log^7 n)`
above (Chase). This theorem is the lower side, and because `lcm(1..k)` grows
like `e^k`, it gives exactly the `Ω(log n)` shape.

The second reason is sharper. Exhaustive search gives

    N(1) = 0,  N(2) = 3,  N(3) = 9,  N(4) = 17,

and the bound above gives `0, 3, 9, 17` for `k = 1, 2, 3, 4`. Four for four,
witnesses included: the construction's pair at `k = 3` is exactly
`1^2 0^8 / 1^8 0^2`, and at `k = 4` exactly `1^3 0^15 / 1^15 0^3`, the same
pairs exhaustive search finds. That the bound is tight wherever anything is
known does not appear in the literature, and it suggests

> **Conjecture.** `N(k) = 2k - 3 + lcm(1, ..., k)`.

For `k = 5` that predicts `N(5) = 67`, so `sep(n) = 5` for exactly
`18 ≤ n ≤ 67` and `sep(68) = 6`. Published tables stop at `n = 18`.

## The idea in a paragraph

A DFA reading a run of identical letters is just iterating one function on its
state set. Iterating any map of a `k`-element set is eventually periodic, and
cheaply so: the first `k+1` iterates of a point cannot be distinct, which
forces a repeat at index at most `k`, hence a preperiod of at most `k-1` and a
cycle of length at most `k`. Once a run is `k-1` letters long the automaton is
already inside the cycle, and from there the run's length matters only modulo
the cycle length. Make the shift a multiple of every possible cycle length,
that is of `lcm(1, ..., k)`, and the automaton cannot tell the two runs apart.
Lengthening the first block by `L` and shortening the second by `L` keeps the
total length fixed, so the two words are distinct, equal in length, and
indistinguishable.

## Proof

Fix a transition function `δ` on a state set `Q` with `|Q| ≤ k`, and a start
state `s`. For a letter `c` write `f_c(q) = δ(q, c)`. Reading `1^a 0^b` from
`s` ends in state `f_0^b( f_1^a(s) )`.

**Lemma.** Let `f : Q → Q` with `|Q| ≤ k`, let `x ∈ Q`, let `a ≥ k-1`, and let
`L` be divisible by every `c` with `1 ≤ c ≤ k`. Then `f^a(x) = f^(a+L)(x)`.

*Proof.* The `k+1` elements `x, f(x), ..., f^k(x)` lie in a set of size at most
`k`, so two coincide: `f^i(x) = f^j(x)` for some `0 ≤ i < j ≤ k`. Put
`c = j - i`, so `1 ≤ c ≤ k` and `i ≤ k-1`. For any `m ≥ i`,

    f^m(x) = f^(m-i)( f^i(x) ) = f^(m-i)( f^j(x) ) = f^(m+c)(x),

using `(m-i) + j = m + c`. Iterating this `t` times gives
`f^m(x) = f^(m + ct)(x)` for every `m ≥ i` and every `t ≥ 0`. Since `c | L`,
write `L = ct`; with `m = a ≥ k-1 ≥ i` the claim follows. ∎

Now apply the lemma twice. First to `f_1` at `x = s`, legitimate since
`a ≥ k-1`:

    f_1^(a+L)(s) = f_1^a(s) =: y.

Then to `f_0` at `x = y`, legitimate since `b ≥ k-1`:

    f_0^(b+L)(y) = f_0^b(y).

Therefore

    1^a 0^(b+L)  ends at  f_0^(b+L)(y) = f_0^b(y),
    1^(a+L) 0^b  ends at  f_0^b( f_1^(a+L)(s) ) = f_0^b(y),

the same state. This holds for every transition function, every start state and
every state set of size at most `k`, so no such DFA separates the two words.
They are distinct whenever `L > 0`, and both have length `a + b + L`. ∎

Setting `a = b = k-1` gives a non-separable pair at length `2(k-1) + L`, so
`k` states fail at that length and `N(k) ≤ 2(k-1) + L - 1 = 2k - 3 + L`.

## Evidence for N(5) = 67

Exhaustive verification stalls at `N(5) ≥ 30`: deciding `n = 31` needs a
collision check over all `2^n` signatures, about 17 GiB. Witnessing is much
cheaper than verifying, so the two-block family was searched instead.

* `N(5) ≤ 67` is proved. The pair at `n = 68` is `1^4 0^64 / 1^64 0^4`, and an
  independent `min_states` path confirms it needs 6 states.
* The two-block family's first collision is at **exactly** `n = 68`, scanned
  from `n = 20`.
* The three-block family `1^a 0^b 1^c`, over every `(a,b,c)` up to `n = 71`,
  also first collides at **exactly** `n = 68`, at `1^3 0^1 1^64` against
  `1^63 0^1 1^4`: again two indices differing by `L = 60`.
* Exhaustive search over all words confirms `sep(n) = 5` for the 13 lengths
  `18 ≤ n ≤ 30`, beyond the `n ≤ 18` the formula was fitted on.

Closing `31 ≤ n ≤ 67` would need an argument that extremal pairs are always of
this periodic type. That is the open content of the conjecture, not a
computation.

## What Lean checked

File `OpenProblemsLab/SeparatingWords.lean`.

| theorem | statement |
|---|---|
| `iterate_eq_add_of_card_le` | the Lemma above |
| `not_separates_block_shift` | the theorem above, as a statement about `δ` and `s` |
| `not_suffStates_block_shift` | the bound `N(k) ≤ 2k-3+L` in the form `¬ SuffStates k ((k-1)+(k-1)+L)` |
| `not_suffStates_five_68` | the instance: 5 states do not suffice at length 68 |

The reduction from "DFA separates" to "transition function and start state
give different end states" is `exists_separates_iff_exists_eval_ne` together
with `exists_eval_ne_iff_exists_step`, proved earlier in the same file: the
accept set plays no part, so it can be dropped.

All report axioms `[propext, Classical.choice, Quot.sound]`. No `sorry`, and
the project builds with no warnings.

## What Lean did not check

* **The conjecture.** `N(k) = 2k-3+lcm(1..k)` is not proved for any `k ≥ 5`.
  Lean has the upper bound on `N(k)` only, which is the easy direction.
* **The exhaustive values** `N(1..4) = 0, 3, 9, 17` and `N(5) ≥ 30` come from
  `computations/separating_words/separate.py`, a gated computation, not from
  Lean. The tightness claim rests on them.
* **The block searches** (two-block and three-block first collisions at
  `n = 68`) are Python, cross-checked against an independent evaluator but not
  formal.
* **`sep(68) ≥ 6`.** Lean proves 5 states fail at length 68. Concluding
  `sep(68) ≥ 6` also needs monotonicity of `SuffStates` in `k`, which is true
  and standard but is not proved in the file.
