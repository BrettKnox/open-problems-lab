import OpenProblemsLab.GracefulTrees
import Mathlib.Algebra.Order.Interval.Set.Monoid

/-!
# Shifting the high labels of a graph

Christian Barrientos describes the conversion of an α-labeling to a
`d`-graceful labeling on p. 302 of [*Alpha graphs with different pendent
paths*](https://www.ejgta.org/index.php/ejgta/article/download/1036/pdf_143).
The proof of Theorem 2.1 uses this operation on the old tree before attaching
a path. Here the amount added is `n = d - 1`.
-/

namespace OpenProblems.GracefulTrees

variable {V : Type}

/-- Increase exactly the vertex labels strictly above the boundary. -/
def shiftAbove (f : V → ℕ) (cut n : ℕ) (v : V) : ℕ :=
  if f v ≤ cut then f v else f v + n

variable {G : SimpleGraph V} {f : V → ℕ} {cut : ℕ}
    (crosses : ∀ u v, G.Adj u v →
      (f u ≤ cut ∧ cut < f v) ∨ (f v ≤ cut ∧ cut < f u))

include crosses

/-- If every edge crosses the boundary, every edge weight increases by `n`. -/
theorem edgeLabel_shiftAbove (n : ℕ) (e : Sym2 V) :
    e ∈ G.edgeSet → edgeLabel (shiftAbove f cut n) e = edgeLabel f e + n := by
  refine e.ind fun u v huv => ?_
  change Nat.dist (shiftAbove f cut n u) (shiftAbove f cut n v) = Nat.dist (f u) (f v) + n
  rcases crosses u v huv with ⟨hl, hh⟩ | ⟨hl, hh⟩ <;>
    simp [shiftAbove, hl, Nat.not_le.mpr hh, Nat.dist] <;> omega

/-- Shifting the high labels frees the first `n` weights: the edge weights
originally bijective onto `1,…,m` are now bijective onto `n+1,…,n+m`. -/
theorem bijOn_edgeLabel_shiftAbove {m : ℕ}
    (weights : Set.BijOn (edgeLabel f) G.edgeSet (Set.Icc 1 m)) (n : ℕ) :
    Set.BijOn (edgeLabel (shiftAbove f cut n)) G.edgeSet (Set.Icc (n + 1) (m + n)) := by
  rw [Nat.add_comm n 1]
  apply ((Set.Icc_add_bij 1 m n).comp weights).congr
  intro e he
  exact (edgeLabel_shiftAbove crosses n e he).symm

end OpenProblems.GracefulTrees
