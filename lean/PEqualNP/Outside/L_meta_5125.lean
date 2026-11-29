import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_5125 : (¬ (∃ (x1 : ℕ), ∀ (x2 : ℕ) (x3 : SimpleGraph (Fin x2)) [x4 : DecidableRel x3.Adj], (∀ (x5 : Fin x2) (x6 : x3.Walk x5 x5), x6.IsCycle → (5 : ℕ) ≤ x6.length) → x3.edgeFinset.Nonempty → ∀ (x7 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.TopForm.IsLeastAO x3 x7 → PEqualNP.TopForm.TopForm x3 x7 → ∀ x10 ⊆ PEqualNP.TopForm.Ustar x3 x7, (∀ (x12 x13 : Fin x2), s(x12, x13) ∈ x10 → ∀ x15 < x2 + x7.gates.length, x13 ∈ PEqualNP.TopForm.orIn x2 x7 x15 → ((2 : ℕ) ≤ (PEqualNP.TopForm.orIn x2 x7 x15).card → ∃ x19 ∈ PEqualNP.TopForm.orIn x2 x7 x15, ¬x3.Adj x12 x19) ∧ ((3 : ℕ) ≤ (PEqualNP.TopForm.orIn x2 x7 x15).card → (2 : ℕ) ≤ {x19 ∈ PEqualNP.TopForm.orIn x2 x7 x15 | ¬x3.Adj x12 x19}.card)) → x10.card ≤ x1 * (x7.size + (1 : ℕ)))) := by
  sorry
