import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_065 : (let addr := fun (r a b : ℕ) => (Fin.ofNat 12 (4 * r + a + 2 * b))
let accepts := fun (x : Fin 12 → Bool) =>
    ∃ s t u : Fin 2, x (addr 0 s.val t.val) = true ∧
      x (addr 1 t.val u.val) = true ∧ x (addr 2 u.val s.val) = true
∃ F : PEqualNP.MetaComplexity.DMFormula 12, F.leaves ≤ 19 ∧
    ∀ x, F.eval x = true ↔ accepts x) := by
  sorry
