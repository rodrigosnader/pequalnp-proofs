import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_25653 : (∃ (n m : ℕ) (G : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  let nbrR := fun (sourceRow : Fin n) => Finset.univ.filter (fun destCol : Fin m => G sourceRow destCol = false)
  let nbrC := fun (sourceCol : Fin m) => Finset.univ.filter (fun destRow : Fin n => G destRow sourceCol = false)
  (∀ a, 2 ≤ (nbrR a).card) ∧ (∀ c, 2 ≤ (nbrC c).card) ∧
  (∀ a b, a ≠ b → ((nbrR a) ∩ (nbrR b)).card ≤ 1) ∧
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.Represents.Represents G C ∧
  (10 * C.size + 16 < 11 * (n + m) ∨
    (17 ≤ n + m ∧ 10 * C.size + 12 < 11 * (n + m)) ∨
    ((∀ a, 3 ≤ (nbrR a).card) ∧ (∀ c, 3 ≤ (nbrC c).card) ∧
      10 * C.size + 8 < 11 * (n + m)))) := by
  sorry
