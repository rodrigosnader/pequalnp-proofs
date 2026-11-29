import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_18415 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.size ≤ (29 : ℕ) ∧       x1.output < (17 : ℕ) + x1.size ∧         x2 < (17 : ℕ) + x1.size ∧           ∀ (x3 : Fin (17 : ℕ) → Bool),             have x4 : Fin (17 : ℕ) → Fin (17 : ℕ) → Prop := fun (x4 x5 : Fin (17 : ℕ)) => ↑x4 < (6 : ℕ) ∧ (↑x5 = (15 : ℕ) + ↑x4 / (3 : ℕ) ∨ (6 : ℕ) ≤ ↑x5 ∧ ↑x5 < (15 : ℕ) ∧ (if ↑x4 < (3 : ℕ) then (↑x5 - (6 : ℕ)) / (3 : ℕ) else (↑x5 - (6 : ℕ)) % (3 : ℕ)) = ↑x4 % (3 : ℕ));             (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x5 : Fin (17 : ℕ)) (x6 : Fin (17 : ℕ)), x4 x5 x6 ∧ x3 x5 = Bool.true ∧ x3 x6 = Bool.true) ∧ (x1.eval (List.ofFn x3) = Bool.false → (x1.wires (List.ofFn x3)).getD x2 Bool.false = (x3 (15 : Fin (17 : ℕ)) || x3 (16 : Fin (17 : ℕ))))) := by
  sorry
