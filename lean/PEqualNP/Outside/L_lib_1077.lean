import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1077 : (∀ (p m k : ℕ) (a : Fin m → Fin p → ℕ) (code : Fin m → ℕ) (c : Fin m → ℂ),
  0 < k → (∀ j, (∑ i : Fin p, a j i) = k) → Function.Injective code → (∀ j, c j ≠ 0) →
  let V := Submodule.span ℚ (Set.range (fun j : Fin m => fun i : Fin p => (a j i : ℚ)))
  let d := Module.finrank ℚ V
  let w := fun (x : Fin p → ℂ) (j : Fin m) => ∏ i : Fin p, (x i)^(a j i)
  let evalAt := fun (x : Fin p → ℂ) (z : ℂ) => ∑ j : Fin m, c j * w x j * z^(code j)
  ∃ cert : MvPolynomial (Fin (2*d)) ℂ, cert ≠ 0 ∧
    ∀ t : Fin (2*d) → ℂ, MvPolynomial.eval t cert ≠ 0 →
      ∀ x y : Fin p → ℂ,
        (∀ h : Fin (2*d), evalAt x (t h) = evalAt y (t h)) → ∀ j : Fin m, w x j = w y j) := by
  sorry
