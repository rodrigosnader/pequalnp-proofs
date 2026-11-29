import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1075 : (∀ (n : ℕ) (H : Fin n → Fin n → Bool), 0 < n →
  let I := Fin n
  let E := I × I
  let live := fun π : Equiv.Perm I => ∀ j, H (π j) j = true
  let v := fun (π : Equiv.Perm I) (e : E) => if π e.2 = e.1 then (1 : ℤ) else 0
  let V := Submodule.span ℚ {w : E → ℚ | ∃ π : Equiv.Perm I, live π ∧ w = fun e => (v π e : ℚ)}
  let d := Module.finrank ℚ V
  let prod := fun (A : Matrix I I ℂ) (π : Equiv.Perm I) => ∏ j : I, A (π j) j
  ∃ basis : Fin d → Equiv.Perm I, (∀ h, live (basis h)) ∧
    (∀ z : E → ℤ, (fun e => (z e : ℚ)) ∈ V →
      ∃! a : Fin d → ℤ, ∀ e : E, z e = ∑ h : Fin d, a h * v (basis h) e) ∧
    ∀ π : Equiv.Perm I, live π → ∃ a : Fin d → ℤ,
      ∀ A : Matrix I I ℂ, (∀ i j, H i j = true → A i j ≠ 0) →
        prod A π = ∏ h : Fin d, (prod A (basis h))^(a h)) := by
  sorry
