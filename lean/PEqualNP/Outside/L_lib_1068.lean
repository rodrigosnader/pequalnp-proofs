import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1068 : (∀ N t : ℕ, 0 < t → t < N →
  let X := Fin N
  let L := 2*N*(N-1)
  let reg := fun (T : X → X → Bool) =>
    (∀ x, (Finset.univ.filter (fun y => T x y)).card = t) ∧
    (∀ y, (Finset.univ.filter (fun x => T x y)).card = t)
  let score := fun (B : X → X → ℝ) (T : X → X → Bool) => ∑ x, ∑ y, if T x y then B x y else 0
  let mean := fun (B : X → X → ℝ) => (t : ℝ)/(N : ℝ)*(∑ x, ∑ y, B x y)
  ∃ test : Fin L → X → X → Bool, (∀ i, reg (test i)) ∧
    (∀ x y, (Finset.univ.filter (fun i => test i x y)).card = 2*t*(N-1)) ∧
    ∀ (B : X → X → ℝ) (h : ℝ), 0 ≤ h → (∀ i, score B (test i) ≤ mean B + h) →
      (∃ a b : X → ℝ, ∀ x y, |B x y - a x - b y| ≤ (N : ℝ)*h/2) ∧
      ∀ T, reg T → |score B T - mean B| ≤ (((N-1)*t*(N-t) : ℕ) : ℝ)*h) := by
  sorry
