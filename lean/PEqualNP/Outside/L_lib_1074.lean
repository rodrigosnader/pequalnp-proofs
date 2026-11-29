import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1074 : (let F := ZMod 2
∀ (m n h k t d : ℕ) (R : Fin t → Matrix (Fin m) (Fin n) F)
  (A : Matrix (Fin h) (Fin m) F) (B : Matrix (Fin n) (Fin k) F)
  (on : Fin d → Finset (Fin t)),
  let X := fun z : Fin d => ∑ j ∈ on z, R j
  let freq := fun j : Fin t => (Finset.univ.filter (fun z => j ∈ on z)).card
  let cols := fun v : ℕ => Submodule.span F {w : Fin h → F |
    ∃ j : Fin t, v ≤ freq j ∧ ∃ y : Fin n, w = fun x => (A * R j) x y}
  let rows := fun v : ℕ => Submodule.span F {w : Fin k → F |
    ∃ j : Fin t, v ≤ freq j ∧ ∃ x : Fin m, w = fun y => (R j * B) x y}
  (∀ z, A * X z = 0 ∧ X z * B = 0) →
    (∑ v : Fin d, (Module.finrank F (cols (v.val+1)) +
      Module.finrank F (rows (v.val+1)))) ≤
      ∑ z : Fin d, ((∑ j ∈ on z, (R j).rank) - (X z).rank)) := by
  sorry
