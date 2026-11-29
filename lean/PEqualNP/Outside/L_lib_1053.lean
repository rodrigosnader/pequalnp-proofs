import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1053 : (∀ t : ℕ,
  let T := Fin t
  let E := {p : T × T // p.1 < p.2}
  let Mask := T → Fin 3
  let val := fun (p : Mask) (i : T) => if p i = 0 then (0 : ℤ) else if p i = 1 then 1 else -1
  ∀ a : E → ℤ, (∃ e, a e ≠ 0) →
    let form := fun (x : T → ℤ) => ∑ e : E, a e * x e.val.1 * x e.val.2
    let count := ((Finset.univ : Finset Mask).filter (fun p =>
      form (val p) ≠ 0 ∨ form (fun i => |val p i|) ≠ 0)).card
    let supp := fun (i : T) (j : Option T) => insert i (j.elim (∅ : Finset T) (fun v => ({v} : Finset T)))
    let factor := fun (x : T → ℤ) (i : T) (j : Option T) => x i - j.elim 0 x
    let simple := ∃ (c : ℤ) (i k : T) (j l : Option T),
      c ≠ 0 ∧ j ≠ some i ∧ l ≠ some k ∧ Disjoint (supp i j) (supp k l) ∧
      ∀ x : T → ℤ, form x = c * factor x i j * factor x k l
    4*3^t ≤ 9*count ∧
      (9*count = 4*3^t ↔ simple) ∧ (¬simple → 37*3^t ≤ 81*count)) := by
  sorry
