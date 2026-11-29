import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1067 : (∀ (n : Nat) (D : Fin n → Finset (Fin n)),
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let W := Fin n → ZMod 2
  let edge := fun i j : Fin n => j ∈ D i
  let reach := Relation.ReflTransGen edge
  let src := fun i : Fin n => ∀ j, reach j i → reach i j
  let cls := fun i : Fin n => Finset.univ.filter (fun j => reach i j ∧ reach j i)
  let s := ((Finset.univ.filter src).image cls).card
  let localT := fun (T : Fin n → W → ZMod 2) =>
    ∀ i x y, (∀ j ∈ D i, x j = y j) → T i x = T i y
  let out := fun (T : Fin n → W → ZMod 2) (x : W) (i : Fin n) => x i + T i x
  let lock := fun T => ∀ x, (∑ i : Fin n, out T x i) = 0
  let size := fun T => (Finset.univ.image (out T)).card
  (∀ j, ∃ i, edge i j) →
  (∀ T, localT T → lock T → size T ≤ 2^(n-s)) ∧
    ∃ owner : Fin n → Fin n, (∀ j, edge (owner j) j) ∧
      let T := fun (i : Fin n) (x : W) => ∑ j, if owner j = i then x j else 0
      localT T ∧ lock T ∧ size T = 2^(n-s) ∧
        ∀ v : W, let count := Nat.card {x : W // out T x = v}
                 count = 0 ∨ count = 2^s) := by
  sorry
