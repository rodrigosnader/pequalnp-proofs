import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_29723 : (∀ (k m b h : Nat) (hk : 0 < k),
  let F := ZMod 2
  let W := Fin k → F
  let ix := fun s : Nat => (⟨s % k, Nat.mod_lt _ hk⟩ : Fin k)
  let rot := fun (s : Nat) (w : W) (j : Fin k) => w (ix (j.val+k-s % k))
  let run := fun (col : Bool) (name c key : W) (j : Fin k) =>
    let d := if col then 2 else 1
    let z := rot (if col then 3 else 1) key + name
    let y := fun i : Fin k => z i + z (ix (i.val+d)) + z (ix (i.val+k-d % k))
    y j + (1+y (ix (j.val+1)))*y (ix (j.val+2)) +
      rot (if col then 4 else 0) key j + c j
  let inputs := (m+2)*k
  let bitsN := Nat.log2 k + 1
  let H := min h (2*k)
  let B := min b k
  ∃ (A : PEqualNP.CircuitLowerBounds.Circuit) (ok : Fin (inputs+A.size))
    (rowWire : Fin k → Fin k → Fin (inputs+A.size))
    (dimWire : Fin bitsN → Fin (inputs+A.size)),
    PEqualNP.MetaComplexity.FanInTwo A ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs A ∧
    A.output = ok.val ∧
    A.size ≤ 2^(128*(B+H+20)^3)*(k+m+5)^16 ∧
    ∀ (Q : Fin m → W) (marked : Bool → Fin k → Bool),
      let pack := fun w : W => List.ofFn (fun j : Fin k => decide (w j ≠ 0))
      let bits := (List.ofFn (fun i => pack (Q i))).flatten ++
        List.ofFn (marked false) ++ List.ofFn (marked true)
      let wire := fun i : Fin (inputs+A.size) => (A.wires bits).getD i.val false
      let out := fun i j => (if wire (rowWire i j) then 1 else 0 : F)
      let K := Submodule.span F (Set.range out)
      let nz := (Finset.univ : Finset (Fin k)).filter (fun i => out i ≠ 0)
      let dim := Module.finrank F K
      let obs := {u : Bool × Fin k // marked u.1 u.2 = true}
      let admissible := fun (U : Submodule F W) =>
        (∀ x ∈ U, ∀ i : Fin m, dotProduct (Q i) x = 0) ∧
        (∀ (name c : Bool → W) (a : W),
          let polar := fun (u : obs) (xy : U × U) =>
            let probe := run u.val.1 (name u.val.1) (c u.val.1)
            probe a u.val.2 + probe (a+xy.1.val) u.val.2 +
              probe (a+xy.2.val) u.val.2 + probe (a+xy.1.val+xy.2.val) u.val.2
          Module.finrank F (Submodule.span F (Set.range polar)) ≤ h)
      (wire ok = true ↔ Module.finrank F (Submodule.span F (Set.range Q)) ≤ b) ∧
      (wire ok = true →
        admissible K ∧ (∀ U : Submodule F W, admissible U → Module.finrank F U ≤ dim) ∧
        LinearIndependent F (fun i : ↥nz => out i.val)) ∧
      (wire ok = false → ∀ i, out i = 0) ∧
      (∀ j : Fin bitsN, wire (dimWire j) = dim.testBit j.val)) := by
  sorry
