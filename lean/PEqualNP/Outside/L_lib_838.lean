import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_838 : (∀ (a b c m t : Nat),
  let F := ZMod 2
  let X := Fin a → F
  let Y := Fin b → F
  let Z := Fin c → F
  let N := a+b+c
  let w := max a (max b c)
  let inputs := m*(N+1)+(2^a+2^b)*t
  let bitsOut := a+b+2*t+1
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit)
    (answer : Fin (2^c) → Fin bitsOut → Fin (inputs+C.size)),
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
    C.output = (answer 0 0).val ∧ C.size ≤ 2^60*(N+m+t+4)^30*2^(w % 2)*7^(w/2) ∧
    ∀ (H : Fin m → X × Y × Z) (rhs : Fin m → F)
      (f : Fin (2^a) → Fin (2^t)) (g : Fin (2^b) → Fin (2^t)),
      let pack := fun (s : Nat) (v : Fin s → F) => List.ofFn (fun j : Fin s => decide (v j ≠ 0))
      let bits := (List.finRange m).flatMap (fun i =>
        pack a (H i).1 ++ pack b (H i).2.1 ++ pack c (H i).2.2 ++ [decide (rhs i ≠ 0)]) ++
        (List.finRange (2^a)).flatMap (fun ix => List.ofFn (fun j : Fin t => (f ix).val.testBit j.val)) ++
        (List.finRange (2^b)).flatMap (fun iy => List.ofFn (fun j : Fin t => (g iy).val.testBit j.val))
      let decode := fun (s v : Nat) (j : Fin s) => (if v.testBit j.val then 1 else 0 : F)
      let readWire := fun n : Fin (inputs+C.size) => (C.wires bits).getD n.val false
      let total := fun iz : Fin (2^c) =>
        ∑ ix : Fin (2^a), ∑ iy : Fin (2^b),
          if ∀ i, dotProduct (H i).1 (decode a ix.val) + dotProduct (H i).2.1 (decode b iy.val) +
            dotProduct (H i).2.2 (decode c iz.val) = rhs i then (f ix).val*(g iy).val else 0
      ∀ iz j, readWire (answer iz j) = (total iz).testBit j.val) := by
  sorry
