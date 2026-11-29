import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_1066 : (∀ (n p r : Nat), 0 < n → 2 ≤ p → 4 ≤ r →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let k := p*n
  let W := Fin k
  let V := Fin n → ZMod 2
  let mcol := fun (p : W) (j : Fin n) =>
    if p.val % n = j.val then (1 : ZMod 2) else 0
  let span := fun (ps : List W) => Submodule.span (ZMod 2)
    (↑((ps.map mcol).toFinset) : Set V)
  let arc := fun (p : W) => (Finset.univ : Finset W).filter (fun z =>
    ∃ a : Fin (5*r-2), (p.val+a.val)%k = z.val)
  let pool := fun (ps : List W) => ps.toFinset.biUnion arc
  let charge := fun (o : W → W) (i : W) =>
    let L := (List.ofFn o).take i.val
    let R := (List.ofFn o).drop i.val
    Module.finrank (ZMod 2) (span L ⊓ span R : Submodule (ZMod 2) V)
  let peak := fun (o : W → W) => (Finset.univ : Finset W).sup (charge o)
  let width := fun (o : W → W) => (Finset.univ : Finset W).sup (fun i =>
    let L := (List.ofFn o).take i.val
    let R := (List.ofFn o).drop i.val
    ((pool L ∩ pool R) ∪ arc (o i)).card + charge o i)
  let allowed := fun (h : Nat) (o : W → W) => Function.Bijective o ∧ ∀ u : Fin (k+1),
    let S := ((List.ofFn o).take u.val).toFinset
    ((Finset.univ : Finset W).filter (fun j => j ∈ S ∧
      ∀ z ∈ S, (z.val+1)%k ≠ j.val)).card ≤ h
  (∀ o : W → W, Function.Bijective o → min p n ≤ width o ∧ 1 ≤ peak o) ∧
    (∀ o : W → W, allowed (p-1) o → peak o = n) ∧
    (∃ o : W → W, allowed p o ∧ peak o = 1 ∧ width o ≤ min k ((2*p+1)*(5*r-3)+1)+1) ∧
    Nat.card {o : W → W // allowed p o ∧ peak o = 1} =
      n*2^(n-2)*(Nat.factorial p)^n) := by
  sorry
