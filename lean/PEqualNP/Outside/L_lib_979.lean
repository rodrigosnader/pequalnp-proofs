import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_979 : (∀ (n e : Nat), 0 < e →
  let m := 4*e-1
  let F := ZMod 2
  let W := Fin n → F
  let I := Fin m
  ∀ a b : I → W, (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i) →
    let freq := fun i : I => ({a i, b i, a i+b i} : Finset W)
    let fs := (Finset.univ : Finset I).biUnion freq
    let odd := fs.filter (fun v => ((Finset.univ : Finset I).filter (fun i => v ∈ freq i)).card % 2 = 1)
    let S := insert (0 : W) odd
    let outside := fun (i : I) => if h : ∃ v ∈ odd, v ∉ freq i then Classical.choose h else (0 : W)
    let good := (Finset.univ : Finset ((I → W) × (I → F))).filter (fun p =>
      ∀ x : W, ((Finset.univ : Finset I).filter (fun i =>
        dotProduct (a i) x * dotProduct (b i) x ≠ dotProduct (p.1 i) x+p.2 i)).card ≤ e)
    let tally := fun (pivot : Option I) =>
      let nports := fun i : I => if pivot = some i then 4 else 3
      let label := fun (i : I) (j : Nat) =>
        if pivot = some i then outside i + (if j = 0 then 0 else if j = 1 then a i else if j = 2 then b i else a i+b i)
        else if j = 0 then a i else if j = 1 then b i else a i+b i
      let ports := (Finset.univ : Finset I).biUnion (fun i => (Finset.range (nports i)).image (fun j => (i,j)))
      let labels := ports.image (fun p => label p.1 p.2)
      let quota := fun v : W => (((ports.filter (fun p => label p.1 p.2 = v)).card) + (if pivot = none then 1 else 0)) / 2
      let V := (I × Nat) ⊕ (W × Nat)
      let localNodes := ports ∪ (Finset.univ : Finset I).image (fun i => (i,4))
      let slots := labels.biUnion (fun v => (Finset.range (quota v)).image (fun j => (v,j)))
      let verts : Finset V := localNodes.image Sum.inl ∪ slots.image Sum.inr
      let sameRow := fun (p q : I × Nat) => p.1 = q.1 ∧ p.2 ≠ q.2 ∧
        (p.2 = 4 ∨ q.2 = 4 ∨ p.2 / 2 = q.2 / 2)
      let attach := fun (p : I × Nat) (q : W × Nat) => p.2 < nports p.1 ∧ label p.1 p.2 = q.1
      let edge := fun (p q : V) => Sum.elim (fun x => Sum.elim (sameRow x) (attach x) q)
        (fun y => Sum.elim (fun x => attach x y) (fun _ => False) q) p
      let matchings := (Finset.univ : Finset (↥verts → ↥verts)).filter (fun f =>
        @decide (∀ x, f (f x) = x ∧ edge x.val (f x).val) (Classical.propDecidable _) = true)
      matchings.card / (∏ v ∈ labels, Nat.factorial (quota v))
    good.card = if 4 ≤ S.card ∧ (∀ v ∈ S, ∀ w ∈ S, v+w ∈ S) then
      S.card * tally none + (if S.card = 8 then ∑ i : I, if freq i ⊆ odd then tally (some i) else 0 else 0)
      else 0) := by
  sorry
