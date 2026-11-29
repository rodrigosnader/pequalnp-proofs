import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_33647 : (let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let F := ZMod 2
∀ (q l : ℕ) (s : Fin l → ℕ),
  let V := Fin q → F
  let I := Σ i : Fin l, Fin (s i)
  let T := Matrix I I F
  let dot := fun (a z : V) => ∑ j, a j * z j
  ∀ (a b : Fin l → V), (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i) →
    ∀ (U W : (i : Fin l) → Matrix (Fin (s i)) (Fin (s i)) F),
      (∀ i, (U i).rank = s i ∧ (W i).rank = s i ∧ (U i + W i).rank = s i) →
      ∀ S : Submodule F T, S = Submodule.span F {A : T | A ∈ S ∧ A.rank ≤ 2} →
        let line := fun i : Fin l => ({a i, b i, a i + b i} : Finset V)
        let lines := Finset.univ.image line
        let mass := fun H : Finset V => ∑ i, if line i = H then s i else 0
        let N := ∑ i, s i
        let free := Module.finrank F S
        let K := fun z : V =>
          Matrix.blockDiagonal' (fun i => dot (a i) z • U i + dot (b i) z • W i)
        let w := Fintype.card (I ⊕ I)
        let coord := Fintype.equivFin (I ⊕ I)
        let table := fun (A : T) (z : V) (x y : Fin (w+1)) =>
          let X := Matrix.fromBlocks A (K z) (K z).transpose (0 : T)
          Fin.cases false (fun i => Fin.cases false (fun j =>
            decide (X (coord.symm i) (coord.symm j) ≠ 0)) y) x
        let bank := fun t : ℕ =>
          ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : T → V → ℕ),
            PEqualNP.MetaComplexity.NestedCover.ReadsBack ((w+1)+(w+1)) C ∧
            (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
            ∀ A ∈ S, ∀ z : V,
              (depths ((w+1)+(w+1)) C).getD (tap A z) 0 ≤ 1 ∧
              PEqualNP.Represents.Represents (table A z) ⟨C.gates, tap A z⟩
        let odd := lines.filter (fun H => mass H % 2 = 1)
        let g := odd.card
        (∀ z : (H : ↥odd) → V, (∀ H, z H = 0 ∨ z H ∈ H.val) →
          (∑ H, z H) = 0 → ∀ H, z H = 0) →
        (∀ t : ℕ, bank t → free ≤ t ∧
          3*N + min g (if g % 2 = 0 then 4 else 3) ≤ 2*(t-free)) ∧
        ∀ t : ℕ, free + (3*N+g)/2 ≤ t → bank t) := by
  sorry
