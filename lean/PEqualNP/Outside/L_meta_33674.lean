import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_33674 : (let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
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
  let I := Σ i : Fin l, Fin (2*s i)
  let M := Matrix I I F
  let dot := fun (a z : V) => ∑ k, a k * z k
  ∀ (a b : Fin l → V), (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ a i ≠ b i) →
    let line := fun i : Fin l => ({a i,b i,a i+b i} : Finset V)
    (∀ i j, i ≠ j → Disjoint (line i) (line j)) →
    ∀ (U W : (i : Fin l) → Matrix (Fin (2*s i)) (Fin (2*s i)) F),
      (∀ i, (U i).rank = 2*s i ∧ (W i).rank = 2*s i ∧ (U i + W i).rank = 2*s i) →
      let K := fun (z : V) =>
        Matrix.blockDiagonal' (fun i => dot (a i) z • U i + dot (b i) z • W i)
      let w := Fintype.card I
      let coord := Fintype.equivFin I
      let width := (w+1)+(w+1)
      let table := fun (z : V) (x y : Fin (w+1)) =>
        Fin.cases false (fun i => Fin.cases false (fun j =>
          decide (K z (coord.symm i) (coord.symm j) ≠ 0)) y) x
      let mixed := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (j : Fin C.gates.length)
          (x y : I) =>
        let val := fun (r c : Fin (w+1)) =>
          (⟨C.gates,width+j.val⟩ : PEqualNP.CircuitLowerBounds.Circuit).eval
            (PEqualNP.Represents.oneEach r c)
        xor (xor (val (coord x).succ (coord y).succ) (val (coord x).succ 0))
          (xor (val 0 (coord y).succ) (val 0 0))
      ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : V → ℕ),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack width C →
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
        (∀ z : V, (depths width C).getD (tap z) 0 ≤ 1 ∧
          PEqualNP.Represents.Represents (table z) ⟨C.gates,tap z⟩) →
        let live := Finset.univ.filter (fun j : Fin C.gates.length => nonlinear (C.gates.get j))
        let d := 2*live.card - 3*(∑ i, s i)
        let R := fun j : Fin C.gates.length => (fun x y => if mixed C j x y then 1 else 0 : M)
        3*(∑ i, s i) ≤ 2*live.card ∧
        ∃ (E : Finset (Fin C.gates.length))
          (L T : (i : Fin l) → Matrix (Fin (2*s i)) (Fin (2*s i)) F),
          let proj := fun (A : M) => Matrix.blockDiagonal' L * A * Matrix.blockDiagonal' T
          E ⊆ live ∧ 2*E.card ≤ d ∧
          (∀ i, L i * L i = L i ∧ T i * T i = T i ∧
            (2*s i - (L i).rank) + (2*s i - (T i).rank) + 8*E.card ≤ 4*d) ∧
          (∀ j ∈ live \ E, ∃ B : Finset (Fin l), B.card ≤ 1 ∧
            ∀ x y, proj (R j) x y ≠ 0 → x.1 ∈ B ∧ y.1 ∈ B) ∧
          ∀ z : V, proj (K z) ∈ Submodule.span F {A : M |
            ∃ j ∈ live \ E, A = proj (R j)}) := by
  sorry
