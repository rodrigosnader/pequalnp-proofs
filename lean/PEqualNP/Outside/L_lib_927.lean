import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_927 : (∀ D : ℕ → ℕ, (∀ t, 2 ≤ D t) →
  Filter.Tendsto (fun t : ℕ => ((D t : ℝ)+1)*Real.sqrt ((2 : ℝ)^(D t))/(t : ℝ))
    Filter.atTop (nhds 0) →
  ∀ ε : ℝ, 0 < ε →
  Filter.Tendsto (fun t : ℕ =>
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let F := ZMod 2
  let n := 6*t
  let a := 3*t
  let W := Fin n → F
  letI : Fintype (Submodule F W) := Fintype.ofFinite _
  let next := fun i : Fin n =>
    (⟨(i.val+1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ : Fin n)
  let h := fun (i : Fin n) (b : Fin 4) =>
    if i.val % 2 = b.val / 2 ∧ (i.val / 2 % 3 = b.val % 2 ∨ i.val / 2 % 3 = 2)
    then (1:F) else 0
  let good := fun U : Submodule F W =>
    (∀ x ∈ U, ∀ b : Fin 4, (∑ i, h i b * x i) = 0) ∧
    (∀ x ∈ U, ∀ y ∈ U, ∀ i, x i * y (next i) = x (next i) * y i)
  let supp := fun U : Submodule F W =>
    Finset.univ.filter (fun i : Fin n => ∃ x ∈ U, x i ≠ 0)
  let sites := fun (S : Finset (Fin n)) (p : ℕ) =>
    (S.filter (fun i => i.val % 2 = p)).card
  let spaces := (Finset.univ : Finset (Submodule F W)).filter good
  let mixed := spaces.filter (fun U => 0 < sites (supp U) 0 ∧ 0 < sites (supp U) 1)
  let d := D t
  let layer := mixed.filter (fun U : Submodule F W => Module.finrank F U = d)
  let host := fun U : Submodule F W =>
    (spaces.filter (fun E : Submodule F W => U ≤ E)).sup (fun E => Module.finrank F E)
  let L := 1 + Real.sqrt ((2 : ℝ)^d - 1)
  let typical := layer.filter (fun U : Submodule F W =>
    |2*(L+1)*((a-host U : ℕ) : ℝ)/(n : ℝ)-1| ≤ ε)
  (typical.card : ℝ)/(layer.card : ℝ)) Filter.atTop (nhds 1)) := by
  sorry
