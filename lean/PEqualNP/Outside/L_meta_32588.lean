import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_32588 : (∀ (N t : ℕ), 5 < N → N < 2*t → t ≤ N →
  let X := Fin N
  let Circ := PEqualNP.CircuitLowerBounds.Circuit
  let legal := fun (C : Circ) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧ C.output < N+N+C.size ∧
    ∀ gate ∈ C.gates, gate.inputs.length ≤ 2 ∧
      (gate.op = .and ∨ gate.op = .or ∨ (gate.op = .not ∧ gate.inputs.length = 1))
  let table := fun (C : Circ) (x y : X) => C.eval (PEqualNP.Represents.oneEach x y)
  let area := fun (C : Circ) =>
    ((Finset.univ : Finset (X × X)).filter (fun z => table C z.1 z.2 = true)).card
  let loss := fun (C : Circ) (u : ℕ) =>
    ((Finset.univ : Finset (X × X)).filter (fun z => table C z.1 z.2 ≠
      decide ((z.2.val + N - z.1.val + N - u % N) % N < t))).card
  let A := 3*N-2
  let bench := N*(N*t)-(2*t-N)*A
  let L := N/Nat.gcd N t
  let least := if L=1 then 1 else if L % 2=0 then L/2 else (L+3)/2
  let fits := fun (C : Circ) => legal C ∧ C.size ≤ 2 ∧ area C ≤ A
  let prob := fun (M : ℕ) (w : Fin M → ℝ) => (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1
  (∀ M : ℕ,
    (∃ (D : Fin M → Circ) (w : Fin M → ℝ), (∀ i, fits (D i)) ∧ prob M w ∧
      ∀ u : X, (N : ℝ)*(∑ i, w i*(loss (D i) u.val : ℝ)) ≤ (bench : ℝ)) ↔ least ≤ M) ∧
  (N % 2=1 → ∀ D : Circ, fits D → area D = A →
    let optimal := fun (w : X → ℝ) => ∀ u : X,
      (N : ℝ)*(∑ v : X, w v*(loss D (u.val+N-v.val) : ℝ)) ≤ (bench : ℝ)
    let supp := fun (w : X → ℝ) =>
      (Finset.univ.filter (fun v : X => @decide (0 < w v) (Classical.propDecidable _))).card
    (∀ w : X → ℝ, prob N w →
      (optimal w ↔ ∀ u v : X, v.val=(u.val+t) % N → w v=w u)) ∧
    (∀ M : ℕ, (∃ w : X → ℝ, prob N w ∧ optimal w ∧ supp w ≤ M) ↔ L ≤ M))) := by
  sorry
