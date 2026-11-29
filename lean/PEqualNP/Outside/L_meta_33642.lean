import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_33642 : (let header := fun z : Nat => List.replicate z true ++ [false]
let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
∃ (M : Turing.TM2ComputableAux Bool Bool) (c : Nat), (∀ i, Finite (M.tm.Γ i)) ∧
∀ (k b : Nat) (crown : Bool), 2 ≤ k → (crown = true → 7 ≤ k) →
  let nr := if crown then k+2 else k
  let nc := if crown then k+1 else k
  let A := fun (i : Fin nr) (j : Fin nc) => if crown then
    decide (i.val ≠ k+1 ∧ ¬ (i.val < k ∧ i.val = j.val)) else decide (i.val = j.val)
  let Fn := (Fin nr → Bool) → (Fin nc → Bool) → Bool
  let eligible := fun f : Fn => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (if crown then PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2*k+1 else PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*k) ∧
    PEqualNP.Represents.Represents A C ∧ ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)
  ∀ (hard : List ((Fin nr → Bool) × (Fin nc → Bool)))
    (soft : List (((Fin nr → Bool) × (Fin nc → Bool)) × Bool)),
  let fits := fun f : Fn => eligible f ∧ ∀ h ∈ hard, f h.1 h.2 = crown
  let score := fun f : Fn => (soft.filter (fun t => decide (f t.1.1 t.1.2 = t.2))).length
  let probe := fun f : Fn => (pairs k).toFinset.filter (fun e =>
    f (fun i => decide (i.val = e.1.val ∨ i.val = e.2.val)) (fun _ => false) = !crown)
  let vs := (pairs k).toFinset
  let strong := fun I : Finset (Fin k × Fin k) => ∀ K ⊆ I,
    ∃ (offset : Int) (w : Fin k × Fin k → Int), ∀ f : Fn, fits f → probe f ∩ I = K →
      (score f : Int) = offset + ((probe f) \ I).sum w
  let banks := fun z : (Fin nr → Bool) × (Fin nc → Bool) => List.ofFn z.1 ++ List.ofFn z.2
  let x := [crown] ++ header k ++ header hard.length ++ hard.flatMap banks ++
    header soft.length ++ soft.flatMap (fun t => banks t.1 ++ [t.2])
  let input := header b ++ x
  let mask := fun S : Finset (Fin k × Fin k) => (pairs k).map (fun e => decide (e ∈ S))
  let bits := fun j : Nat => (List.range (soft.length.log2+1)).map (fun i => j.testBit i)
  let within := ∃ I ⊆ vs, I.card ≤ b ∧ strong I
  ∃ out : List Bool,
    Nonempty (Turing.TM2OutputsInTime M.tm (input.map M.inputAlphabet.invFun)
      (some (out.map M.outputAlphabet.invFun)) (2^(c*(b+1))*(input.length+2)^c)) ∧
    (out = [false] ↔ ¬ within) ∧
    (within → ∃ (I : Finset (Fin k × Fin k)) (slot : Fin (k/2+1) → List Bool),
      I ⊆ vs ∧ I.card ≤ b ∧ strong I ∧ (∀ J ⊆ vs, strong J → I.card ≤ J.card) ∧
      out = [true] ++ mask I ++ (List.finRange (k/2+1)).flatMap slot ∧
      ∀ s, let present := ∃ f : Fn, fits f ∧ (probe f).card = s.val
           (¬present → slot s = List.replicate (1+(pairs k).length+soft.length.log2+1) false) ∧
           (present → ∃ f : Fn, fits f ∧ (probe f).card = s.val ∧
             (∀ g : Fn, fits g → (probe g).card = s.val → score g ≤ score f) ∧
             slot s = [true] ++ mask (probe f) ++ bits (score f)))) := by
  sorry
