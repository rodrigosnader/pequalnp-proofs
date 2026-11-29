import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_452 : (∀ errors : ℕ, ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t →
  let T := Fin t
  let V := Option (T × Bool)
  let Pair := {p : T × T // p.1 < p.2}
  let E := Fin 3 × T
  let Mask := T → Fin 3
  let tail := fun e : E => if e.1 = 0 then some (e.2,false) else (none : V)
  let head := fun e : E => some (e.2,decide (e.1 ≠ 1))
  let weight := fun (g : Option Pair) (e : E) (diff : Bool) =>
    if e.1 = 0 then diff.toNat else if e.1 = 2 then 1 else
    if g.elim false (fun p => decide (p.val.1 = e.2 ∨ p.val.2 = e.2)) then
      (if diff then 1 else 3) else (2 : ℕ)
  let obs := fun (g : Option Pair) (p : Mask) =>
    ∑ x : V → Bool, if (∀ i : T, p i = 0 ∨ p i = (if x (some (i,false)) then 2 else 1)) ∧
      (Finset.univ.filter (fun e : E => x (tail e) ≠ x (head e))).card = 2*t then
      ∏ e : E, weight g e (xor (x (tail e)) (x (head e))) else 0
  let raw := fun (g : Option Pair) (p : Mask) =>
    g.elim (0 : Fin 3) (fun e => if p e.val.1 = 0 ∨ p e.val.2 = 0 then 0
      else if p e.val.1 = p e.val.2 then 1 else 2)
  let answer := fun (g : Option Pair) (p : Mask) =>
    if obs g p = obs none p then (0 : Fin 3) else if obs none p < obs g p then 1 else 2
  (∀ (g : Option Pair) (p : Mask), answer g p = raw g p ∧
    4*obs g p = (if raw g p = 0 then 4 else if raw g p = 1 then 5 else 3)*obs none p) ∧
  ∀ (pool : Finset (Option Pair)) (budget : Option Pair → ℕ),
    (∀ g ∈ pool, budget g ≤ errors) →
    let feasible := fun d : ℕ =>
      ∃ (ask : (i : Fin d) → (Fin i.val → Fin 3) → Mask)
        (out : (Fin d → Fin 3) → Option Pair),
        ∀ g ∈ pool, ∀ transcript : Fin d → Fin 3,
          (Finset.univ.filter (fun i : Fin d => transcript i ≠ answer g
            (ask i (fun j => transcript (j.castLE (Nat.le_of_lt i.isLt)))))).card ≤ budget g →
          out transcript = g
    let volume := fun (d : ℕ) => ∑ g ∈ pool,
      ∑ j ∈ Finset.range (budget g+1), 2^j * d.choose j
    ∀ d : ℕ, (feasible d → volume d ≤ 3^d) ∧ (volume d ≤ 3^d → feasible (d+C))) := by
  sorry
