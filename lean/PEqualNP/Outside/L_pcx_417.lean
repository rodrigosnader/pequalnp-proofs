import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_417 : (∃ C : ℕ, 0 < C ∧ ∀ k r : ℕ, 0 < k →
  let rot := fun (s x : ℕ) => ((x <<< (s % k)) ||| (x >>> (k - s % k))) % 2^k
  let step := fun (x : ℕ) => (List.range k).foldl (fun (acc i : ℕ) =>
    acc ||| ((xor (x.testBit i) (!(x.testBit ((i+1)%k)) && x.testBit ((i+2)%k))).toNat <<< i)) 0
  let c := fun (j : ℕ) => 3^(k+j) % 2^k
  let X := Fin 3 → Fin (2^k)
  let ok := fun (x : X) =>
    let w := (x 2).val
    let f := (List.range r).foldl (fun (p i : ℕ) =>
      let t := i+1
      step (p ^^^ rot 1 p ^^^ rot (k-1) p) ^^^ rot (2*(t-1)) w ^^^ c t)
      (rot 1 w ^^^ (x 0).val)
    let g := (List.range r).foldl (fun (p i : ℕ) =>
      let t := i+1
      step (p ^^^ rot 2 p ^^^ rot (k-2) p) ^^^ rot (3*t+1) w ^^^ c (r+t))
      (rot 3 w ^^^ (x 1).val)
    f < 2^(k-(k+1)/2) ∧ g < 2^(k-(k+1)/2)
  ∃ n T : ℕ, n ≤ C*(k+1)*(r+1) ∧
    let V := Bool × Fin n
    let Y := V → Bool
    ∃ (σ τ : Equiv.Perm (Fin n)) (mark : ((Fin 3 × Fin k) × Bool) ↪ Fin n) (anchor : Fin n),
      (∀ j, mark j ≠ anchor) ∧
      ∃ place : Fin n ↪ (Fin (r+1) × Fin k × Fin C),
      let delta := fun (a b : ℕ) => max a b - min a b
      let near := fun (i j : Fin n) =>
        let dt := delta (place i).1.val (place j).1.val
        let dx := delta (place i).2.1.val (place j).2.1.val
        dt ≤ 1 ∧ min dx (k-dx) ≤ C
      (∀ i, near i (σ i) ∧ near i (τ i)) ∧
      (∀ j : (Fin 3 × Fin k) × Bool,
        (place (mark j)).1.val = 0 ∧ (place (mark j)).2.1 = j.1.2) ∧
      let cost := fun (y : Y) =>
        (Finset.univ.filter (fun i : Fin n => y (false,i) ≠ y (true,i))).card +
        (Finset.univ.filter (fun i : Fin n => y (false,i) ≠ y (true,σ i))).card +
        (Finset.univ.filter (fun i : Fin n => y (false,i) = y (true,τ i))).card
      (∀ y : Y, T ≤ cost y) ∧
      (∀ y : Y, cost y = T → y (false,anchor) = false →
        (Finset.univ.filter (fun p : V => y p = true)).card = n ∧
        ∀ j : Fin 3 × Fin k, y (false,mark (j,true)) = !(y (false,mark (j,false)))) ∧
      ∀ pins : Fin 3 × Fin k → Option Bool,
        (Finset.univ.filter (fun y : Y => cost y = T ∧ y (false,anchor) = false ∧
          ∀ j s, pins j = some s → y (false,mark (j,s)) = false)).card =
        (Finset.univ.filter (fun x : X => ok x ∧
          ∀ j s, pins j = some s → ((x j.1).val.testBit j.2.val) = s)).card) := by
  sorry
