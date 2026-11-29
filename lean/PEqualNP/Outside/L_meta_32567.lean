import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_32567 : (let header := fun n : Nat => List.replicate n true ++ [false]
let frame := fun xs : List Bool => xs.flatMap (fun b => [true,b]) ++ [false]
let field := fun (k z : Nat) => (List.range (k.log2+1)).map (fun i => z.testBit i)
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)
∃ write read residue : List Bool → List Bool, fast write ∧ fast read ∧ fast residue ∧
  ∀ (n : Nat), 0 < n → ∀ A : Fin n → Fin n → Bool,
    let v := 2*n
    let e := fun h : Nat => 2*(n+h)
    let q := fun h : Nat => 2*e h+1
    let cells := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))
    let B : Matrix (Fin n) (Fin n) Nat := fun i j => (A i j).toNat
    let mat := cells.toFinset.powerset.filter (fun S =>
      (∀ z ∈ S, A z.1 z.2 = true) ∧ (S.image Prod.fst).card = S.card ∧
      (S.image Prod.snd).card = S.card)
    let m := fun r : Nat => (mat.filter (fun S => S.card = r)).card
    let I := fun j : Nat => Nat.card {P : Equiv.Perm (Fin j) // Function.Involutive P}
    let links := fun h : Nat =>
      let port := fun (block j : Nat) => block*q h +
        (if j = 0 then 0 else if j = e h+1 then 2*e h else 2*j-1)
      cells.flatMap (fun z =>
        let l := port z.1.val (2*z.2.val)
        let l' := port z.1.val (2*z.2.val+1)
        let r := port (n+z.2.val) (2*z.1.val)
        let r' := port (n+z.2.val) (2*z.1.val+1)
        if A z.1 z.2 then [(l,r),(l',r')] else [(l,l'),(r,r')]) ++
      (List.range v).flatMap (fun u => (List.range (h+1)).map (fun j =>
        (port u (2*n+2*j),port u (2*n+2*j+1))))
    let size := fun h : Nat => v*q h+2*(links h).length
    let rows := fun h : Nat =>
      (List.range v).flatMap (fun u => (List.range (e h)).map (fun j =>
        let b := u*q h+2*j
        [b,b+1,b+2])) ++ (links h).zipIdx.flatMap (fun z =>
          let b := v*q h+2*z.2
          [[b,b+1,z.1.1],[b,b+1,z.1.2]])
    let Z := fun h : Nat => let k := size h
      let Fn := (Fin k → Bool) → (Fin k → Bool) → Bool
      Nat.card {f : Fn // (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*k ∧
        PEqualNP.Represents.Represents (fun i j : Fin k => decide (i=j)) C ∧
        ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
        ∀ R ∈ rows h, f (fun i => decide (i.val ∈ R)) (fun _ => false) = true}
    (∀ h : Nat, write (header n ++ header h ++ cells.map (fun z => A z.1 z.2)) =
      header (size h) ++ (rows h).flatMap (fun R => R.flatMap (field (size h))) ∧
      ((rows h).map List.toFinset).Nodup ∧
      (∀ R ∈ rows h, R.length = 3 ∧ R.Nodup ∧ ∀ u ∈ R, u < size h) ∧
      (∀ u : Fin (size h), ((rows h).filter (fun R => decide (u.val ∈ R))).length = 2) ∧
      0 < Z h ∧ Z h = (Finset.range (n+1)).sum (fun r =>
        4^r*m r*(q h)^(2*n-2*r)*I (2*n-2*r))) ∧
    read (header n ++ (List.range (n+1)).flatMap (fun h => frame (Z h).bits)) = B.permanent.bits ∧
    ∀ d : Nat, 1 < d → Odd d →
      let h := (4*n+1)*(d^2-1)/4
      q h = (4*n+1)*d^2 ∧
      Z h % (d^2) = (4^n*B.permanent) % (d^2) ∧
      residue (header n ++ header d ++ (Z h % (d^2)).bits) = (B.permanent % (d^2)).bits) := by
  sorry
