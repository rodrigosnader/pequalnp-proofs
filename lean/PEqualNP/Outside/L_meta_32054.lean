import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_32054 : (∀ (k : ℕ) (hk : 0 < k), 21 ≤ k →
  let F := ZMod 2
  let W := Fin k → F
  let ix := fun n : ℕ => (⟨n % k, Nat.mod_lt _ hk⟩ : Fin k)
  let rot := fun (s : ℕ) (x : W) (i : Fin k) => x (ix (i.val + k - s % k))
  let mix := fun (s : ℕ) (x : W) (i : Fin k) =>
    x i + x (ix (i.val + s)) + x (ix (i.val + k - s % k))
  let step := fun (x : W) (i : Fin k) =>
    x i + (1 + x (ix (i.val + 1))) * x (ix (i.val + 2))
  let diff := fun (f : W → F) (v x : W) => f (x+v) - f x
  let quad := fun (f : W → F) => ∀ (v : Fin 3 → W) (x : W), (List.ofFn v).foldl diff f x = 0
  let tap := fun (w : W) (j : ℕ) => mix 2 (rot 3 w) (ix j)
  ∀ (u v r₁ r₂ c₁ c₂ : W) (A B : Fin k → Bool),
    let obs := fun (a : Fin k → Bool) (w : W) => ∑ i : Fin k, if a i then w i else 0
    let f := fun w : W =>
      let row := step (mix 1 (rot 1 w + u)) + w + r₁
      let col := step (mix 2 (rot 3 w + v)) + rot 4 w + c₁
      obs A (step (mix 1 row) + rot 2 w + r₂) +
        obs B (step (mix 2 col) + rot 7 w + c₂)
    let unit := fun (i j : Fin k) => if j = i then (1 : F) else 0
    let rowOn := ∃ i : Fin k, A i = true
    let good := fun d : W => mix 2 d = 0 ∧ (rowOn → mix 1 d = 0)
    let response := fun d : W => obs A (rot 2 d) + obs B (rot 7 d)
    (∀ (i : Fin k) (d h x : W),
      diff (diff (diff (diff f d) (unit (ix (i.val+k-5)))) (unit (ix (i.val+5)))) h x =
        if B i then tap d (i.val+1)*tap h (i.val+5) + tap d (i.val+5)*tap h (i.val+1) else 0) ∧
    ((∀ j : Fin k, ∃ i : Fin k, B i = true ∧ (ix (i.val+1) = j ∨ ix (i.val+5) = j)) →
      (∀ d : W, quad (diff f d) ↔ good d) ∧
      (∀ (d : W) (a : F), (∀ w : W, diff f d w = a) ↔ good d ∧ a = response d) ∧
      Nat.card {d : W // ∃ a : F, ∀ w : W, diff f d w = a} =
        (if 3 ∣ k then (if (∀ i, A i = false) ∧ 2 ∣ k then 16 else 4) else 1))) := by
  sorry
