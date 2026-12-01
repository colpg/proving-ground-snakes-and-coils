import Snake.Statements

open LeapsInBounds.SnakeInTheBox
open scoped BigOperators

private def weight {n : ℕ} (u : Fin n → Bool) : ℕ := ∑ i, (u i).toNat

private theorem weight_step {n : ℕ} {u v : Fin n → Bool} (ha : Adj u v) :
    weight u + 1 = weight v ∨ weight v + 1 = weight u := by
  classical
  obtain ⟨a, hs⟩ := Finset.card_eq_one.mp (show (Finset.univ.filter (fun i => u i ≠ v i)).card = 1 from ha)
  have differs (i : Fin n) : u i ≠ v i ↔ i = a := by
    simpa using (show i ∈ Finset.univ.filter (fun j => u j ≠ v j) ↔ i ∈ ({a} : Finset (Fin n)) by rw [hs])
  let s := (Finset.univ : Finset (Fin n)).erase a
  have same : ∑ i ∈ s, (u i).toNat = ∑ i ∈ s, (v i).toNat := by
    apply Finset.sum_congr rfl
    intro i hi
    have h : u i = v i := by
      by_contra he
      exact (Finset.mem_erase.mp hi).1 ((differs i).mp he)
    rw [h]
  have hu : (∑ i ∈ s, (u i).toNat) + (u a).toNat = weight u :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  have hv : (∑ i ∈ s, (v i).toNat) + (v a).toNat = weight v :=
    Finset.sum_erase_add _ _ (Finset.mem_univ a)
  have hn := (differs a).mpr rfl
  rw [same] at hu
  cases h₁ : u a <;> cases h₂ : v a <;> simp_all [Bool.toNat]

private theorem even_coil {n m : ℕ} {c : Fin m → Fin n → Bool} (hc : IsCoil c) :
    m % 2 = 0 := by
  have pos : 0 < m := by have := hc.1; omega
  let atIndex (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ pos⟩
  let w (k : ℕ) := weight (c (atIndex k))
  have edge (k : ℕ) : Adj (c (atIndex k)) (c (atIndex (k+1))) := by
    apply (hc.2.2 _ _).mpr
    left
    exact Nat.mod_add_mod k m 1
  have inv (k : ℕ) : (w k + k) % 2 = (w 0) % 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases weight_step (edge k) with h | h
      · change w k + 1 = w (k+1) at h
        omega
      · change w (k+1) + 1 = w k at h
        omega
  have hw : w m = w 0 := by simp [w, atIndex]
  have h := inv m
  rw [hw] at h
  omega

theorem Snake.coil_peel_even : Snake.coil_peel_even.Statement := by
  intro n L hL hcoil
  obtain ⟨m, hm, c, hc⟩ := hcoil
  have he := even_coil hc
  have room : L+1 < m := by omega
  let lift (i : Fin (L+1)) : Fin m := ⟨i.val, by omega⟩
  refine ⟨L, le_rfl, fun i => c (lift i), ?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg (fun k : Fin m => k.val) (hc.2.1 h))
  · intro i j
    change Adj (c (lift i)) (c (lift j)) ↔ _
    rw [hc.2.2]
    change (i.val+1)%m = j.val ∨ (j.val+1)%m = i.val ↔ _
    rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m),
        Nat.mod_eq_of_lt (by omega : j.val + 1 < m)]
