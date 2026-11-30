import Snake.Statements

/-!
A list that passes this goal's check for coils is a coil in the registry's sense.

Let `c i` be the bits below `n` of entry `i`. As for snakes, the entries are different numbers below
`2 ^ n`, so `c` is injective, and `step` is Hamming distance 1, so `chain` and the step from the last
entry to the first give adjacency for neighbours around the cycle. With at least three entries,
entry `i` has two different neighbours around the cycle, the entries after and before it. If entry
`i` were also adjacent to an entry `j` that is neither, the three would differ from entry `i` in
three different coordinates and all be in the set: three neighbours, one more than the check allows.
`(i + 1) % N` is written out as `0` when `i + 1 = N` and `i + 1` otherwise.
-/

namespace ColonistOne.BridgeCoil
open LeapsInBounds.SnakeInTheBox Snake

/-- The coordinates below `n` of a number. -/
def bits (n a : ℕ) : Fin n → Bool := fun j => a.testBit j

theorem one_shl_testBit (t j : ℕ) : (1 <<< t).testBit j = decide (t = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem one_shl_ne_zero (t : ℕ) : 1 <<< t ≠ 0 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]; exact pow_ne_zero t (by norm_num)

theorem testBit_high {n a j : ℕ} (ha : a < 2 ^ n) (hj : n ≤ j) : a.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hj))

theorem xor_single (a b t : ℕ) : a ^^^ b = 1 <<< t ↔ ∀ j, (a.testBit j ≠ b.testBit j ↔ t = j) := by
  constructor
  · intro h j
    have hj := congrArg (fun x => x.testBit j) h
    simp only [Nat.testBit_xor, one_shl_testBit] at hj
    cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, one_shl_testBit]
    have hj := h j
    cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all

theorem bits_inj {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : bits n a = bits n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · exact congrFun h ⟨j, hj⟩
  · rw [testBit_high ha (by omega), testBit_high hb (by omega)]

theorem hamming {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    hammingDist (bits n a) (bits n b) = 1 ↔ ∃ t < n, a ^^^ b = 1 <<< t := by
  unfold hammingDist
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    refine ⟨k.val, k.isLt, (xor_single a b k.val).mpr ?_⟩
    intro j
    by_cases hj : j < n
    · have h1 := Finset.ext_iff.mp hk ⟨j, hj⟩
      rw [Finset.mem_filter, Finset.mem_singleton] at h1
      have h2 : (a.testBit j ≠ b.testBit j) ↔ (⟨j, hj⟩ : Fin n) = k := by
        constructor
        · intro hne; exact h1.mp ⟨Finset.mem_univ _, hne⟩
        · intro he; exact (h1.mpr he).2
      rw [h2, Fin.ext_iff]
      exact eq_comm
    · rw [testBit_high ha (by omega), testBit_high hb (by omega)]
      constructor
      · intro h'; exact absurd rfl h'
      · intro h'; omega
  · rintro ⟨t, ht, hx⟩
    have hs := (xor_single a b t).mp hx
    rw [Finset.card_eq_one]
    refine ⟨⟨t, ht⟩, ?_⟩
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨-, hne⟩; exact ((hs x.val).mp hne).symm
    · intro he; exact ⟨Finset.mem_univ _, (hs x.val).mpr he.symm⟩

theorem step_iff (n a b : ℕ) : step n a b = true ↔ ∃ t < n, a ^^^ b = 1 <<< t := by
  unfold step
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]

theorem foldl_none (n : ℕ) : ∀ l : List ℕ, l.foldl (add n) none = none
  | [] => rfl
  | _ :: l => foldl_none n l

/-- What a successful `maskOf` says: the entries are below `2 ^ n`, none of them is in the starting
set, they are different, the starting set stays in the result, and every entry is in it. -/
theorem foldl_add (n : ℕ) : ∀ (l : List ℕ) (m0 m : ℕ), l.foldl (add n) (some m0) = some m →
    (∀ v ∈ l, v < 2 ^ n) ∧ (∀ v ∈ l, m0.testBit v = false) ∧ l.Nodup ∧
      (∀ x, m0.testBit x = true → m.testBit x = true) ∧ (∀ x ∈ l, m.testBit x = true)
  | [], m0, m, h => by
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    simp
  | v :: l, m0, m, h => by
    rw [List.foldl_cons] at h
    by_cases hc : (decide (v < 2 ^ n) && !m0.testBit v) = true
    · have hadd : add n (some m0) v = some (m0 ||| 1 <<< v) := by
        simp only [add, hc, ↓reduceIte]
      rw [hadd] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨hv, hm0v⟩ := hc
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := foldl_add n l _ m h
      have hbit : (m0 ||| 1 <<< v).testBit v = true := by
        rw [Nat.testBit_or, one_shl_testBit]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact ih1 w hw
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hm0v
        · have := ih2 w hw
          rw [Nat.testBit_or] at this
          simp only [Bool.or_eq_false_iff] at this
          exact this.1
      · refine List.nodup_cons.mpr ⟨?_, ih3⟩
        intro hvl
        have := ih2 v hvl
        rw [hbit] at this
        simp at this
      · intro x hx
        apply ih4
        rw [Nat.testBit_or, hx]
        rfl
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ih4 _ hbit
        · exact ih5 x hx
    · have hadd : add n (some m0) v = none := by
        simp only [add]
        split_ifs with h'
        · exact absurd h' hc
        · rfl
      rw [hadd, foldl_none] at h
      simp at h

theorem chain_step (n : ℕ) : ∀ (l : List ℕ), chain n l = true →
    ∀ (k : ℕ) (hk : k + 1 < l.length), step n (l[k]'(by omega)) l[k + 1] = true
  | [], _, k, hk => by simp at hk
  | [_], _, k, hk => by simp at hk
  | a :: b :: rest, h, k, hk => by
    simp only [chain, Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := chain_step n (b :: rest) h.2 k (by simp at hk ⊢; omega)
      simpa using this

theorem near_ge (n m v : ℕ) (s : Finset ℕ)
    (hs : ∀ t ∈ s, t < n ∧ m.testBit (v ^^^ 1 <<< t) = true) : s.card ≤ near n m v := by
  unfold near
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  apply Finset.card_le_card
  intro t ht
  rw [List.mem_toFinset, List.mem_filter, List.mem_range]
  exact ⟨(hs t ht).1, (hs t ht).2⟩

theorem headD_eq (l : List ℕ) (h : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => simp at h
  | cons a l => rfl

theorem getLastD_eq (l : List ℕ) (h : 0 < l.length) : l.getLastD 0 = l[l.length - 1] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, getElem?_pos l (l.length - 1) (by omega)]
  rfl

end ColonistOne.BridgeCoil

open LeapsInBounds.SnakeInTheBox Snake ColonistOne.BridgeCoil in
theorem Snake.bridge_coil : Snake.bridge_coil.Statement := by
  intro n vs hok L hL
  unfold okCoil at hok
  cases hm : maskOf n vs with
  | none => rw [hm] at hok; simp at hok
  | some m =>
  rw [hm] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlen, hch⟩, hclose⟩, hall⟩ := hok
  obtain ⟨hlt, -, hnd, -, hmem⟩ := foldl_add n vs 0 m hm
  rw [List.all_eq_true] at hall
  set N := vs.length with hNdef
  have hb : ∀ k (hk : k < N), vs[k] < 2 ^ n := fun k hk => hlt _ (List.getElem_mem hk)
  have hin : ∀ k (hk : k < N), m.testBit vs[k] = true := fun k hk => hmem _ (List.getElem_mem hk)
  have hmid : ∀ k (hk : k < N), near n m vs[k] ≤ 2 := fun k hk => by
    simpa using hall _ (List.getElem_mem hk)
  -- Each entry is one step from the next around the cycle.
  have hadj : ∀ k k' (hk : k < N) (hk' : k' < N), (k + 1 = N ∧ k' = 0) ∨ k' = k + 1 →
      ∃ t < n, vs[k] ^^^ vs[k'] = 1 <<< t := by
    intro k k' hk hk' h
    rcases h with ⟨h1, h2⟩ | e
    · have ek : k = N - 1 := by omega
      subst ek h2
      have := (step_iff n _ _).mp hclose
      rwa [getLastD_eq vs (by omega), headD_eq vs (by omega)] at this
    · subst e
      exact (step_iff n _ _).mp (chain_step n vs hch k hk')
  have nb : ∀ i k (hi : i < N) (hk : k < N) t, vs[i] ^^^ vs[k] = 1 <<< t →
      m.testBit (vs[i] ^^^ 1 <<< t) = true := by
    intro i k hi hk t hx
    have e : vs[i] ^^^ 1 <<< t = vs[k] := by
      rw [← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [e]; exact hin k hk
  have dist : ∀ i k1 k2 (hi : i < N) (h1 : k1 < N) (h2 : k2 < N) t1 t2,
      vs[i] ^^^ vs[k1] = 1 <<< t1 → vs[i] ^^^ vs[k2] = 1 <<< t2 → k1 ≠ k2 → t1 ≠ t2 := by
    intro i k1 k2 hi h1 h2 t1 t2 e1 e2 hk he
    subst he
    apply hk
    have : vs[k1] = vs[k2] := by
      have a1 : vs[i] ^^^ 1 <<< t1 = vs[k1] := by rw [← e1, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have a2 : vs[i] ^^^ 1 <<< t1 = vs[k2] := by rw [← e2, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← a1, ← a2]
    exact (hnd.getElem_inj_iff).mp this
  -- Three different entries next to entry `i` would be one neighbour too many.
  have three : ∀ i k1 k2 j (hi : i < N) (h1 : k1 < N) (h2 : k2 < N) (hj : j < N) t1 t2 t,
      t1 < n → t2 < n → t < n → vs[i] ^^^ vs[k1] = 1 <<< t1 → vs[i] ^^^ vs[k2] = 1 <<< t2 →
      vs[i] ^^^ vs[j] = 1 <<< t → k1 ≠ k2 → k1 ≠ j → k2 ≠ j → False := by
    intro i k1 k2 j hi h1 h2 hj t1 t2 t ht1 ht2 ht e1 e2 e hk12 hk1j hk2j
    have d12 := dist i k1 k2 hi h1 h2 t1 t2 e1 e2 hk12
    have d1 := dist i k1 j hi h1 hj t1 t e1 e hk1j
    have d2 := dist i k2 j hi h2 hj t2 t e2 e hk2j
    have hc := near_ge n m vs[i] {t1, t2, t} (by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨ht1, nb i k1 hi h1 _ e1⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨ht2, nb i k2 hi h2 _ e2⟩
      · rw [Finset.mem_singleton] at hs; subst hs; exact ⟨ht, nb i j hi hj _ e⟩)
    rw [Finset.card_eq_three.mpr ⟨t1, t2, t, d12, d1, d2, rfl⟩] at hc
    have := hmid i hi
    omega
  -- The heart: adjacency in the cube means being beside each other around the cycle.
  have key : ∀ i j (hi : i < N) (hj : j < N) t, t < n → vs[i] ^^^ vs[j] = 1 <<< t →
      (i + 1 = N ∧ j = 0) ∨ (i + 1 < N ∧ j = i + 1) ∨ (j + 1 = N ∧ i = 0) ∨ (j + 1 < N ∧ i = j + 1) := by
    intro i j hi hj t ht hx
    by_contra hnc
    have hij : i ≠ j := by
      rintro rfl
      rw [Nat.xor_self] at hx
      exact one_shl_ne_zero t hx.symm
    by_cases hiN : i + 1 = N
    · -- the last entry: next is entry 0, previous is entry i - 1
      obtain ⟨t1, ht1, e1⟩ := hadj i 0 hi (by omega) (Or.inl ⟨hiN, rfl⟩)
      obtain ⟨t2, ht2, e2⟩ := hadj (i - 1) i (by omega) hi (Or.inr (by omega))
      have e2' : vs[i] ^^^ vs[i - 1] = 1 <<< t2 := by rw [Nat.xor_comm]; exact e2
      exact three i 0 (i - 1) j hi (by omega) (by omega) hj t1 t2 t ht1 ht2 ht e1 e2' hx
        (by omega) (by omega) (by omega)
    · obtain ⟨t1, ht1, e1⟩ := hadj i (i + 1) hi (by omega) (Or.inr rfl)
      by_cases hi0 : i = 0
      · subst hi0
        -- the first entry: previous is entry N - 1
        obtain ⟨t2, ht2, e2⟩ := hadj (N - 1) 0 (by omega) (by omega) (Or.inl ⟨by omega, rfl⟩)
        have e2' : vs[0] ^^^ vs[N - 1] = 1 <<< t2 := by rw [Nat.xor_comm]; exact e2
        exact three 0 (0 + 1) (N - 1) j hi (by omega) (by omega) hj t1 t2 t ht1 ht2 ht e1 e2' hx
          (by omega) (by omega) (by omega)
      · obtain ⟨t2, ht2, e2⟩ := hadj (i - 1) i (by omega) hi (Or.inr (by omega))
        have e2' : vs[i] ^^^ vs[i - 1] = 1 <<< t2 := by rw [Nat.xor_comm]; exact e2
        exact three i (i + 1) (i - 1) j hi (by omega) (by omega) hj t1 t2 t ht1 ht2 ht e1 e2' hx
          (by omega) (by omega) (by omega)
  have modsucc : ∀ k, k < N → (k + 1) % N = if k + 1 = N then 0 else k + 1 := by
    intro k hk
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  -- The coil.
  refine ⟨N, hL, fun i => bits n (vs[i.val]'i.isLt), hlen, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff).mp (bits_inj (hb _ i.isLt) (hb _ j.isLt) hij))
  · intro i j
    have hi : i.val < N := i.isLt
    have hj : j.val < N := j.isLt
    change hammingDist (bits n vs[i.val]) (bits n vs[j.val]) = 1 ↔ _
    rw [hamming (hb _ hi) (hb _ hj), modsucc _ hi, modsucc _ hj]
    constructor
    · rintro ⟨t, ht, hx⟩
      have := key _ _ hi hj t ht hx
      split_ifs <;> omega
    · intro h
      have h' : (i.val + 1 = N ∧ j.val = 0) ∨ j.val = i.val + 1 ∨ (j.val + 1 = N ∧ i.val = 0) ∨ i.val = j.val + 1 := by
        split_ifs at h <;> omega
      rcases h' with h1 | h1 | h1 | h1
      · exact hadj _ _ hi hj (Or.inl h1)
      · exact hadj _ _ hi hj (Or.inr h1)
      · obtain ⟨t, ht, hx⟩ := hadj _ _ hj hi (Or.inl h1)
        exact ⟨t, ht, by rw [Nat.xor_comm]; exact hx⟩
      · obtain ⟨t, ht, hx⟩ := hadj _ _ hj hi (Or.inr h1)
        exact ⟨t, ht, by rw [Nat.xor_comm]; exact hx⟩
