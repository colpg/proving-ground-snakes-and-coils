import Snake.Statements

/-!
A list that passes this goal's check for snakes is a snake in the registry's sense.

Let `p i` be the bits below `n` of entry `i`. The entries are different numbers below `2 ^ n`
(`maskOf` fails otherwise), so their bits differ too, and `p` is injective. Two entries below
`2 ^ n` are at Hamming distance 1 exactly when they differ by one power of two below `2 ^ n`, which
is what `step` checks, so `chain` gives adjacency for neighbours in the list. For the converse,
suppose entry `i` were adjacent to an entry `j` that is not beside it. The entries beside `i` and
entry `j` are different entries, so they differ from entry `i` in different coordinates, and all of
them are in the set: entry `i` would have three neighbours in the set, or two if it is the first
or the last entry, one more than the check allows.
-/

namespace ColonistOne.BridgeSnake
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

end ColonistOne.BridgeSnake

open LeapsInBounds.SnakeInTheBox Snake ColonistOne.BridgeSnake in
theorem Snake.bridge_snake : Snake.bridge_snake.Statement := by
  intro n vs hok L hL
  unfold okSnake at hok
  cases hm : maskOf n vs with
  | none => rw [hm] at hok; simp at hok
  | some m =>
  rw [hm] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hlen, hch⟩, hhead⟩, hlast⟩, hall⟩ := hok
  obtain ⟨hlt, -, hnd, -, hmem⟩ := foldl_add n vs 0 m hm
  rw [List.all_eq_true] at hall
  set N := vs.length with hNdef
  have hb : ∀ k (hk : k < N), vs[k] < 2 ^ n := fun k hk => hlt _ (List.getElem_mem hk)
  have hin : ∀ k (hk : k < N), m.testBit vs[k] = true := fun k hk => hmem _ (List.getElem_mem hk)
  have hmid : ∀ k (hk : k < N), near n m vs[k] ≤ 2 := fun k hk => by
    simpa using hall _ (List.getElem_mem hk)
  have hfirst : near n m (vs[0]'(by omega)) ≤ 1 := by rw [← headD_eq vs (by omega)]; exact hhead
  have hlst : near n m (vs[N - 1]'(by omega)) ≤ 1 := by rw [← getLastD_eq vs (by omega)]; exact hlast
  -- Each entry is one step from the next.
  have hstep : ∀ k k' (hk : k < N) (hk' : k' < N), k' = k + 1 → ∃ t < n, vs[k] ^^^ vs[k'] = 1 <<< t := by
    intro k k' hk hk' e
    subst e
    exact (step_iff n _ _).mp (chain_step n vs hch k hk')
  -- An entry next to entry `i` in the cube gives a neighbour of entry `i` in the set.
  have nb : ∀ i k (hi : i < N) (hk : k < N) t, vs[i] ^^^ vs[k] = 1 <<< t →
      m.testBit (vs[i] ^^^ 1 <<< t) = true := by
    intro i k hi hk t hx
    have e : vs[i] ^^^ 1 <<< t = vs[k] := by
      rw [← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    rw [e]; exact hin k hk
  -- Different entries next to entry `i` differ from it in different coordinates.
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
  -- The heart: adjacency in the cube means being beside each other in the list.
  have key : ∀ i j (hi : i < N) (hj : j < N) t, t < n → vs[i] ^^^ vs[j] = 1 <<< t →
      i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj t ht hx
    by_contra hnc
    simp only [not_or] at hnc
    have hij : i ≠ j := by
      rintro rfl
      rw [Nat.xor_self] at hx
      exact one_shl_ne_zero t hx.symm
    by_cases h0 : i = 0
    · subst h0
      obtain ⟨t1, ht1, hx1⟩ := hstep 0 1 (by omega) (by omega) rfl
      have hne := dist 0 1 j (by omega) (by omega) hj t1 t hx1 hx (by omega)
      have hc := near_ge n m (vs[0]'(by omega)) {t1, t} (by
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · exact ⟨ht1, nb 0 1 (by omega) (by omega) _ hx1⟩
        · rw [Finset.mem_singleton] at hs; subst hs; exact ⟨ht, nb 0 j (by omega) hj _ hx⟩)
      rw [Finset.card_pair hne] at hc
      omega
    · obtain ⟨t0, ht0, hx0⟩ := hstep (i - 1) i (by omega) hi (by omega)
      have hx0' : vs[i] ^^^ vs[i - 1] = 1 <<< t0 := by rw [Nat.xor_comm]; exact hx0
      have hne0 := dist i (i - 1) j hi (by omega) hj t0 t hx0' hx (by omega)
      by_cases hl : i = N - 1
      · subst hl
        have hc := near_ge n m (vs[N - 1]'(by omega)) {t0, t} (by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact ⟨ht0, nb (N - 1) (N - 1 - 1) (by omega) (by omega) _ hx0'⟩
          · rw [Finset.mem_singleton] at hs; subst hs; exact ⟨ht, nb (N - 1) j (by omega) hj _ hx⟩)
        rw [Finset.card_pair hne0] at hc
        omega
      · obtain ⟨t1, ht1, hx1⟩ := hstep i (i + 1) hi (by omega) rfl
        have hne1 := dist i (i + 1) j hi (by omega) hj t1 t hx1 hx (by omega)
        have hne01 := dist i (i - 1) (i + 1) hi (by omega) (by omega) t0 t1 hx0' hx1 (by omega)
        have hc := near_ge n m vs[i] {t0, t1, t} (by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact ⟨ht0, nb i (i - 1) hi (by omega) _ hx0'⟩
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact ⟨ht1, nb i (i + 1) hi (by omega) _ hx1⟩
          · rw [Finset.mem_singleton] at hs; subst hs; exact ⟨ht, nb i j hi hj _ hx⟩)
        rw [Finset.card_eq_three.mpr ⟨t0, t1, t, hne01, hne0, hne1, rfl⟩] at hc
        have := hmid i hi
        omega
  -- The snake.
  refine ⟨N - 1, by omega, fun i => bits n (vs[i.val]'(Nat.lt_of_lt_of_le i.isLt (by omega))), ?_, ?_⟩
  · intro i j hij
    have hi : i.val < N := by omega
    have hj : j.val < N := by omega
    exact Fin.ext ((hnd.getElem_inj_iff).mp (bits_inj (hb _ hi) (hb _ hj) hij))
  · intro i j
    have hi : i.val < N := by omega
    have hj : j.val < N := by omega
    change hammingDist (bits n vs[i.val]) (bits n vs[j.val]) = 1 ↔ _
    rw [hamming (hb _ hi) (hb _ hj)]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact key _ _ hi hj t ht hx
    · rintro (e | e)
      · exact hstep _ _ hi hj e.symm
      · obtain ⟨t, ht, hx⟩ := hstep _ _ hj hi e.symm
        exact ⟨t, ht, by rw [Nat.xor_comm]; exact hx⟩
