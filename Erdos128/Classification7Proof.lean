module
public import Erdos128.Classification7

@[expose] public section

namespace Erdos128

/-- Build a `k`-bit neighbor mask from a predicate `P : Fin k → Bool`. -/
def buildMask (k : Nat) (P : Fin k → Bool) : Nat :=
  (List.finRange k).foldl (fun acc i => if P i then acc ||| (1 <<< i.val) else acc) 0

/-- Bitwise OR of disjoint powers of 2: helper for `(acc ||| (1 <<< a))` bit extraction. -/
theorem bit_test_or_shift (acc a j : Nat) :
    (((acc ||| (1 <<< a)) >>> j) &&& 1) =
    if j = a then 1 else ((acc >>> j) &&& 1) := by
  have h1 : (((acc ||| (1 <<< a)) >>> j) &&& 1) =
      (((acc >>> j) &&& 1) ||| (((1 <<< a) >>> j) &&& 1)) := by
    rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
  rw [h1]
  have h2 : (((1 <<< a) >>> j) &&& 1) = if j = a then 1 else 0 := by
    by_cases hja : j = a
    · subst hja
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.two_pow_pos j)]
      simp
    · simp only [hja, ↓reduceIte]
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
      by_cases hlt : a < j
      · have hpow : 2 ^ a < 2 ^ j := Nat.pow_lt_pow_right (by omega) hlt
        rw [Nat.div_eq_of_lt hpow]; simp
      · have hgt : j < a := by omega
        have hsub : 2 ^ a / 2 ^ j = 2 ^ (a - j) := by
          have : a = (a - j) + j := by omega
          conv => lhs; rw [this, Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
        rw [hsub]
        have hpos : 0 < a - j := by omega
        have hmod : 2 ^ (a - j) % 2 = 0 := by
          have : a - j = (a - j - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        rw [Nat.and_one_is_mod, hmod]
  rw [h2]
  by_cases hja : j = a
  · simp only [hja, ↓reduceIte]
    have hlt2 : ((acc >>> a) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    have : ((acc >>> a) &&& 1) = 0 ∨ ((acc >>> a) &&& 1) = 1 := by omega
    cases this with | inl h => rw [h]; decide | inr h => rw [h]; decide
  · simp [hja]

theorem buildMask_bit_foldl {k : Nat} (P : Fin k → Bool) (l : List (Fin k)) (acc j : Nat) :
    (((l.foldl (fun a i => if P i then a ||| (1 <<< i.val) else a) acc) >>> j) &&& 1) =
    if (∃ i ∈ l, i.val = j ∧ P i = true) then 1 else ((acc >>> j) &&& 1) := by
  induction l generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases htl : ∃ i ∈ tl, i.val = j ∧ P i = true
    · have hall : ∃ i ∈ x :: tl, i.val = j ∧ P i = true := by
        obtain ⟨i, hi, hv, hp⟩ := htl; exact ⟨i, List.Mem.tail x hi, hv, hp⟩
      simp only [htl, hall, ↓reduceIte]
    · simp only [htl, ↓reduceIte]
      cases hPx : P x
      · have hno : ¬∃ i ∈ x :: tl, i.val = j ∧ P i = true := by
          intro ⟨i, hi, hv, hp⟩
          cases hi with
          | head => simp [hPx] at hp
          | tail _ ht => exact htl ⟨i, ht, hv, hp⟩
        simp only [Bool.false_eq_true, ↓reduceIte, hno]
      · simp only [↓reduceIte]
        rw [bit_test_or_shift]
        by_cases hjx : j = x.val
        · subst hjx
          have hall : ∃ i ∈ x :: tl, i.val = x.val ∧ P i = true :=
            ⟨x, List.Mem.head tl, rfl, hPx⟩
          simp only [hall, ↓reduceIte]
        · have hno : ¬∃ i ∈ x :: tl, i.val = j ∧ P i = true := by
            intro ⟨i, hi, hv, hp⟩
            cases hi with
            | head => exact hjx hv.symm
            | tail _ ht => exact htl ⟨i, ht, hv, hp⟩
          simp only [hjx, hno, ↓reduceIte]

theorem buildMask_bit (k : Nat) (P : Fin k → Bool) (j : Nat) :
    (((buildMask k P >>> j) &&& 1) == 1) =
    if h : j < k then P ⟨j, h⟩ else false := by
  unfold buildMask
  rw [buildMask_bit_foldl]
  simp only [Nat.zero_shiftRight, Nat.zero_and]
  by_cases hj : j < k
  · simp only [hj, ↓reduceDIte]
    cases hPj : P ⟨j, hj⟩
    · have hno : ¬∃ i ∈ List.finRange k, i.val = j ∧ P i = true := by
        intro ⟨i, _, hv, hp⟩
        have hieq : i = ⟨j, hj⟩ := Fin.ext hv
        rw [hieq] at hp; simp [hPj] at hp
      simp only [hno, ↓reduceIte]; rfl
    · have hex : ∃ i ∈ List.finRange k, i.val = j ∧ P i = true :=
        ⟨⟨j, hj⟩, List.mem_finRange _, rfl, hPj⟩
      simp only [hex, ↓reduceIte]; rfl
  · simp only [hj, ↓reduceDIte]
    have hno : ¬∃ i ∈ List.finRange k, i.val = j ∧ P i = true := by
      intro ⟨i, _, hv, _⟩; omega
    simp only [hno, ↓reduceIte]; rfl

/-- Upper bound `buildMask k P < 2 ^ k`. -/
theorem buildMask_lt (k : Nat) (P : Fin k → Bool) : buildMask k P < 2 ^ k := by
  unfold buildMask
  have hgen : ∀ (l : List (Fin k)) (acc : Nat), acc < 2 ^ k →
      l.foldl (fun a i => if P i then a ||| (1 <<< i.val) else a) acc < 2 ^ k := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons x tl ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      cases P x
      · exact hacc
      · simp only [↓reduceIte]
        have hx : 1 <<< x.val < 2 ^ k := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by omega) x.isLt
        exact Nat.or_lt_two_pow hacc hx
  exact hgen (List.finRange k) 0 (Nat.two_pow_pos k)

/-- If two `Nat`s have no common 1-bit in positions `< k` and `b < 2^k`, then `a &&& b = 0`. -/
theorem nat_and_eq_zero_of_bits (a b k : Nat) (hb : b < 2 ^ k)
    (h : ∀ j < k, (((a >>> j) &&& 1) == 1) = true → (((b >>> j) &&& 1) == 1) = false) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : j < k
  · have htb : ∀ x, x.testBit j = (((x >>> j) &&& 1) == 1) := by
      intro x; simp [Nat.testBit, Nat.and_one_is_mod]
    rw [htb a, htb b]
    cases ha : (((a >>> j) &&& 1) == 1)
    · simp
    · rw [h j hj ha]; simp
  · have hbj : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hbj, Bool.and_false]

/-- Helper for `extendRows` row lookup. -/
theorem rowAt_extendRows (n : Nat) (rows : List Nat) (mask : Nat) (hlen : rows.length = n) (i : Nat) :
    rowAt (extendRows n rows mask) i =
    if i < n then
      if ((mask >>> i) &&& 1) == 1 then rowAt rows i ||| (1 <<< n) else rowAt rows i
    else if i = n then mask else 0 := by
  unfold extendRows rowAt
  have hgo : ∀ (start : Nat) (rs : List Nat) (idx : Nat),
      (extendRows.go n mask start rs).getD idx 0 =
      if idx < rs.length then
        if ((mask >>> (start + idx)) &&& 1) == 1 then rs.getD idx 0 ||| (1 <<< n) else rs.getD idx 0
      else if idx = rs.length then mask else 0 := by
    intro start rs
    induction rs generalizing start with
    | nil =>
      intro idx
      simp only [extendRows.go, List.length_nil]
      cases idx with
      | zero => simp
      | succ idx' => simp
    | cons r rest ih =>
      intro idx
      simp only [extendRows.go, List.length_cons]
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero, Nat.zero_lt_succ, ↓reduceIte]
      | succ idx' =>
        simp only [List.getD_cons_succ]
        rw [ih (start + 1) idx']
        have h1 : start + 1 + idx' = start + (idx' + 1) := by omega
        rw [h1]
        by_cases hlt : idx' < rest.length
        · have hlt2 : idx' + 1 < rest.length + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬(idx' + 1 < rest.length + 1) := by omega
          by_cases heq : idx' = rest.length
          · simp [heq]
          · simp [hlt, hlt2, heq]
  rw [hgo 0 rows i, hlen]
  simp only [Nat.zero_add]

/-- Every canonical row list `canonRows_k mIdx` has length `k` and entries `< 2^k`. -/
def rowsValid (k : Nat) (rows : List Nat) : Bool :=
  rows.length == k && (List.range k).all fun i => rowAt rows i < 2 ^ k

theorem canonRows1_valid (i : Nat) (hi : i < 1) : rowsValid 1 (canonRows1 i) = true := by
  have : i = 0 := by omega
  subst this
  decide
theorem canonRows2_valid (i : Nat) (hi : i < 2) : rowsValid 2 (canonRows2 i) = true := by
  have h : (List.range 2).all (fun k => rowsValid 2 (canonRows2 k)) = true := by decide
  rw [List.all_eq_true] at h; exact h i (List.mem_range.mpr hi)
theorem canonRows3_valid (i : Nat) (hi : i < 3) : rowsValid 3 (canonRows3 i) = true := by
  have h : (List.range 3).all (fun k => rowsValid 3 (canonRows3 k)) = true := by decide
  rw [List.all_eq_true] at h; exact h i (List.mem_range.mpr hi)
theorem canonRows4_valid (i : Nat) (hi : i < 7) : rowsValid 4 (canonRows4 i) = true := by
  have h : (List.range 7).all (fun k => rowsValid 4 (canonRows4 k)) = true := by decide
  rw [List.all_eq_true] at h; exact h i (List.mem_range.mpr hi)
theorem canonRows5_valid (i : Nat) (hi : i < 14) : rowsValid 5 (canonRows5 i) = true := by
  have h : (List.range 14).all (fun k => rowsValid 5 (canonRows5 k)) = true := by decide
  rw [List.all_eq_true] at h; exact h i (List.mem_range.mpr hi)
theorem canonRows6_valid (i : Nat) (hi : i < 38) : rowsValid 6 (canonRows6 i) = true := by
  have h : (List.range 38).all (fun k => rowsValid 6 (canonRows6 k)) = true := by decide
  rw [List.all_eq_true] at h; exact h i (List.mem_range.mpr hi)

/-- Generic one-step inductive extension of a triangle-free graph isomorphism from `k` to `k + 1` vertices! -/
theorem extend_iso_step
    (adj : Fin 7 → Fin 7 → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (k : Nat) (hk : k < 7)
    (rows : List Nat) (hval : rowsValid k rows = true)
    (φ : Fin k → Fin 7)
    (hφ_lt : ∀ i : Fin k, (φ i).val < k)
    (hφ_inj : ∀ i j : Fin k, φ i = φ j → i = j)
    (hφ_adj : ∀ i j : Fin k, adj (φ i) (φ j) = hasEdgeRows rows i.val j.val)
    (transFn : Nat → Nat × Nat) (nxtRowsFn : Nat → List Nat) (nxtCount : Nat)
    (hchk : ∀ mask : Nat, mask < 2 ^ k → isIndepMask k rows mask = true →
      let (nxtIdx, packed) := transFn mask
      nxtIdx < nxtCount ∧
      checkIsoPerm (k + 1) (extendRows k rows mask) (nxtRowsFn nxtIdx) (unpackPerm (k + 1) packed) = true) :
    ∃ nxtIdx : Nat, nxtIdx < nxtCount ∧ ∃ ψ : Fin (k + 1) → Fin 7,
      (∀ i : Fin (k + 1), (ψ i).val < k + 1) ∧
      (∀ i j : Fin (k + 1), ψ i = ψ j → i = j) ∧
      (∀ i j : Fin (k + 1), adj (ψ i) (ψ j) = hasEdgeRows (nxtRowsFn nxtIdx) i.val j.val) := by
  unfold rowsValid at hval
  simp only [Bool.and_eq_true, beq_iff_eq] at hval
  obtain ⟨hlen, hrow_all⟩ := hval
  rw [List.all_eq_true] at hrow_all
  have hrow_lt : ∀ i < k, rowAt rows i < 2 ^ k := fun i hi =>
    of_decide_eq_true (hrow_all i (List.mem_range.mpr hi))
  let P : Fin k → Bool := fun i => adj ⟨k, hk⟩ (φ i)
  let mask : Nat := buildMask k P
  have hmask_lt : mask < 2 ^ k := buildMask_lt k P
  have hmask_bit : ∀ j : Nat, (((mask >>> j) &&& 1) == 1) = if h : j < k then P ⟨j, h⟩ else false :=
    buildMask_bit k P
  have hindep : isIndepMask k rows mask = true := by
    unfold isIndepMask
    rw [List.all_eq_true]
    intro i hi
    have hi_lt : i < k := List.mem_range.mp hi
    cases hmi : (((mask >>> i) &&& 1) == 1)
    · simp
    · simp only [↓reduceIte, beq_iff_eq]
      apply nat_and_eq_zero_of_bits (rowAt rows i) mask k hmask_lt
      intro j hj hrij
      have hadj_ij : adj (φ ⟨i, hi_lt⟩) (φ ⟨j, hj⟩) = true := by
        rw [hφ_adj ⟨i, hi_lt⟩ ⟨j, hj⟩]; exact hrij
      have hadj_ki : adj ⟨k, hk⟩ (φ ⟨i, hi_lt⟩) = true := by
        have hb := hmask_bit i
        simp only [hi_lt, ↓reduceDIte] at hb
        dsimp only [P] at hb
        rw [← hb]; exact hmi
      have hadj_kj : adj ⟨k, hk⟩ (φ ⟨j, hj⟩) = false :=
        h_tf ⟨k, hk⟩ (φ ⟨i, hi_lt⟩) (φ ⟨j, hj⟩) hadj_ki hadj_ij
      have hbj := hmask_bit j
      simp only [hj, ↓reduceDIte] at hbj
      dsimp only [P] at hbj
      rw [hbj]; exact hadj_kj
  have ⟨hnxt_lt, hiso⟩ := hchk mask hmask_lt hindep
  let nxtIdx := (transFn mask).1
  let packed := (transFn mask).2
  let perm := unpackPerm (k + 1) packed
  let nxtRows := nxtRowsFn nxtIdx
  unfold checkIsoPerm at hiso
  simp only [Bool.and_eq_true] at hiso
  obtain ⟨⟨⟨_, hperm_lt⟩, hperm_inj⟩, hperm_adj⟩ := hiso
  rw [List.all_eq_true] at hperm_lt hperm_inj hperm_adj
  let φ_ext : Fin (k + 1) → Fin 7 := fun i =>
    if h : i.val < k then φ ⟨i.val, h⟩ else ⟨k, hk⟩
  have hφe_lt : ∀ i : Fin (k + 1), (φ_ext i).val < k + 1 := by
    intro i; dsimp only [φ_ext]
    split
    · have := hφ_lt ⟨i.val, by assumption⟩; omega
    · simp
  have hφe_inj : ∀ i j : Fin (k + 1), φ_ext i = φ_ext j → i = j := by
    intro i j hij
    dsimp only [φ_ext] at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte] at hij
      have hfe := hφ_inj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      exact Fin.ext (congrArg (fun (z : Fin k) => z.val) hfe)
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h1 := hφ_lt ⟨i.val, hi⟩
      have h2 := congrArg Fin.val hij
      simp at h2; omega
    · simp only [hi, hj, ↓reduceDIte] at hij
      have h1 := hφ_lt ⟨j.val, hj⟩
      have h2 := congrArg Fin.val hij
      simp at h2; omega
    · exact Fin.ext (by omega)
  have hφe_adj : ∀ i j : Fin (k + 1),
      adj (φ_ext i) (φ_ext j) = hasEdgeRows (extendRows k rows mask) i.val j.val := by
    intro i j
    unfold hasEdgeRows
    rw [rowAt_extendRows k rows mask hlen i.val]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [φ_ext, hi, hj, ↓reduceDIte, ↓reduceIte]
      rw [hφ_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩]
      unfold hasEdgeRows
      cases (((mask >>> i.val) &&& 1) == 1)
      · simp
      · simp only [↓reduceIte]
        rw [bit_test_or_shift]
        have hjk : j.val ≠ k := by omega
        simp [hjk]
    · have hjk : j.val = k := by omega
      simp only [φ_ext, hi, hjk, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [h_symm]
      have hmi := hmask_bit i.val
      simp only [hi, ↓reduceDIte] at hmi
      dsimp only [P] at hmi
      cases hbit : (((mask >>> i.val) &&& 1) == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hdiv0 : rowAt rows i.val >>> k = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (hrow_lt i.val hi)
        rw [hdiv0]
        simp only [Nat.zero_and]
        rw [← hmi]; exact hbit
      · simp only [↓reduceIte]
        rw [bit_test_or_shift]
        simp only [↓reduceIte, beq_self_eq_true]
        rw [← hmi]; exact hbit
    · have hik : i.val = k := by omega
      simp only [φ_ext, hj, hik, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      have hmj := hmask_bit j.val
      simp only [hj, ↓reduceDIte] at hmj
      dsimp only [P] at hmj
      exact hmj.symm
    · have hik : i.val = k := by omega
      have hjk : j.val = k := by omega
      simp only [φ_ext, hik, hjk, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, h_irrefl]
      have hmk := hmask_bit k
      simp only [Nat.lt_irrefl, ↓reduceDIte] at hmk
      exact hmk.symm
  have hpi_lt : ∀ i : Fin (k + 1), perm.getD i.val (k + 1) < k + 1 := fun i =>
    of_decide_eq_true (hperm_lt i.val (List.mem_range.mpr i.isLt))
  have hpi_eq : ∀ i : Fin (k + 1), perm.getD i.val 0 = perm.getD i.val (k + 1) := by
    intro i
    have hlt := hpi_lt i
    unfold List.getD at hlt ⊢
    cases hget : perm[i.val]? with
    | none => rw [hget] at hlt; simp at hlt
    | some v => rfl
  let ψ : Fin (k + 1) → Fin 7 := fun i => φ_ext ⟨perm.getD i.val (k + 1), hpi_lt i⟩
  refine ⟨nxtIdx, hnxt_lt, ψ, ?_, ?_, ?_⟩
  · intro i; exact hφe_lt _
  · intro i j hij
    have h1 := hφe_inj _ _ hij
    have hval : perm.getD i.val (k + 1) = perm.getD j.val (k + 1) := congrArg Fin.val h1
    have hinj_ij := hperm_inj i.val (List.mem_range.mpr i.isLt)
    rw [List.all_eq_true] at hinj_ij
    have hres := hinj_ij j.val (List.mem_range.mpr j.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hres
    cases hres with
    | inl heq => exact Fin.ext heq
    | inr hne => exact absurd hval hne
  · intro i j
    dsimp only [ψ]
    rw [hφe_adj]
    have hadj_i := hperm_adj i.val (List.mem_range.mpr i.isLt)
    rw [List.all_eq_true] at hadj_i
    have hres := hadj_i j.val (List.mem_range.mpr j.isLt)
    simp only [beq_iff_eq] at hres
    dsimp only [Fin.val]
    rw [← hpi_eq i, ← hpi_eq j]
    exact hres

/-- Elementary pigeonhole: if `l1` is `Nodup` and every element of `l1` lies in `l2`, then `l1.length ≤ l2.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a tl ih =>
    intro l2 hnd hsub
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.Mem.head tl)
    have hsub_tl : ∀ z ∈ tl, z ∈ l2.erase a := by
      intro z hz
      have hne : z ≠ a := fun h => by subst h; exact hnd.1 hz
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.Mem.tail a hz))
    have hle := ih (l2.erase a) hnd.2 hsub_tl
    have hlen_er : (l2.erase a).length + 1 = l2.length := by
      have := List.length_erase_of_mem ha
      have hpos : 0 < l2.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

/-- Any injective function `π : Fin n → Fin n` is surjective (elementary pigeonhole on `List.finRange n`). -/
theorem surj_of_inj_fin {n : Nat} (π : Fin n → Fin n) (hinj : ∀ x y, π x = π y → x = y) :
    ∀ y : Fin n, ∃ x : Fin n, π x = y := by
  intro y
  have hnd : ((List.finRange n).map π).Nodup := by
    have hgen : ∀ l : List (Fin n), l.Nodup → (l.map π).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hnd
        simp only [List.map_cons, List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih hnd.2⟩
        intro hm
        obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hm
        have := hinj x a hfx; subst this; exact hnd.1 hx
    exact hgen (List.finRange n) (List.nodup_finRange n)
  apply Classical.byContradiction
  intro hnot
  have hy_notin : y ∉ (List.finRange n).map π := by
    intro hm
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
    exact hnot ⟨x, hx⟩
  have hnd2 : (y :: (List.finRange n).map π).Nodup := List.nodup_cons.mpr ⟨hy_notin, hnd⟩
  have hsub : ∀ z ∈ (y :: (List.finRange n).map π), z ∈ List.finRange n := fun z _ => List.mem_finRange z
  have hlen : (y :: (List.finRange n).map π).length ≤ (List.finRange n).length :=
    nodup_length_le_of_subset _ _ hnd2 hsub
  simp only [List.length_cons, List.length_map, List.length_finRange] at hlen
  omega

/-- **Complete Inductive Classification Theorem (`exists_iso_canon7`):**
    EVERY triangle-free simple graph on `Fin 7` is isomorphic to `maskAdj (canonRows7 idx)`
    for some `idx : Fin 107`! (Zero `sorry`, pure kernel `decide`!) -/
theorem exists_iso_canon7
    (adj : Fin 7 → Fin 7 → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false) :
    ∃ idx : Fin 107, ∃ π : Fin 7 → Fin 7,
      (∀ x y, π x = π y → x = y) ∧
      (∀ y, ∃ x, π x = y) ∧
      (∀ i j : Fin 7, adj (π i) (π j) = maskAdj (canonRows7 idx.val) i j) := by
  -- Level 1 (k = 1)
  have h1 : ∃ i1 < 1, ∃ φ1 : Fin 1 → Fin 7,
      (∀ i, (φ1 i).val < 1) ∧ (∀ i j, φ1 i = φ1 j → i = j) ∧
      (∀ i j, adj (φ1 i) (φ1 j) = hasEdgeRows (canonRows1 i1) i.val j.val) := by
    refine ⟨0, by omega, fun _ => ⟨0, by omega⟩, fun _ => by simp, fun i j _ => Fin.ext (by omega), ?_⟩
    intro i j
    rw [h_irrefl]; unfold hasEdgeRows rowAt; simp [canonRows1]
  -- Level 1 -> 2
  obtain ⟨i1, hi1, φ1, h1_lt, h1_inj, h1_adj⟩ := h1
  have h2 := extend_iso_step adj h_irrefl h_symm h_tf 1 (by omega)
    (canonRows1 i1) (canonRows1_valid i1 hi1) φ1 h1_lt h1_inj h1_adj
    (trans1 i1) canonRows2 2 (by
      intro mask hm hind
      have hc := checkLevel1_all i1 hi1
      unfold checkLevel1One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  -- Level 2 -> 3
  obtain ⟨i2, hi2, φ2, h2_lt, h2_inj, h2_adj⟩ := h2
  have h3 := extend_iso_step adj h_irrefl h_symm h_tf 2 (by omega)
    (canonRows2 i2) (canonRows2_valid i2 hi2) φ2 h2_lt h2_inj h2_adj
    (trans2 i2) canonRows3 3 (by
      intro mask hm hind
      have hc := checkLevel2_all i2 hi2
      unfold checkLevel2One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  -- Level 3 -> 4
  obtain ⟨i3, hi3, φ3, h3_lt, h3_inj, h3_adj⟩ := h3
  have h4 := extend_iso_step adj h_irrefl h_symm h_tf 3 (by omega)
    (canonRows3 i3) (canonRows3_valid i3 hi3) φ3 h3_lt h3_inj h3_adj
    (trans3 i3) canonRows4 7 (by
      intro mask hm hind
      have hc := checkLevel3_all i3 hi3
      unfold checkLevel3One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  -- Level 4 -> 5
  obtain ⟨i4, hi4, φ4, h4_lt, h4_inj, h4_adj⟩ := h4
  have h5 := extend_iso_step adj h_irrefl h_symm h_tf 4 (by omega)
    (canonRows4 i4) (canonRows4_valid i4 hi4) φ4 h4_lt h4_inj h4_adj
    (trans4 i4) canonRows5 14 (by
      intro mask hm hind
      have hc := checkLevel4_all i4 hi4
      unfold checkLevel4One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  -- Level 5 -> 6
  obtain ⟨i5, hi5, φ5, h5_lt, h5_inj, h5_adj⟩ := h5
  have h6 := extend_iso_step adj h_irrefl h_symm h_tf 5 (by omega)
    (canonRows5 i5) (canonRows5_valid i5 hi5) φ5 h5_lt h5_inj h5_adj
    (trans5 i5) canonRows6 38 (by
      intro mask hm hind
      have hc := checkLevel5_all i5 hi5
      unfold checkLevel5One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  -- Level 6 -> 7
  obtain ⟨i6, hi6, φ6, h6_lt, h6_inj, h6_adj⟩ := h6
  have h7 := extend_iso_step adj h_irrefl h_symm h_tf 6 (by omega)
    (canonRows6 i6) (canonRows6_valid i6 hi6) φ6 h6_lt h6_inj h6_adj
    (trans6 i6) canonRows7 107 (by
      intro mask hm hind
      have hc := checkLevel6_all i6 hi6
      unfold checkLevel6One at hc; rw [List.all_eq_true] at hc
      have hres := hc mask (List.mem_range.mpr hm)
      simp only [hind, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hres
      exact hres)
  obtain ⟨i7, hi7, π, _, hπ_inj, hπ_adj⟩ := h7
  exact ⟨⟨i7, hi7⟩, π, hπ_inj, surj_of_inj_fin π hπ_inj, hπ_adj⟩

end Erdos128
