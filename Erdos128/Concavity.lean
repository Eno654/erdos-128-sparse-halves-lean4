module
public import Erdos128.Basic

@[expose] public section

namespace Erdos128

/-- Weighted quadratic form `∑_{u, v} (if adj u v then w u * w v else 0)` over `Int`. -/
def quadForm {n : Nat} (adj : Fin n → Fin n → Bool) (w : Fin n → Int) : Int :=
  sumFin (fun u => sumFin (fun v => if adj u v then w u * w v else 0))

/-- Weighted degree `∑_v (if adj u v then w v else 0)` over `Int`. -/
def wDeg {n : Nat} (adj : Fin n → Fin n → Bool) (w : Fin n → Int) (u : Fin n) : Int :=
  sumFin (fun v => if adj u v then w v else 0)

/-- Number of strictly interior coordinates `0 < w v < D`. -/
def interiorCount {n : Nat} (D : Nat) (w : Fin n → Nat) : Nat :=
  (List.finRange n).countP (fun v => decide (0 < w v ∧ w v < D))

/-- Helper: if `l` has `0` elements satisfying `p`, then no element of `l` satisfies `p`. -/
theorem countP_eq_zero_iff {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = 0 ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih]
      constructor
      · intro h x hx; cases hx with | inl he => subst he; exact hpa | inr ht => exact h x ht
      · intro h x hx; exact h x (Or.inr hx)
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h; have := h a (Or.inl rfl); simp [hpa] at this

/-- Helper: if `w u` is strictly between `0` and `D` and `∑ w` is divisible by `D`,
    then there exists `v ≠ u` also strictly between `0` and `D`. -/
theorem exists_second_interior {n : Nat} (D : Nat) (_hD : 0 < D) (k : Nat)
    (w : Fin n → Nat) (hbnd : ∀ x, w x ≤ D) (hsum : sumFinNat w = k * D)
    (u : Fin n) (hu0 : 0 < w u) (huD : w u < D) :
    ∃ v : Fin n, v ≠ u ∧ 0 < w v ∧ w v < D := by
  apply Classical.byContradiction
  intro hnone
  -- Every x ≠ u satisfies w x = 0 ∨ w x = D, so D ∣ w x!
  have hall : ∀ x : Fin n, x ≠ u → w x % D = 0 := by
    intro x hxu
    have hle := hbnd x
    by_cases hx0 : w x = 0
    · simp [hx0]
    · by_cases hxD : w x = D
      · simp [hxD]
      · exfalso
        apply hnone
        exact ⟨x, hxu, by omega, by omega⟩
  -- Therefore ∑ w ≡ w u (mod D), contradicting ∑ w = k * D and 0 < w u < D!
  have hmod : ∀ l : List (Fin n), l.Nodup →
      (l.foldl (fun acc x => acc + w x) 0) % D = if u ∈ l then w u % D else 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_nat t w (w a)]
      have hnd_t := (List.nodup_cons.mp hnd).2
      have hnot := (List.nodup_cons.mp hnd).1
      rw [Nat.add_mod, ih hnd_t]
      by_cases hau : a = u
      · subst hau
        have : a ∉ t := hnot
        simp [this]
      · have hwa := hall a hau
        have hua : u ≠ a := fun h => hau h.symm
        simp only [hwa, Nat.zero_add, List.mem_cons, hua, false_or]
        split <;> simp
  have hfull := hmod (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ↓reduceIte] at hfull
  change (sumFinNat w) % D = w u % D at hfull
  rw [hsum, Nat.mul_mod_left] at hfull
  rw [Nat.mod_eq_of_lt huD] at hfull
  omega

/-- Key algebraic identity: shifting `w u ↦ w u + t` and `w v ↦ w v - t` (`u ≠ v`)
    changes `quadForm adj w` by `2 * t * (wDeg adj w u - wDeg adj w v) - 2 * (if adj u v then 1 else 0) * t * t`. -/
theorem quadForm_shift {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (w : Fin n → Int) (u v : Fin n) (huv : u ≠ v) (t : Int) :
    let w' : Fin n → Int := fun x => w x + (if x = u then t else 0) - (if x = v then t else 0)
    quadForm adj w' =
      quadForm adj w
      + 2 * t * (wDeg adj w u - wDeg adj w v)
      - 2 * (if adj u v then (1 : Int) else 0) * t * t := by
  intro w'
  let δ : Fin n → Int := fun x => (if x = u then t else 0) - (if x = v then t else 0)
  have hw' : ∀ x, w' x = w x + δ x := fun x => by dsimp only [w', δ]; omega
  -- Expand quadForm adj w' = quadForm adj w + ∑_{x,y} adj x y * (w x * δ y + δ x * w y + δ x * δ y)
  have hexp : quadForm adj w' =
      quadForm adj w
      + sumFin (fun x => sumFin (fun y => if adj x y then w x * δ y else 0))
      + sumFin (fun x => sumFin (fun y => if adj x y then δ x * w y else 0))
      + sumFin (fun x => sumFin (fun y => if adj x y then δ x * δ y else 0)) := by
    unfold quadForm
    have hinner : ∀ x,
        sumFin (fun y => if adj x y then w' x * w' y else 0) =
        sumFin (fun y => if adj x y then w x * w y else 0)
        + sumFin (fun y => if adj x y then w x * δ y else 0)
        + sumFin (fun y => if adj x y then δ x * w y else 0)
        + sumFin (fun y => if adj x y then δ x * δ y else 0) := by
      intro x
      rw [← sumFin_add, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro y
      cases adj x y
      · simp
      · simp only [↓reduceIte, hw']
        -- (a + b)*(c + d) = a*c + a*d + b*c + b*d
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        omega
    rw [sumFin_congr _ _ hinner, sumFin_add, sumFin_add, sumFin_add]
  -- Evaluate Term 2: ∑_{x,y} adj x y * (δ x * w y) = t * (wDeg u - wDeg v)
  have hT2 : sumFin (fun x => sumFin (fun y => if adj x y then δ x * w y else 0)) =
      t * (wDeg adj w u - wDeg adj w v) := by
    have hx : ∀ x, sumFin (fun y => if adj x y then δ x * w y else 0) =
        δ x * wDeg adj w x := by
      intro x
      unfold wDeg
      rw [← sumFin_mul_left]
      apply sumFin_congr
      intro y
      cases adj x y <;> simp
    rw [sumFin_congr _ _ hx]
    have hsplit : ∀ x, δ x * wDeg adj w x =
        (if x = u then t * wDeg adj w u else 0) - (if x = v then t * wDeg adj w v else 0) := by
      intro x
      dsimp only [δ]
      by_cases hxu : x = u
      · subst hxu
        have hvu : x ≠ v := huv
        simp [hvu]
      · by_cases hxv : x = v
        · subst hxv; simp [hxu, Int.neg_mul]
        · simp [hxu, hxv]
    rw [sumFin_congr _ _ hsplit, sumFin_sub, sumFin_ite_eq, sumFin_ite_eq, Int.mul_sub]
  -- Evaluate Term 1: by symmetry of adj, equals Term 2!
  have hT1 : sumFin (fun x => sumFin (fun y => if adj x y then w x * δ y else 0)) =
      t * (wDeg adj w u - wDeg adj w v) := by
    rw [sumFin_swap]
    have hEq : sumFin (fun y => sumFin (fun x => if adj x y then w x * δ y else 0)) =
        sumFin (fun y => sumFin (fun x => if adj y x then δ y * w x else 0)) := by
      apply sumFin_congr; intro y
      apply sumFin_congr; intro x
      rw [h_symm x y, Int.mul_comm]
    rw [hEq, hT2]
  -- Evaluate Term 3: ∑_{x,y} adj x y * (δ x * δ y) = -2 * adj u v * t * t
  have hT3 : sumFin (fun x => sumFin (fun y => if adj x y then δ x * δ y else 0)) =
      -(2 * (if adj u v then (1 : Int) else 0) * t * t) := by
    have hinner : ∀ x, sumFin (fun y => if adj x y then δ x * δ y else 0) =
        δ x * ((if adj x u then t else 0) - (if adj x v then t else 0)) := by
      intro x
      have hf : ∀ y, (if adj x y then δ x * δ y else 0) =
          (if y = u then (if adj x u then δ x * t else 0) else 0) -
          (if y = v then (if adj x v then δ x * t else 0) else 0) := by
        intro y
        dsimp only [δ]
        by_cases hyu : y = u
        · subst hyu
          have hvu : y ≠ v := huv
          simp only [↓reduceIte, hvu, Int.sub_zero]
        · by_cases hyv : y = v
          · subst hyv
            simp only [hyu, ↓reduceIte, Int.zero_sub, Int.mul_neg]
            cases adj x y <;> simp
          · simp [hyu, hyv]
      rw [sumFin_congr _ _ hf, sumFin_sub, sumFin_ite_eq, sumFin_ite_eq]
      cases adj x u <;> cases adj x v <;> simp [Int.mul_neg]
    rw [sumFin_congr _ _ hinner]
    have houter : ∀ x, δ x * ((if adj x u then t else 0) - (if adj x v then t else 0)) =
        (if x = u then t * ((if adj u u then t else 0) - (if adj u v then t else 0)) else 0) -
        (if x = v then t * ((if adj v u then t else 0) - (if adj v v then t else 0)) else 0) := by
      intro x
      dsimp only [δ]
      by_cases hxu : x = u
      · subst hxu; simp [huv]
      · by_cases hxv : x = v
        · subst hxv; simp [hxu, Int.neg_mul]
        · simp [hxu, hxv]
    rw [sumFin_congr _ _ houter, sumFin_sub, sumFin_ite_eq, sumFin_ite_eq]
    rw [h_irrefl u, h_irrefl v, h_symm v u]
    cases adj u v
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_sub, Int.sub_zero, Int.mul_neg, Int.mul_one]
      have h2t : 2 * t * t = t * t + t * t := by rw [Int.two_mul, Int.add_mul]
      rw [h2t]; omega
  rw [hexp, hT1, hT2, hT3]
  have h2m : 2 * t * (wDeg adj w u - wDeg adj w v) =
      t * (wDeg adj w u - wDeg adj w v) + t * (wDeg adj w u - wDeg adj w v) := by
    rw [Int.two_mul, Int.add_mul]
  rw [h2m]; omega

/-- Strict decrease of `interiorCount` when shifting `(u, v)` until one hits `0` or `D`. -/
theorem interiorCount_shift_lt {n : Nat} (D : Nat) (w : Fin n → Nat)
    (_hbnd : ∀ x, w x ≤ D) (u v : Fin n) (huv : u ≠ v)
    (hu0 : 0 < w u) (huD : w u < D) (hv0 : 0 < w v) (hvD : w v < D) :
    let t := min (D - w u) (w v)
    let w' : Fin n → Nat := fun x => if x = u then w u + t else if x = v then w v - t else w x
    interiorCount D w' < interiorCount D w := by
  intro t w'
  unfold interiorCount
  have ht_pos : 0 < t := by omega
  have hhit : (w' u = D) ∨ (w' v = 0) := by
    dsimp only [w', t]
    by_cases h : D - w u ≤ w v
    · left; simp [Nat.min_eq_left h]; omega
    · right; simp [Nat.min_eq_right (by omega : w v ≤ D - w u), huv.symm]
  have hle_pt : ∀ x : Fin n,
      (if decide (0 < w' x ∧ w' x < D) then (1 : Nat) else 0) ≤
      (if decide (0 < w x ∧ w x < D) then 1 else 0) := by
    intro x
    by_cases hxu : x = u
    · subst hxu; simp [hu0, huD]; split <;> omega
    · by_cases hxv : x = v
      · subst hxv; simp [hv0, hvD]; split <;> omega
      · have hwx : w' x = w x := by simp [w', hxu, hxv]
        rw [hwx]; exact Nat.le_refl _
  -- Find the vertex z ∈ {u, v} where indicator strictly drops from 1 to 0!
  obtain ⟨z, hz_old, hz_new⟩ : ∃ z : Fin n,
      decide (0 < w z ∧ w z < D) = true ∧ decide (0 < w' z ∧ w' z < D) = false := by
    cases hhit with
    | inl h =>
      refine ⟨u, by simp [hu0, huD], ?_⟩
      simp [h]
    | inr h =>
      refine ⟨v, by simp [hv0, hvD], ?_⟩
      simp [h]
  -- Count over List.finRange n
  rw [countP_eq_foldl_nat, countP_eq_foldl_nat]
  have hgen : ∀ l : List (Fin n), l.Nodup →
      l.foldl (fun acc x => acc + if decide (0 < w' x ∧ w' x < D) then 1 else 0) 0 + (if z ∈ l then 1 else 0) ≤
      l.foldl (fun acc x => acc + if decide (0 < w x ∧ w x < D) then 1 else 0) 0 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_nat tl (fun x => if decide (0 < w' x ∧ w' x < D) then 1 else 0)]
      rw [foldl_add_nat tl (fun x => if decide (0 < w x ∧ w x < D) then 1 else 0)]
      have hnd_tl := (List.nodup_cons.mp hnd).2
      have hnot := (List.nodup_cons.mp hnd).1
      have iht := ih hnd_tl
      by_cases haz : a = z
      · subst haz
        have : a ∉ tl := hnot
        simp only [List.mem_cons, true_or, ↓reduceIte, this, Nat.add_zero] at iht ⊢
        rw [hz_old, hz_new]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hza : z ≠ a := fun h => haz h.symm
        have hpt := hle_pt a
        simp only [List.mem_cons, hza, false_or]
        omega
  have hfin := hgen (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  omega

/-- Main Integer Concavity Rounding Theorem (integral-sum form):
    Given `w : Fin n → Nat` with `∀ x, w x ≤ D` and `∑ w = k * D` (`D > 0`),
    there exists a subset `S : Fin n → Bool` of size `k` with `D^2 * ordEdgesSub adj S ≤ quadForm adj w`. -/
theorem concavity_round_exact {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (D k : Nat) (hD : 0 < D) :
    ∀ (m : Nat) (w : Fin n → Nat),
      interiorCount D w ≤ m →
      (∀ x, w x ≤ D) →
      sumFinNat w = k * D →
      ∃ S : Fin n → Bool,
        (List.finRange n).countP (fun v => S v) = k ∧
        ((D : Int) * (D : Int)) * (ordEdgesSub adj S : Int) ≤ quadForm adj (fun x => (w x : Int)) := by
  intro m
  induction m with
  | zero =>
    intro w hm hbnd hsum
    have h0 : interiorCount D w = 0 := by omega
    have hzero := (countP_eq_zero_iff (List.finRange n) _).mp h0
    have hbin : ∀ x : Fin n, w x = 0 ∨ w x = D := by
      intro x
      have hx := hzero x (List.mem_finRange x)
      have hle := hbnd x
      simp only [decide_eq_false_iff_not] at hx
      omega
    let S : Fin n → Bool := fun x => decide (w x = D)
    refine ⟨S, ?_, ?_⟩
    · -- countP S = k
      have hcnt : (List.finRange n).countP S * D = sumFinNat w := by
        rw [countP_eq_foldl_nat]
        unfold sumFinNat
        have hmul : ∀ l : List (Fin n),
            l.foldl (fun acc x => acc + if S x then 1 else 0) 0 * D =
            l.foldl (fun acc x => acc + (if S x then 1 else 0) * D) 0 := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.foldl_cons, Nat.zero_add]
            rw [foldl_add_nat t (fun x => if S x then 1 else 0)]
            rw [foldl_add_nat t (fun x => (if S x then 1 else 0) * D)]
            rw [Nat.add_mul, ih]
        rw [hmul]
        apply foldl_sum_congr_nat
        intro x _
        cases hbin x with
        | inl h =>
          have h0D : (0 : Nat) ≠ D := by omega
          simp [S, h, h0D]
        | inr h =>
          simp [S, h]
      rw [hsum] at hcnt
      exact Nat.eq_of_mul_eq_mul_right hD hcnt
    · -- D^2 * ordEdgesSub adj S = quadForm adj w
      rw [ordEdgesSub_eq_sumFinNat]
      have hEq : ((D : Int) * (D : Int)) * (sumFinNat (fun u => sumFinNat (fun v => if S u && S v && adj u v then 1 else 0)) : Int) =
          quadForm adj (fun x => (w x : Int)) := by
        rw [sumFin_natCast, ← sumFin_mul_left]
        unfold quadForm
        apply sumFin_congr
        intro u
        rw [sumFin_natCast, ← sumFin_mul_left]
        apply sumFin_congr
        intro v
        have h0D : (0 : Nat) ≠ D := by omega
        cases hbin u with
        | inl hu =>
          cases adj u v <;> simp [S, hu, h0D]
        | inr hu =>
          cases hbin v with
          | inl hv =>
            cases adj u v <;> simp [S, hu, hv, h0D]
          | inr hv =>
            cases adj u v <;> simp [S, hu, hv]
      omega
  | succ m ih =>
    intro w hm hbnd hsum
    by_cases h0 : interiorCount D w = 0
    · exact ih w (by omega) hbnd hsum
    · -- There is at least one interior vertex u!
      have hex1 : ∃ u : Fin n, 0 < w u ∧ w u < D := by
        apply Classical.byContradiction
        intro hall
        apply h0
        rw [interiorCount, countP_eq_zero_iff]
        intro x _
        simp only [decide_eq_false_iff_not]
        intro h
        exact hall ⟨x, h⟩
      obtain ⟨u0, hu0_pos, hu0_lt⟩ := hex1
      obtain ⟨v0, hv0_ne, hv0_pos, hv0_lt⟩ :=
        exists_second_interior D hD k w hbnd hsum u0 hu0_pos hu0_lt
      -- Pick (u, v) among {(u0, v0), (v0, u0)} with wDeg u ≤ wDeg v!
      let wi : Fin n → Int := fun x => (w x : Int)
      obtain ⟨u, v, huv, hu_pos, hu_lt, hv_pos, hv_lt, hdeg⟩ :
          ∃ u v : Fin n, u ≠ v ∧ 0 < w u ∧ w u < D ∧ 0 < w v ∧ w v < D ∧
            wDeg adj wi u ≤ wDeg adj wi v := by
        by_cases hle : wDeg adj wi u0 ≤ wDeg adj wi v0
        · exact ⟨u0, v0, hv0_ne.symm, hu0_pos, hu0_lt, hv0_pos, hv0_lt, hle⟩
        · exact ⟨v0, u0, hv0_ne, hv0_pos, hv0_lt, hu0_pos, hu0_lt, by omega⟩
      let t : Nat := min (D - w u) (w v)
      let w' : Fin n → Nat := fun x => if x = u then w u + t else if x = v then w v - t else w x
      have hint_lt : interiorCount D w' < interiorCount D w :=
        interiorCount_shift_lt D w hbnd u v huv hu_pos hu_lt hv_pos hv_lt
      have hbnd' : ∀ x, w' x ≤ D := by
        intro x
        dsimp only [w', t]
        by_cases hxu : x = u
        · subst hxu; simp; omega
        · by_cases hxv : x = v
          · subst hxv; simp [hxu]; have := hbnd x; omega
          · simp [hxu, hxv]; exact hbnd x
      have hsum' : sumFinNat w' = k * D := by
        have hInt : (sumFinNat w' : Int) = (sumFinNat w : Int) := by
          rw [sumFin_natCast, sumFin_natCast]
          have hdiff : ∀ x : Fin n, (w' x : Int) = (w x : Int) + (if x = u then (t : Int) else 0) - (if x = v then (t : Int) else 0) := by
            intro x
            dsimp only [w', t]
            by_cases hxu : x = u
            · subst hxu; simp [huv]
            · by_cases hxv : x = v
              · subst hxv
                simp only [hxu, ↓reduceIte, Int.add_zero]
                have htle : min (D - w u) (w x) ≤ w x := Nat.min_le_right _ _
                omega
              · simp [hxu, hxv]
          rw [sumFin_congr _ _ hdiff, sumFin_sub, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]
          omega
        omega
      -- Show quadForm adj w' ≤ quadForm adj w!
      have hquad_le : quadForm adj (fun x => (w' x : Int)) ≤ quadForm adj wi := by
        have hw'_int : (fun x => (w' x : Int)) = (fun x => wi x + (if x = u then (t : Int) else 0) - (if x = v then (t : Int) else 0)) := by
          funext x
          dsimp only [w', wi, t]
          by_cases hxu : x = u
          · subst hxu; simp [huv]
          · by_cases hxv : x = v
            · subst hxv
              simp only [hxu, ↓reduceIte, Int.add_zero]
              have htle : min (D - w u) (w x) ≤ w x := Nat.min_le_right _ _
              omega
            · simp [hxu, hxv]
        rw [hw'_int, quadForm_shift adj h_irrefl h_symm wi u v huv (t : Int)]
        have ht_nn : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg t
        have h1 : 2 * (t : Int) * (wDeg adj wi u - wDeg adj wi v) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have h2 : 0 ≤ 2 * (if adj u v then (1 : Int) else 0) * (t : Int) * (t : Int) := by
          cases adj u v
          · simp
          · simp only [↓reduceIte]
            have htt : 0 ≤ (t : Int) * (t : Int) := Int.mul_nonneg ht_nn ht_nn
            have hmul : 2 * (1 : Int) * (t : Int) * (t : Int) = 2 * ((t : Int) * (t : Int)) := by
              rw [Int.mul_one, Int.mul_assoc]
            rw [hmul]; omega
        omega
      obtain ⟨S, hS_sz, hS_le⟩ := ih w' (by omega) hbnd' hsum'
      exact ⟨S, hS_sz, Int.le_trans hS_le hquad_le⟩

/-- **Integer Fractional-Half Reduction Theorem (for ALL `n : Nat`, even or odd!):**
    If EVERY subset `S` of size `n / 2` satisfies `q * ordEdgesSub adj S > 2 * p * n^2`,
    then for EVERY `D > 0` and EVERY `w : Fin n → Nat` with `w x ≤ D` and `2 * ∑ w = n * D`,
    we have `q * quadForm adj w > 2 * p * n^2 * D^2`! -/
theorem half_quadForm_gt {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (p q : Nat) (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * p * n * n < q * ordEdgesSub adj S)
    (D : Nat) (hD : 0 < D) (w : Fin n → Nat)
    (hbnd : ∀ x, w x ≤ D) (hsum : 2 * sumFinNat w = n * D) :
    (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) <
      (q : Int) * quadForm adj (fun x => (w x : Int)) := by
  -- Scale w' x := (2 * (n / 2)) * w x and D' := n * D!
  let c : Nat := 2 * (n / 2)
  let D' : Nat := n * D
  let w' : Fin n → Nat := fun x => c * w x
  have hc_le : c ≤ n := by omega
  have hD'_pos : 0 < D' := Nat.mul_pos hn hD
  have hbnd' : ∀ x, w' x ≤ D' := fun x => Nat.mul_le_mul hc_le (hbnd x)
  have hsum' : sumFinNat w' = (n / 2) * D' := by
    unfold sumFinNat w'
    rw [foldl_sum_mul_left_nat]
    change c * sumFinNat w = (n / 2) * (n * D)
    have : c * sumFinNat w = (n / 2) * (2 * sumFinNat w) := by
      dsimp only [c]; rw [Nat.mul_comm 2 (n / 2), Nat.mul_assoc]
    rw [this, hsum]
  obtain ⟨S, hS_sz, hS_le⟩ :=
    concavity_round_exact adj h_irrefl h_symm D' (n / 2) hD'_pos n w'
      (by unfold interiorCount; exact Nat.le_trans (List.countP_le_length) (by rw [List.length_finRange]; exact Nat.le_refl n))
      hbnd' hsum'
  have hS_gt : 2 * p * n * n < q * ordEdgesSub adj S := hno S hS_sz
  -- Multiply hS_le by q and compare with quadForm adj w' = c^2 * quadForm adj w ≤ n^2 * quadForm adj w!
  have hquad_scale : quadForm adj (fun x => (w' x : Int)) = ((c : Int) * (c : Int)) * quadForm adj (fun x => (w x : Int)) := by
    unfold quadForm
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro u
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro v
    cases adj u v
    · simp
    · simp only [↓reduceIte, w', Int.natCast_mul]
      -- (c * wu) * (c * wv) = (c * c) * (wu * wv)
      have : ((c : Int) * (w u : Int)) * ((c : Int) * (w v : Int)) =
          ((c : Int) * (c : Int)) * ((w u : Int) * (w v : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (w u : Int) (c : Int) (w v : Int), ← Int.mul_assoc]
      exact this
  have hquad_nn : 0 ≤ quadForm adj (fun x => (w x : Int)) := by
    unfold quadForm
    apply sumFin_nonneg; intro u
    apply sumFin_nonneg; intro v
    cases adj u v
    · simp
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hc2_le : (c : Int) * (c : Int) ≤ (n : Int) * (n : Int) := by
    have : c * c ≤ n * n := Nat.mul_le_mul hc_le hc_le
    exact_mod_cast this
  have hquad_ub : quadForm adj (fun x => (w' x : Int)) ≤ ((n : Int) * (n : Int)) * quadForm adj (fun x => (w x : Int)) := by
    rw [hquad_scale]
    exact Int.mul_le_mul_of_nonneg_right hc2_le hquad_nn
  have hchain1 : (q : Int) * (((D' : Int) * (D' : Int)) * (ordEdgesSub adj S : Int)) ≤
      (q : Int) * (((n : Int) * (n : Int)) * quadForm adj (fun x => (w x : Int))) :=
    Int.mul_le_mul_of_nonneg_left (Int.le_trans hS_le hquad_ub) (Int.natCast_nonneg q)
  have hD'2_pos : (0 : Int) < (D' : Int) * (D' : Int) := by
    have : 0 < D' * D' := Nat.mul_pos hD'_pos hD'_pos
    exact_mod_cast this
  have hS_gt_int : (2 * (p : Int) * (n : Int) * (n : Int)) < (q : Int) * (ordEdgesSub adj S : Int) := by
    exact_mod_cast hS_gt
  have hchain0 : ((D' : Int) * (D' : Int)) * (2 * (p : Int) * (n : Int) * (n : Int)) <
      ((D' : Int) * (D' : Int)) * ((q : Int) * (ordEdgesSub adj S : Int)) :=
    Int.mul_lt_mul_of_pos_left hS_gt_int hD'2_pos
  have hrearr1 : ((D' : Int) * (D' : Int)) * ((q : Int) * (ordEdgesSub adj S : Int)) =
      (q : Int) * (((D' : Int) * (D' : Int)) * (ordEdgesSub adj S : Int)) := by
    rw [Int.mul_left_comm]
  rw [hrearr1] at hchain0
  have hstrict : ((D' : Int) * (D' : Int)) * (2 * (p : Int) * (n : Int) * (n : Int)) <
      (q : Int) * (((n : Int) * (n : Int)) * quadForm adj (fun x => (w x : Int))) :=
    Int.lt_of_lt_of_le hchain0 hchain1
  -- Factor out n^2 > 0 from both sides!
  have hn2_pos : (0 : Int) < (n : Int) * (n : Int) := by
    have : 0 < n * n := Nat.mul_pos hn hn
    exact_mod_cast this
  have hL : ((D' : Int) * (D' : Int)) * (2 * (p : Int) * (n : Int) * (n : Int)) =
      ((n : Int) * (n : Int)) * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) := by
    have hD'cast : (D' : Int) = (n : Int) * (D : Int) := by simp [D']
    rw [hD'cast]
    -- ((n*D)*(n*D)) * X = (n*n) * (X * (D*D))
    have h1 : ((n : Int) * (D : Int)) * ((n : Int) * (D : Int)) = ((n : Int) * (n : Int)) * ((D : Int) * (D : Int)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (D : Int) (n : Int) (D : Int), ← Int.mul_assoc]
    rw [h1, Int.mul_assoc, Int.mul_comm ((D : Int) * (D : Int))]
  have hR : (q : Int) * (((n : Int) * (n : Int)) * quadForm adj (fun x => (w x : Int))) =
      ((n : Int) * (n : Int)) * ((q : Int) * quadForm adj (fun x => (w x : Int))) := by
    rw [Int.mul_left_comm]
  rw [hL, hR] at hstrict
  exact Int.lt_of_mul_lt_mul_left hstrict (Int.le_of_lt hn2_pos)

end Erdos128
