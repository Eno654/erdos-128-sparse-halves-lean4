module
public import Erdos128.Basic
public import Erdos128.Concavity
public import Erdos128.PointwiseIneq
public import Erdos128.Classification7
public import Erdos128.Classification7Proof
public import Erdos128.Certificate7Data
public import Erdos128.Certificate7

@[expose] public section

namespace Erdos128

/-- 7-fold sum over `(Fin M)^7`. -/
def sumFin7 {M : Nat} (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) : Int :=
  sumFin fun v0 => sumFin fun v1 => sumFin fun v2 => sumFin fun v3 =>
  sumFin fun v4 => sumFin fun v5 => sumFin fun v6 => F v0 v1 v2 v3 v4 v5 v6

/-- Indicator that all 7 vertices `v0..v6 : Fin M` are pairwise distinct. -/
def isInj7 {M : Nat} (v0 v1 v2 v3 v4 v5 v6 : Fin M) : Bool :=
  decide (v0 ≠ v1) && decide (v0 ≠ v2) && decide (v0 ≠ v3) && decide (v0 ≠ v4) && decide (v0 ≠ v5) && decide (v0 ≠ v6) &&
  decide (v1 ≠ v2) && decide (v1 ≠ v3) && decide (v1 ≠ v4) && decide (v1 ≠ v5) && decide (v1 ≠ v6) &&
  decide (v2 ≠ v3) && decide (v2 ≠ v4) && decide (v2 ≠ v5) && decide (v2 ≠ v6) &&
  decide (v3 ≠ v4) && decide (v3 ≠ v5) && decide (v3 ≠ v6) &&
  decide (v4 ≠ v5) && decide (v4 ≠ v6) &&
  decide (v5 ≠ v6)

def sumInj7 {M : Nat} (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) : Int :=
  sumFin7 fun v0 v1 v2 v3 v4 v5 v6 => if isInj7 v0 v1 v2 v3 v4 v5 v6 then F v0 v1 v2 v3 v4 v5 v6 else 0

def sumNonInj7 {M : Nat} (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) : Int :=
  sumFin7 fun v0 v1 v2 v3 v4 v5 v6 => if !isInj7 v0 v1 v2 v3 v4 v5 v6 then F v0 v1 v2 v3 v4 v5 v6 else 0

theorem sumFin7_split {M : Nat} (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) :
    sumFin7 F = sumInj7 F + sumNonInj7 F := by
  unfold sumInj7 sumNonInj7 sumFin7
  rw [← sumFin_add]; apply sumFin_congr; intro v0
  rw [← sumFin_add]; apply sumFin_congr; intro v1
  rw [← sumFin_add]; apply sumFin_congr; intro v2
  rw [← sumFin_add]; apply sumFin_congr; intro v3
  rw [← sumFin_add]; apply sumFin_congr; intro v4
  rw [← sumFin_add]; apply sumFin_congr; intro v5
  rw [← sumFin_add]; apply sumFin_congr; intro v6
  cases h : isInj7 v0 v1 v2 v3 v4 v5 v6 <;> simp [h]

theorem sumFin7_add {M : Nat} (F G : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) :
    sumFin7 (fun a b c d e f g => F a b c d e f g + G a b c d e f g) = sumFin7 F + sumFin7 G := by
  unfold sumFin7
  rw [← sumFin_add]; apply sumFin_congr; intro v0
  rw [← sumFin_add]; apply sumFin_congr; intro v1
  rw [← sumFin_add]; apply sumFin_congr; intro v2
  rw [← sumFin_add]; apply sumFin_congr; intro v3
  rw [← sumFin_add]; apply sumFin_congr; intro v4
  rw [← sumFin_add]; apply sumFin_congr; intro v5
  exact sumFin_add _ _

theorem sumFin7_mul_left {M : Nat} (c : Int) (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) :
    sumFin7 (fun a b c' d e f g => c * F a b c' d e f g) = c * sumFin7 F := by
  unfold sumFin7
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v0
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v1
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v2
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v3
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v4
  rw [← sumFin_mul_left]; apply sumFin_congr; intro v5
  exact sumFin_mul_left _ _

theorem sumFin7_le {M : Nat} (F G : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int)
    (h : ∀ a b c d e f g, F a b c d e f g ≤ G a b c d e f g) :
    sumFin7 F ≤ sumFin7 G := by
  unfold sumFin7
  apply sumFin_le; intro v0; apply sumFin_le; intro v1; apply sumFin_le; intro v2
  apply sumFin_le; intro v3; apply sumFin_le; intro v4; apply sumFin_le; intro v5
  apply sumFin_le; intro v6; exact h v0 v1 v2 v3 v4 v5 v6

theorem sumFin7_congr {M : Nat} (F G : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int)
    (h : ∀ a b c d e f g, F a b c d e f g = G a b c d e f g) :
    sumFin7 F = sumFin7 G := by
  unfold sumFin7
  apply sumFin_congr; intro v0; apply sumFin_congr; intro v1; apply sumFin_congr; intro v2
  apply sumFin_congr; intro v3; apply sumFin_congr; intro v4; apply sumFin_congr; intro v5
  apply sumFin_congr; intro v6; exact h v0 v1 v2 v3 v4 v5 v6

theorem sumFin7_const {M : Nat} (c : Int) :
    sumFin7 (M := M) (fun _ _ _ _ _ _ _ => c) =
    (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * c := by
  unfold sumFin7
  simp only [sumFin_const]
  grind

/-- Helper: `sumFin7 (if vi = vj then 1 else 0) = M^6` for any pair of distinct coordinates!
    We bound `countNonInj7` directly by summing the 21 collision indicators! -/
theorem sumNonInj7_ones_le (M : Nat) :
    sumNonInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) ≤
    21 * ((M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int)) := by
  let M6 : Int := (M : Int) * ((M : Int) * ((M : Int) * ((M : Int) * ((M : Int) * ((M : Int) * 1)))))
  let eq1 (x y : Fin M) : Int := if x = y then 1 else 0
  have heq_nn : ∀ x y : Fin M, 0 ≤ eq1 x y := fun x y => by dsimp only [eq1]; split <;> omega
  have hge1 : ∀ (a b : Int), 0 ≤ a → 0 ≤ b → (1 ≤ a ∨ 1 ≤ b) → 1 ≤ a + b := fun _ _ _ _ h => by
    cases h <;> omega
  have hnn : ∀ (a b : Int), 0 ≤ a → 0 ≤ b → 0 ≤ a + b := fun _ _ _ _ => by omega
  have hpt : ∀ v0 v1 v2 v3 v4 v5 v6 : Fin M,
      (if !isInj7 v0 v1 v2 v3 v4 v5 v6 then (1 : Int) else 0) ≤
      eq1 v0 v1 + eq1 v0 v2 + eq1 v0 v3 + eq1 v0 v4 + eq1 v0 v5 + eq1 v0 v6 +
      eq1 v1 v2 + eq1 v1 v3 + eq1 v1 v4 + eq1 v1 v5 + eq1 v1 v6 +
      eq1 v2 v3 + eq1 v2 v4 + eq1 v2 v5 + eq1 v2 v6 +
      eq1 v3 v4 + eq1 v3 v5 + eq1 v3 v6 +
      eq1 v4 v5 + eq1 v4 v6 + eq1 v5 v6 := by
    intro v0 v1 v2 v3 v4 v5 v6
    have s_nn : 0 ≤ eq1 v0 v1 + eq1 v0 v2 + eq1 v0 v3 + eq1 v0 v4 + eq1 v0 v5 + eq1 v0 v6 +
        eq1 v1 v2 + eq1 v1 v3 + eq1 v1 v4 + eq1 v1 v5 + eq1 v1 v6 +
        eq1 v2 v3 + eq1 v2 v4 + eq1 v2 v5 + eq1 v2 v6 +
        eq1 v3 v4 + eq1 v3 v5 + eq1 v3 v6 +
        eq1 v4 v5 + eq1 v4 v6 + eq1 v5 v6 := by
      repeat apply hnn
      all_goals exact heq_nn _ _
    cases h : isInj7 v0 v1 v2 v3 v4 v5 v6
    · simp only [Bool.not_false, ↓reduceIte]
      have hor : v0 = v1 ∨ v0 = v2 ∨ v0 = v3 ∨ v0 = v4 ∨ v0 = v5 ∨ v0 = v6 ∨
                 v1 = v2 ∨ v1 = v3 ∨ v1 = v4 ∨ v1 = v5 ∨ v1 = v6 ∨
                 v2 = v3 ∨ v2 = v4 ∨ v2 = v5 ∨ v2 = v6 ∨
                 v3 = v4 ∨ v3 = v5 ∨ v3 = v6 ∨
                 v4 = v5 ∨ v4 = v6 ∨ v5 = v6 := by
        unfold isInj7 at h
        by_cases h01 : v0 = v1; · exact Or.inl h01
        by_cases h02 : v0 = v2; · exact Or.inr (Or.inl h02)
        by_cases h03 : v0 = v3; · exact Or.inr (Or.inr (Or.inl h03))
        by_cases h04 : v0 = v4; · exact Or.inr (Or.inr (Or.inr (Or.inl h04)))
        by_cases h05 : v0 = v5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h05))))
        by_cases h06 : v0 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h06)))))
        by_cases h12 : v1 = v2; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))))
        by_cases h13 : v1 = v3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13)))))))
        by_cases h14 : v1 = v4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))))))
        by_cases h15 : v1 = v5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h15)))))))))
        by_cases h16 : v1 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h16))))))))))
        by_cases h23 : v2 = v3; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h23)))))))))))
        by_cases h24 : v2 = v4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h24))))))))))))
        by_cases h25 : v2 = v5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h25)))))))))))))
        by_cases h26 : v2 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h26))))))))))))))
        by_cases h34 : v3 = v4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h34)))))))))))))))
        by_cases h35 : v3 = v5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h35))))))))))))))))
        by_cases h36 : v3 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h36)))))))))))))))))
        by_cases h45 : v4 = v5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h45))))))))))))))))))
        by_cases h46 : v4 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h46)))))))))))))))))))
        by_cases h56 : v5 = v6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h56)))))))))))))))))))
        simp [h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56] at h
      have heq1 : ∀ x y : Fin M, x = y → 1 ≤ eq1 x y := fun x y hxy => by subst hxy; dsimp only [eq1]; simp
      have h01 := heq_nn v0 v1; have h02 := heq_nn v0 v2; have h03 := heq_nn v0 v3; have h04 := heq_nn v0 v4; have h05 := heq_nn v0 v5; have h06 := heq_nn v0 v6
      have h12 := heq_nn v1 v2; have h13 := heq_nn v1 v3; have h14 := heq_nn v1 v4; have h15 := heq_nn v1 v5; have h16 := heq_nn v1 v6
      have h23 := heq_nn v2 v3; have h24 := heq_nn v2 v4; have h25 := heq_nn v2 v5; have h26 := heq_nn v2 v6
      have h34 := heq_nn v3 v4; have h35 := heq_nn v3 v5; have h36 := heq_nn v3 v6
      have h45 := heq_nn v4 v5; have h46 := heq_nn v4 v6; have h56 := heq_nn v5 v6
      rcases hor with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
      all_goals (have := heq1 _ _ e; omega)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact s_nn
  have hle := sumFin7_le _ _ hpt
  have hsum_eq : ∀ (a : Fin M), sumFin (fun b : Fin M => eq1 a b) = 1 := fun a => sumFin_ite_eq_right a 1
  have hs01 : sumFin7 (fun v0 v1 _ _ _ _ _ => eq1 v0 v1) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs02 : sumFin7 (fun v0 _ v2 _ _ _ _ => eq1 v0 v2) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs03 : sumFin7 (fun v0 _ _ v3 _ _ _ => eq1 v0 v3) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs04 : sumFin7 (fun v0 _ _ _ v4 _ _ => eq1 v0 v4) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs05 : sumFin7 (fun v0 _ _ _ _ v5 _ => eq1 v0 v5) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs06 : sumFin7 (fun v0 _ _ _ _ _ v6 => eq1 v0 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  have hs12 : sumFin7 (fun _ v1 v2 _ _ _ _ => eq1 v1 v2) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs13 : sumFin7 (fun _ v1 _ v3 _ _ _ => eq1 v1 v3) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs14 : sumFin7 (fun _ v1 _ _ v4 _ _ => eq1 v1 v4) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs15 : sumFin7 (fun _ v1 _ _ _ v5 _ => eq1 v1 v5) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs16 : sumFin7 (fun _ v1 _ _ _ _ v6 => eq1 v1 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  have hs23 : sumFin7 (fun _ _ v2 v3 _ _ _ => eq1 v2 v3) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs24 : sumFin7 (fun _ _ v2 _ v4 _ _ => eq1 v2 v4) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs25 : sumFin7 (fun _ _ v2 _ _ v5 _ => eq1 v2 v5) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs26 : sumFin7 (fun _ _ v2 _ _ _ v6 => eq1 v2 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  have hs34 : sumFin7 (fun _ _ _ v3 v4 _ _ => eq1 v3 v4) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs35 : sumFin7 (fun _ _ _ v3 _ v5 _ => eq1 v3 v5) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs36 : sumFin7 (fun _ _ _ v3 _ _ v6 => eq1 v3 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  have hs45 : sumFin7 (fun _ _ _ _ v4 v5 _ => eq1 v4 v5) = M6 := by
    unfold sumFin7; simp only [sumFin_const, sumFin_mul_left, hsum_eq]; rfl
  have hs46 : sumFin7 (fun _ _ _ _ v4 _ v6 => eq1 v4 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  have hs56 : sumFin7 (fun _ _ _ _ _ v5 v6 => eq1 v5 v6) = M6 := by
    unfold sumFin7; simp only [sumFin_const, hsum_eq]; rfl
  repeat rw [sumFin7_add] at hle
  rw [hs01, hs02, hs03, hs04, hs05, hs06, hs12, hs13, hs14, hs15, hs16,
      hs23, hs24, hs25, hs26, hs34, hs35, hs36, hs45, hs46, hs56] at hle
  have hM6eq : M6 = (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) := by
    dsimp only [M6]; simp only [Int.mul_one, Int.mul_assoc]
  rw [hM6eq] at hle
  unfold sumNonInj7
  dsimp only
  clear hpt hs01 hs02 hs03 hs04 hs05 hs06 hs12 hs13 hs14 hs15 hs16 hs23 hs24 hs25 hs26 hs34 hs35 hs36 hs45 hs46 hs56
  omega

/-- Balanced `m`-fold blow-up of `(n, adj)` on `Fin (m * n)`. -/
def blowupProj {n m : Nat} (_hm : 0 < m) (x : Fin (m * n)) : Fin n :=
  ⟨x.val / m, Nat.div_lt_of_lt_mul x.isLt⟩

def blowupAdj {n m : Nat} (hm : 0 < m) (adj : Fin n → Fin n → Bool) (x y : Fin (m * n)) : Bool :=
  adj (blowupProj hm x) (blowupProj hm y)

/-- Key blow-up summation identity: summing `f (blowupProj hm x)` over `Fin (m * n)` equals `m * sumFin f`! -/
theorem sumFin_blowup {n m : Nat} (hm : 0 < m) (f : Fin n → Int) :
    sumFin (fun x : Fin (m * n) => f (blowupProj hm x)) = (m : Int) * sumFin f := by
  -- Prove by induction on n!
  induction n with
  | zero =>
    unfold sumFin
    simp
  | succ n ih =>
    -- Split List.finRange (m * (n + 1)) into first `m * n` elements and last `m` elements!
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → Int),
        sumFin g =
        sumFin (fun x : Fin a => g ⟨x.val, by omega⟩) +
        sumFin (fun y : Fin b => g ⟨a + y.val, by omega⟩) := by
      intro a b g
      unfold sumFin
      -- Prove via foldl over List.range!
      have hfin : ∀ (k : Nat) (h : Fin k → Int),
          (List.finRange k).foldl (fun acc x => acc + h x) 0 =
          (List.range k).foldl (fun acc i => acc + if hi : i < k then h ⟨i, hi⟩ else 0) 0 := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro h
          rw [List.finRange_succ_last, List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil, Nat.lt_succ_self, ↓reduceDIte]
          have h1 : ((List.finRange k).map Fin.castSucc).foldl (fun acc x => acc + h x) 0 =
              (List.finRange k).foldl (fun acc x => acc + h x.castSucc) 0 := by
            have hgen : ∀ (l : List (Fin k)) (init : Int),
                (l.map Fin.castSucc).foldl (fun acc x => acc + h x) init =
                l.foldl (fun acc x => acc + h x.castSucc) init := by
              intro l init; induction l generalizing init with
              | nil => rfl
              | cons z t iht => simp only [List.map_cons, List.foldl_cons]; exact iht _
            exact hgen (List.finRange k) 0
          rw [h1, ihk (fun x => h x.castSucc)]
          congr 1
          apply foldl_sum_congr_int
          intro i hi
          have hilt : i < k := List.mem_range.mp hi
          have hilt2 : i < k + 1 := by omega
          simp [hilt, hilt2, Fin.castSucc]
      rw [hfin (a + b) g, hfin a, hfin b]
      have hrange : ∀ b', List.range (a + b') = List.range a ++ (List.range b').map (a + ·) := by
        intro b'
        induction b' with
        | zero => simp
        | succ b' ihb =>
          rw [← Nat.add_assoc, List.range_succ, ihb, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
      rw [hrange b, List.foldl_append, foldl_add_int]
      have hL : (List.range a).foldl (fun acc i => acc + if hi : i < a + b then g ⟨i, hi⟩ else 0) 0 =
          (List.range a).foldl (fun acc i => acc + if hi : i < a then g ⟨i, by omega⟩ else 0) 0 := by
        apply foldl_sum_congr_int; intro i hi
        have h1 : i < a := List.mem_range.mp hi
        have h2 : i < a + b := by omega
        simp [h1, h2]
      have hR : ((List.range b).map (a + ·)).foldl (fun acc i => acc + if hi : i < a + b then g ⟨i, hi⟩ else 0) 0 =
          (List.range b).foldl (fun acc i => acc + if hi : i < b then g ⟨a + i, by omega⟩ else 0) 0 := by
        have hgen : ∀ (l : List Nat) (init : Int),
            (l.map (a + ·)).foldl (fun acc i => acc + if hi : i < a + b then g ⟨i, hi⟩ else 0) init =
            l.foldl (fun acc i => acc + if hi : a + i < a + b then g ⟨a + i, hi⟩ else 0) init := by
          intro l init; induction l generalizing init with
          | nil => rfl
          | cons z t iht => simp only [List.map_cons, List.foldl_cons]; exact iht _
        rw [hgen]
        apply foldl_sum_congr_int; intro i hi
        have h1 : i < b := List.mem_range.mp hi
        have h2 : a + i < a + b := by omega
        simp [h1, h2]
      rw [hL, hR]
    -- Apply hsplit to m * (n + 1) = m * n + m AND to n + 1 = n + 1!
    have hmul : m * (n + 1) = m * n + m := Nat.mul_succ m n
    have hL := hsplit (m * n) m (fun x => f (blowupProj hm ⟨x.val, by rw [hmul]; exact x.isLt⟩))
    have hR := hsplit n 1 f
    have hcast : sumFin (fun x : Fin (m * (n + 1)) => f (blowupProj hm x)) =
        sumFin (fun x : Fin (m * n + m) => f (blowupProj hm ⟨x.val, by rw [hmul]; exact x.isLt⟩)) := by
      cases hmul; rfl
    rw [hcast, hL, hR, Int.mul_add]
    -- First part equals (m : Int) * sumFin (f ∘ castSucc) by ih!
    have hpart1 : sumFin (fun x : Fin (m * n) => f (blowupProj hm ⟨x.val, by rw [hmul]; omega⟩)) =
        (m : Int) * sumFin (fun x : Fin n => f ⟨x.val, by omega⟩) := by
      rw [← ih (fun x : Fin n => f ⟨x.val, by omega⟩)]
      apply sumFin_congr; intro x
      unfold blowupProj; rfl
    -- Second part: every y : Fin m has (m * n + y.val) / m = n!
    have hpart2 : sumFin (fun y : Fin m => f (blowupProj hm ⟨m * n + y.val, by rw [hmul]; omega⟩)) =
        (m : Int) * sumFin (fun y : Fin 1 => f ⟨n + y.val, by omega⟩) := by
      have hconst : ∀ y : Fin m, f (blowupProj hm ⟨m * n + y.val, by rw [hmul]; omega⟩) = f ⟨n, by omega⟩ := by
        intro y
        unfold blowupProj
        have hdiv : (m * n + y.val) / m = n := by
          rw [Nat.mul_add_div hm, Nat.div_eq_of_lt y.isLt, Nat.add_zero]
        congr 1; exact Fin.ext hdiv
      rw [sumFin_congr _ _ hconst, sumFin_const]
      have h1 : sumFin (fun y : Fin 1 => f ⟨n + y.val, by omega⟩) = f ⟨n, by omega⟩ := by
        unfold sumFin; simp [List.finRange]
      rw [h1]
    rw [hpart1, hpart2]

/-- Single 7-tuple inequality kernel `ineqK7` matching `evalIneqG` bit-for-bit! -/
def ineqK7 {M : Nat} (adj : Fin M → Fin M → Bool) (u v x1 x2 y1 y2 z : Fin M) : Int :=
  let b (a c : Fin M) : Int := if adj a c then 1 else 0
  let rho1Term : Int := (W_rho1_nat : Int) * (10000 * b u v - 2088)
  let edgeOrNeTerm : Int :=
    if adj u v then
      let f_r : Int := 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) - 2088
      (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * b u z * f_r + (W_R1r_nat : Int) * b x1 x2 * f_r
    else
      let inU (w : Fin M) : Int := if adj u w || adj v w then 1 else 0
      let ux1 := inU x1; let ux2 := inU x2
      let axy := b y1 y2; let uy := axy * inU y1 * inU y2
      let a1z : Int := if adj u z && !adj v z then 1 else 0
      let mz  : Int := if adj u z && adj v z then 1 else 0
      (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
      + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2))
  rho1Term + edgeOrNeTerm

/-- Pure `Int` polynomial link between `ineqK7` and `nonedge_Ht_nonneg` at `tn=1, td=10, p=261, q=10000`. -/
theorem ht_nea_poly_eq (N s E EU : Int) :
    400000 * (N * N * EU)
    + (1210000 * N * N - 4400000 * N * s + 4000000 * s * s) * E
    + (-252648 * N * N + 918720 * N * s - 918720 * s * s) * N * N =
    4 * 1 * 10 * 10000 * N * N * EU
    + (2 * 1 * 10 * N * (N - 2 * s) + 1 * 1 * N * N + 10 * 10 * (N - 2 * s) * (N - 2 * s)) * 10000 * E
    - (16 * 1 * 10 * (s * s + (N - s) * (N - s)) + 8 * (1 * 1 * N * N + 10 * 10 * (N - 2 * s) * (N - 2 * s))) * 261 * N * N := by
  grind

/-- Pure `Int` polynomial link between `ineqK7` and `nonedge_Ht_nonneg` at `tn=7, td=50, p=261, q=10000`. -/
theorem ht_nem_poly_eq (N s E EU : Int) :
    14000000 * (N * N * EU)
    + (32490000 * N * N - 114000000 * N * s + 100000000 * s * s) * E
    + (-6783912 * N * N + 23803200 * N * s - 23803200 * s * s) * N * N =
    4 * 7 * 50 * 10000 * N * N * EU
    + (2 * 7 * 50 * N * (N - 2 * s) + 7 * 7 * N * N + 50 * 50 * (N - 2 * s) * (N - 2 * s)) * 10000 * E
    - (16 * 7 * 50 * (s * s + (N - s) * (N - s)) + 8 * (7 * 7 * N * N + 50 * 50 * (N - 2 * s) * (N - 2 * s))) * 261 * N * N := by
  grind

/-- Helper: `sumFin7 (ineqK7 adj) ≥ 0` on ANY counterexample triangle-free graph `(n, adj)`! -/
theorem sumFin7_ineqK7_nonneg {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * 261 * n * n < 10000 * ordEdgesSub adj S) :
    0 ≤ sumFin7 (ineqK7 adj) := by
  unfold ineqK7
  rw [sumFin7_add]
  -- Part 1: rho1Term ≥ 0
  have hpart1 : 0 ≤ sumFin7 (fun u v _ _ _ _ _ => (W_rho1_nat : Int) * (10000 * (if adj u v then (1 : Int) else 0) - 2088)) := by
    unfold sumFin7
    simp only [sumFin_const]
    have hinner : sumFin (fun u => sumFin (fun v => (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((W_rho1_nat : Int) * (10000 * (if adj u v then (1 : Int) else 0) - 2088)))))))) =
        ((n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) * (W_rho1_nat : Int)) *
        (10000 * (totalOrdEdges adj : Int) - 2088 * (n : Int) * (n : Int)) := by
      have hfactor : ∀ u v : Fin n,
          (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((W_rho1_nat : Int) * (10000 * (if adj u v then (1 : Int) else 0) - 2088)))))) =
          ((n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) * (W_rho1_nat : Int)) *
          (10000 * (if adj u v then (1 : Int) else 0) - 2088) := fun _ _ => by grind
      have hcon : sumFin (fun u => sumFin (fun v => (n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((n : Int) * ((W_rho1_nat : Int) * (10000 * (if adj u v then (1 : Int) else 0) - 2088)))))))) =
          ((n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) * (W_rho1_nat : Int)) *
          sumFin (fun u => sumFin (fun v => 10000 * (if adj u v then (1 : Int) else 0) - 2088)) := by
        rw [← sumFin_mul_left]; apply sumFin_congr; intro u
        rw [← sumFin_mul_left]; apply sumFin_congr; intro v
        exact hfactor u v
      rw [hcon]; congr 1
      unfold totalOrdEdges
      rw [sumFin_natCast]
      have h2 : sumFin (fun u => sumFin (fun v => 10000 * (if adj u v then (1 : Int) else 0) - 2088)) =
          10000 * sumFin (fun u => (sumFinNat (fun v => if adj u v then 1 else 0) : Int)) - 2088 * (n : Int) * (n : Int) := by
        have hstep : ∀ u : Fin n, sumFin (fun v => 10000 * (if adj u v then (1 : Int) else 0) - 2088) =
            10000 * (sumFinNat (fun v => if adj u v then 1 else 0) : Int) - (n : Int) * 2088 := by
          intro u
          rw [sumFin_sub, sumFin_mul_left, sumFin_const, sumFin_natCast]
          congr 2; apply sumFin_congr; intro v; cases adj u v <;> rfl
        rw [sumFin_congr _ _ hstep, sumFin_sub, sumFin_mul_left, sumFin_const]; grind
      exact h2
    rw [hinner]
    have hrho := rho_ge_8beta adj h_irrefl h_symm 261 10000 hn hno
    have hnn1 : 0 ≤ (n : Int) * (n : Int) * (n : Int) * (n : Int) * (n : Int) * (W_rho1_nat : Int) := by
      have : 0 ≤ n * n * n * n * n * W_rho1_nat := Nat.zero_le _
      exact_mod_cast this
    exact Int.mul_nonneg hnn1 (by grind)
  -- Part 2: For every fixed (u, v), the 5-fold inner sum over (x1, x2, y1, y2, z) is ≥ 0!
  have hpart2 : 0 ≤ sumFin7 (fun u v x1 x2 y1 y2 z =>
      if adj u v then
        let f_r : Int := 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) - 2088
        (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adj u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) * f_r
      else
        let inU (w : Fin n) : Int := if adj u w || adj v w then 1 else 0
        let ux1 := inU x1; let ux2 := inU x2
        let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
        let a1z : Int := if adj u z && !adj v z then 1 else 0
        let mz  : Int := if adj u z && adj v z then 1 else 0
        (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
        + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2))) := by
    unfold sumFin7
    apply sumFin_nonneg; intro u
    apply sumFin_nonneg; intro v
    dsimp only
    cases huv : adj u v
    · -- Non-edge (u, v): evaluate the 4-fold sum over (x1, x2, y1, y2) for each z!
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Swap z to the outside? Wait: let's just evaluate directly by factoring out (x1, x2, y1, y2) inside!
      -- Even cleaner: for any constants (cU, cE0, cE1, cE2, c0, c1, c2), sum over (x1, x2, y1, y2) factors into (EU, E, s, N)!
      have hquad_sum : ∀ (cU cE0 cE1 cE2 c0 c1 c2 : Int),
          sumFin (fun x1 : Fin n => sumFin (fun x2 : Fin n => sumFin (fun y1 : Fin n => sumFin (fun y2 : Fin n =>
            let inU (w : Fin n) : Int := if inUnion adj u v w then 1 else 0
            let ux1 := inU x1; let ux2 := inU x2
            let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
            cU * uy + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * axy + (c0 + c1 * ux1 + c2 * ux1 * ux2))))) =
          let s : Int := (unionSize adj u v : Int)
          let N : Int := (n : Int)
          let E : Int := (totalOrdEdges adj : Int)
          let EU : Int := (unionOrdEdges adj u v : Int)
          cU * (N * N * EU) + (cE0 * N * N + cE1 * N * s + cE2 * s * s) * E + (c0 * N * N + c1 * N * s + c2 * s * s) * N * N := by
        intro cU cE0 cE1 cE2 c0 c1 c2
        let s : Int := (unionSize adj u v : Int)
        let N : Int := (n : Int)
        let E : Int := (totalOrdEdges adj : Int)
        let EU : Int := (unionOrdEdges adj u v : Int)
        have hs : sumFin (fun w : Fin n => if inUnion adj u v w then (1 : Int) else 0) = s := by
          dsimp only [s]; unfold unionSize; rw [sumFin_natCast]; apply sumFin_congr; intro w; cases inUnion adj u v w <;> rfl
        have hE : sumFin (fun y1 : Fin n => sumFin (fun y2 : Fin n => if adj y1 y2 then (1 : Int) else 0)) = E := by
          dsimp only [E]; unfold totalOrdEdges; rw [sumFin_natCast]; apply sumFin_congr; intro y1
          rw [sumFin_natCast]; apply sumFin_congr; intro y2; cases adj y1 y2 <;> rfl
        have hEU : sumFin (fun y1 : Fin n => sumFin (fun y2 : Fin n =>
            (if adj y1 y2 then (1 : Int) else 0) * (if inUnion adj u v y1 then 1 else 0) * (if inUnion adj u v y2 then 1 else 0))) = EU := by
          dsimp only [EU]; unfold unionOrdEdges; rw [sumFin_natCast]; apply sumFin_congr; intro y1
          rw [sumFin_natCast]; apply sumFin_congr; intro y2
          cases adj y1 y2 <;> cases inUnion adj u v y1 <;> cases inUnion adj u v y2 <;> rfl
        -- Evaluate inner (y1, y2) sum for fixed (x1, x2):
        have hy : ∀ x1 x2 : Fin n,
            sumFin (fun y1 : Fin n => sumFin (fun y2 : Fin n =>
              let inU (w : Fin n) : Int := if inUnion adj u v w then 1 else 0
              let ux1 := inU x1; let ux2 := inU x2
              let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
              cU * uy + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * axy + (c0 + c1 * ux1 + c2 * ux1 * ux2))) =
            let ux1 : Int := if inUnion adj u v x1 then 1 else 0
            let ux2 : Int := if inUnion adj u v x2 then 1 else 0
            cU * EU + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * E + (c0 + c1 * ux1 + c2 * ux1 * ux2) * (N * N) := by
          intro x1 x2
          dsimp only
          let ux1 : Int := if inUnion adj u v x1 then 1 else 0
          let ux2 : Int := if inUnion adj u v x2 then 1 else 0
          have h1 : ∀ y1 : Fin n, sumFin (fun y2 : Fin n =>
              cU * ((if adj y1 y2 then (1 : Int) else 0) * (if inUnion adj u v y1 then 1 else 0) * (if inUnion adj u v y2 then 1 else 0)) +
              (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * (if adj y1 y2 then (1 : Int) else 0) +
              (c0 + c1 * ux1 + c2 * ux1 * ux2)) =
              cU * sumFin (fun y2 => (if adj y1 y2 then (1 : Int) else 0) * (if inUnion adj u v y1 then 1 else 0) * (if inUnion adj u v y2 then 1 else 0)) +
              (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * sumFin (fun y2 => if adj y1 y2 then (1 : Int) else 0) +
              N * (c0 + c1 * ux1 + c2 * ux1 * ux2) := by
            intro y1
            rw [sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_const]
          rw [sumFin_congr _ _ h1, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_const, hEU, hE]
          grind
        -- Now sum over (x1, x2)!
        have hstep : ∀ x1 : Fin n,
            sumFin (fun x2 : Fin n =>
              let ux1 : Int := if inUnion adj u v x1 then 1 else 0
              let ux2 : Int := if inUnion adj u v x2 then 1 else 0
              cU * EU + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * E + (c0 + c1 * ux1 + c2 * ux1 * ux2) * (N * N)) =
            let ux1 : Int := if inUnion adj u v x1 then 1 else 0
            N * (cU * EU) + (cE0 * N + cE1 * N * ux1 + cE2 * ux1 * s) * E + (c0 * N + c1 * N * ux1 + c2 * ux1 * s) * (N * N) := by
          intro x1
          dsimp only
          let ux1 : Int := if inUnion adj u v x1 then 1 else 0
          have heq2 : ∀ x2 : Fin n,
              cU * EU + (cE0 + cE1 * ux1 + cE2 * ux1 * (if inUnion adj u v x2 then (1 : Int) else 0)) * E +
              (c0 + c1 * ux1 + c2 * ux1 * (if inUnion adj u v x2 then (1 : Int) else 0)) * (N * N) =
              (cU * EU + (cE0 + cE1 * ux1) * E + (c0 + c1 * ux1) * (N * N)) +
              (cE2 * ux1 * E + c2 * ux1 * (N * N)) * (if inUnion adj u v x2 then (1 : Int) else 0) := fun _ => by grind
          rw [sumFin_congr _ _ heq2, sumFin_add, sumFin_const, sumFin_mul_left, hs]
          grind
        have hfinal :
            sumFin (fun x1 : Fin n =>
              let ux1 : Int := if inUnion adj u v x1 then 1 else 0
              N * (cU * EU) + (cE0 * N + cE1 * N * ux1 + cE2 * ux1 * s) * E + (c0 * N + c1 * N * ux1 + c2 * ux1 * s) * (N * N)) =
            cU * (N * N * EU) + (cE0 * N * N + cE1 * N * s + cE2 * s * s) * E + (c0 * N * N + c1 * N * s + c2 * s * s) * N * N := by
          have heq1 : ∀ x1 : Fin n,
              N * (cU * EU) + (cE0 * N + cE1 * N * (if inUnion adj u v x1 then (1 : Int) else 0) + cE2 * (if inUnion adj u v x1 then (1 : Int) else 0) * s) * E +
              (c0 * N + c1 * N * (if inUnion adj u v x1 then (1 : Int) else 0) + c2 * (if inUnion adj u v x1 then (1 : Int) else 0) * s) * (N * N) =
              (N * (cU * EU) + cE0 * N * E + c0 * N * (N * N)) +
              ((cE1 * N + cE2 * s) * E + (c1 * N + c2 * s) * (N * N)) * (if inUnion adj u v x1 then (1 : Int) else 0) := fun _ => by grind
          rw [sumFin_congr _ _ heq1, sumFin_add, sumFin_const, sumFin_mul_left, hs]
          grind
        have hmid : sumFin (fun x1 : Fin n => sumFin (fun x2 : Fin n => sumFin (fun y1 : Fin n => sumFin (fun y2 : Fin n =>
            let inU (w : Fin n) : Int := if inUnion adj u v w then 1 else 0
            let ux1 := inU x1; let ux2 := inU x2
            let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
            cU * uy + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * axy + (c0 + c1 * ux1 + c2 * ux1 * ux2))))) =
            sumFin (fun x1 : Fin n => sumFin (fun x2 : Fin n =>
              let ux1 : Int := if inUnion adj u v x1 then 1 else 0
              let ux2 : Int := if inUnion adj u v x2 then 1 else 0
              cU * EU + (cE0 + cE1 * ux1 + cE2 * ux1 * ux2) * E + (c0 + c1 * ux1 + c2 * ux1 * ux2) * (N * N))) := by
          apply sumFin_congr; intro x1; apply sumFin_congr; intro x2; exact hy x1 x2
        rw [hmid, sumFin_congr _ _ hstep, hfinal]
      -- Swap z to outside (4 swaps!) so we apply hquad_sum cleanly!
      have hswap_z : ∀ (G : Fin n → Fin n → Fin n → Fin n → Fin n → Int),
          sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z))))) =
          sumFin (fun z => sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => G x1 x2 y1 y2 z))))) := by
        intro G
        have s1 : ∀ x1 x2 y1, sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z)) = sumFin (fun z => sumFin (fun y2 => G x1 x2 y1 y2 z)) :=
          fun _ _ _ => sumFin_swap _
        have s2 : ∀ x1 x2, sumFin (fun y1 => sumFin (fun z => sumFin (fun y2 => G x1 x2 y1 y2 z))) = sumFin (fun z => sumFin (fun y1 => sumFin (fun y2 => G x1 x2 y1 y2 z))) :=
          fun _ _ => sumFin_swap _
        have s3 : ∀ x1, sumFin (fun x2 => sumFin (fun z => sumFin (fun y1 => sumFin (fun y2 => G x1 x2 y1 y2 z)))) = sumFin (fun z => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => G x1 x2 y1 y2 z)))) :=
          fun _ => sumFin_swap _
        rw [sumFin_congr _ _ (fun x1 => sumFin_congr _ _ (fun x2 => sumFin_congr _ _ (fun y1 => s1 x1 x2 y1)))]
        rw [sumFin_congr _ _ (fun x1 => sumFin_congr _ _ (fun x2 => s2 x1 x2))]
        rw [sumFin_congr _ _ (fun x1 => s3 x1)]
        exact sumFin_swap _
      rw [hswap_z]
      apply sumFin_nonneg; intro z
      -- Split into nea term + nem term, factor out W_nea*a1z ≥ 0 and W_nem*mz ≥ 0!
      have ha_nn : 0 ≤ (W_nea_nat : Int) * (if adj u z && !adj v z then (1 : Int) else 0) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by cases adj u z && !adj v z <;> omega)
      have hm_nn : 0 ≤ (W_nem_nat : Int) * (if adj u z && adj v z then (1 : Int) else 0) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (by cases adj u z && adj v z <;> omega)
      have hnea_nn : 0 ≤
          let s : Int := (unionSize adj u v : Int); let N : Int := (n : Int)
          let E : Int := (totalOrdEdges adj : Int); let EU : Int := (unionOrdEdges adj u v : Int)
          400000 * (N * N * EU) + (1210000 * N * N + (-4400000) * N * s + 4000000 * s * s) * E +
          ((-252648) * N * N + 918720 * N * s + (-918720) * s * s) * N * N := by
        have h := nonedge_Ht_nonneg adj h_irrefl h_symm 261 10000 hn hno u v 1 10 (by omega) (by omega)
        have heq := ht_nea_poly_eq (n : Int) (unionSize adj u v : Int) (totalOrdEdges adj : Int) (unionOrdEdges adj u v : Int)
        grind
      have hnem_nn : 0 ≤
          let s : Int := (unionSize adj u v : Int); let N : Int := (n : Int)
          let E : Int := (totalOrdEdges adj : Int); let EU : Int := (unionOrdEdges adj u v : Int)
          14000000 * (N * N * EU) + (32490000 * N * N + (-114000000) * N * s + 100000000 * s * s) * E +
          ((-6783912) * N * N + 23803200 * N * s + (-23803200) * s * s) * N * N := by
        have h := nonedge_Ht_nonneg adj h_irrefl h_symm 261 10000 hn hno u v 7 50 (by omega) (by omega)
        have heq := ht_nem_poly_eq (n : Int) (unionSize adj u v : Int) (totalOrdEdges adj : Int) (unionOrdEdges adj u v : Int)
        grind
      -- Pull sumFin_add & sumFin_mul_left over the 4 variables (x1, x2, y1, y2)!
      have h4_split : ∀ (cA cB : Int) (FA FB : Fin n → Fin n → Fin n → Fin n → Int),
          sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => cA * FA x1 x2 y1 y2 + cB * FB x1 x2 y1 y2)))) =
          cA * sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => FA x1 x2 y1 y2)))) +
          cB * sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => FB x1 x2 y1 y2)))) := by
        intro cA cB FA FB
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]; apply sumFin_congr; intro x1
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]; apply sumFin_congr; intro x2
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]; apply sumFin_congr; intro y1
        rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
      have hmatch : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
          (W_nea_nat : Int) * (if adj u z && !adj v z then (1 : Int) else 0) *
            (400000 * ((if adj y1 y2 then (1 : Int) else 0) * (if adj u y1 || adj v y1 then 1 else 0) * (if adj u y2 || adj v y2 then 1 else 0))
            + (1210000 - 4400000 * (if adj u x1 || adj v x1 then (1 : Int) else 0) + 4000000 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)) * (if adj y1 y2 then 1 else 0)
            + (-252648 + 918720 * (if adj u x1 || adj v x1 then 1 else 0) - 918720 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)))
          + (W_nem_nat : Int) * (if adj u z && adj v z then (1 : Int) else 0) *
            (14000000 * ((if adj y1 y2 then (1 : Int) else 0) * (if adj u y1 || adj v y1 then 1 else 0) * (if adj u y2 || adj v y2 then 1 else 0))
            + (32490000 - 114000000 * (if adj u x1 || adj v x1 then (1 : Int) else 0) + 100000000 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)) * (if adj y1 y2 then 1 else 0)
            + (-6783912 + 23803200 * (if adj u x1 || adj v x1 then 1 else 0) - 23803200 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0))))))) =
          ((W_nea_nat : Int) * (if adj u z && !adj v z then (1 : Int) else 0)) *
            (let s : Int := (unionSize adj u v : Int); let N : Int := (n : Int)
             let E : Int := (totalOrdEdges adj : Int); let EU : Int := (unionOrdEdges adj u v : Int)
             400000 * (N * N * EU) + (1210000 * N * N + (-4400000) * N * s + 4000000 * s * s) * E +
             ((-252648) * N * N + 918720 * N * s + (-918720) * s * s) * N * N)
          + ((W_nem_nat : Int) * (if adj u z && adj v z then (1 : Int) else 0)) *
            (let s : Int := (unionSize adj u v : Int); let N : Int := (n : Int)
             let E : Int := (totalOrdEdges adj : Int); let EU : Int := (unionOrdEdges adj u v : Int)
             14000000 * (N * N * EU) + (32490000 * N * N + (-114000000) * N * s + 100000000 * s * s) * E +
             ((-6783912) * N * N + 23803200 * N * s + (-23803200) * s * s) * N * N) := by
        rw [h4_split]
        have h1 := hquad_sum 400000 1210000 (-4400000) 4000000 (-252648) 918720 (-918720)
        have h2 := hquad_sum 14000000 32490000 (-114000000) 100000000 (-6783912) 23803200 (-23803200)
        have hc1 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
            400000 * ((if adj y1 y2 then (1 : Int) else 0) * (if adj u y1 || adj v y1 then 1 else 0) * (if adj u y2 || adj v y2 then 1 else 0))
            + (1210000 - 4400000 * (if adj u x1 || adj v x1 then (1 : Int) else 0) + 4000000 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)) * (if adj y1 y2 then 1 else 0)
            + (-252648 + 918720 * (if adj u x1 || adj v x1 then 1 else 0) - 918720 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)))))) =
            sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
              let inU (w : Fin n) : Int := if inUnion adj u v w then 1 else 0
              let ux1 := inU x1; let ux2 := inU x2
              let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
              400000 * uy + (1210000 + (-4400000) * ux1 + 4000000 * ux1 * ux2) * axy + ((-252648) + 918720 * ux1 + (-918720) * ux1 * ux2))))) := by
          apply sumFin_congr; intro x1; apply sumFin_congr; intro x2
          apply sumFin_congr; intro y1; apply sumFin_congr; intro y2
          unfold inUnion; grind
        have hc2 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
            14000000 * ((if adj y1 y2 then (1 : Int) else 0) * (if adj u y1 || adj v y1 then 1 else 0) * (if adj u y2 || adj v y2 then 1 else 0))
            + (32490000 - 114000000 * (if adj u x1 || adj v x1 then (1 : Int) else 0) + 100000000 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)) * (if adj y1 y2 then 1 else 0)
            + (-6783912 + 23803200 * (if adj u x1 || adj v x1 then 1 else 0) - 23803200 * (if adj u x1 || adj v x1 then 1 else 0) * (if adj u x2 || adj v x2 then 1 else 0)))))) =
            sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
              let inU (w : Fin n) : Int := if inUnion adj u v w then 1 else 0
              let ux1 := inU x1; let ux2 := inU x2
              let axy := if adj y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
              14000000 * uy + (32490000 + (-114000000) * ux1 + 100000000 * ux1 * ux2) * axy + ((-6783912) + 23803200 * ux1 + (-23803200) * ux1 * ux2))))) := by
          apply sumFin_congr; intro x1; apply sumFin_congr; intro x2
          apply sumFin_congr; intro y1; apply sumFin_congr; intro y2
          unfold inUnion; grind
        rw [hc1, hc2, h1, h2]
      rw [hmatch]
      exact Int.add_nonneg (Int.mul_nonneg ha_nn hnea_nn) (Int.mul_nonneg hm_nn hnem_nn)
    · -- Edge (u, v): for every (x1, x2, z), weight ≥ 0 and ∑_{y1, y2} f_r ≥ 0 by edge_R1_nonneg!
      simp only [↓reduceIte]
      apply sumFin_nonneg; intro x1
      apply sumFin_nonneg; intro x2
      -- Swap z out past (y1, y2)!
      have hsw : sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
          let f_r : Int := 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) - 2088
          (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adj u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) * f_r))) =
          sumFin (fun z =>
            ((W_R1_nat : Int) + (W_R1e_nat : Int) * (if adj u z then 1 else 0) + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0)) *
            sumFin (fun y1 => sumFin (fun y2 =>
              10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then (1 : Int) else 0) - 2088))) := by
        have s1 : ∀ y1, sumFin (fun y2 => sumFin (fun z =>
            let f_r : Int := 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) - 2088
            (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adj u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) * f_r)) =
            sumFin (fun z => sumFin (fun y2 =>
            let f_r : Int := 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) - 2088
            (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adj u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) * f_r)) :=
          fun _ => sumFin_swap _
        rw [sumFin_congr _ _ s1, sumFin_swap]
        apply sumFin_congr; intro z
        rw [← sumFin_mul_left]; apply sumFin_congr; intro y1
        rw [← sumFin_mul_left]; apply sumFin_congr; intro y2
        grind
      rw [hsw]
      apply sumFin_nonneg; intro z
      have hw_nn : 0 ≤ (W_R1_nat : Int) + (W_R1e_nat : Int) * (if adj u z then 1 else 0) + (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) := by
        have h1 : 0 ≤ (W_R1_nat : Int) := Int.natCast_nonneg _
        have h2 : 0 ≤ (W_R1e_nat : Int) * (if adj u z then 1 else 0) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by cases adj u z <;> omega)
        have h3 : 0 ≤ (W_R1r_nat : Int) * (if adj x1 x2 then 1 else 0) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (by cases adj x1 x2 <;> omega)
        omega
      have hR1_eq : sumFin (fun y1 => sumFin (fun y2 =>
          10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then (1 : Int) else 0) - 2088)) =
          10000 * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int)) - 2088 * (n : Int) * (n : Int) := by
        unfold totalOrdEdges crossEdgesUV
        rw [sumFin_natCast, sumFin_natCast, ← sumFin_sub, ← sumFin_mul_left]
        have hsub : ∀ y1 : Fin n,
            sumFin (fun y2 => 10000 * (if adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then (1 : Int) else 0) - 2088) =
            10000 * ((sumFinNat (fun y2 => if adj y1 y2 then 1 else 0) : Int) -
              (sumFinNat (fun y2 => if adj y1 y2 && ((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) then 1 else 0) : Int)) - (n : Int) * 2088 := by
          intro y1
          rw [sumFin_sub, sumFin_mul_left, sumFin_const, sumFin_natCast, sumFin_natCast, ← sumFin_sub]
          congr 2; apply sumFin_congr; intro y2
          cases adj y1 y2 <;> cases ((adj u y1 && adj v y2) || (adj u y2 && adj v y1)) <;> simp
        rw [sumFin_congr _ _ hsub, sumFin_sub, sumFin_const]; grind
      rw [hR1_eq]
      have hR1 := edge_R1_nonneg adj h_irrefl h_symm h_tf 261 10000 (by omega) hn hno u v huv
      exact Int.mul_nonneg hw_nn (by grind)
  exact Int.add_nonneg hpart1 hpart2

end Erdos128
