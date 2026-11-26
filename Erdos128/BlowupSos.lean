module
public import Erdos128.BlowupFlag

@[expose] public section

namespace Erdos128

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> decide

/-- Canonical 1-labeled 4-flag code on arbitrary adjacency `adj : Fin M → Fin M → Bool`. -/
def flagCode14Adj {M : Nat} (adj : Fin M → Fin M → Bool) (a x y z : Fin M) : Nat :=
  let bax := b2n (adj a x); let bay := b2n (adj a y); let baz := b2n (adj a z)
  let bxy := b2n (adj x y); let bxz := b2n (adj x z); let byz := b2n (adj y z)
  let c1 := bax + 2 * bay + 4 * baz + 8 * bxy + 16 * bxz + 32 * byz
  let c2 := bax + 2 * baz + 4 * bay + 8 * bxz + 16 * bxy + 32 * byz
  let c3 := bay + 2 * bax + 4 * baz + 8 * bxy + 16 * byz + 32 * bxz
  let c4 := bay + 2 * baz + 4 * bax + 8 * byz + 16 * bxy + 32 * bxz
  let c5 := baz + 2 * bax + 4 * bay + 8 * bxz + 16 * byz + 32 * bxy
  let c6 := baz + 2 * bay + 4 * bax + 8 * byz + 16 * bxz + 32 * bxy
  min (min (min c1 c2) (min c3 c4)) (min c5 c6)

/-- Canonical 3-labeled 5-flag code on arbitrary adjacency `adj : Fin M → Fin M → Bool`. -/
def flagCode35Adj {M : Nat} (adj : Fin M → Fin M → Bool) (a b c x y : Fin M) : Nat :=
  let base := b2n (adj a b) + 2 * b2n (adj a c) + 16 * b2n (adj b c) + 512 * b2n (adj x y)
  let eax := b2n (adj a x); let eay := b2n (adj a y)
  let ebx := b2n (adj b x); let eby := b2n (adj b y)
  let ecx := b2n (adj c x); let ecy := b2n (adj c y)
  let c1 := base + 4 * eax + 8 * eay + 32 * ebx + 64 * eby + 128 * ecx + 256 * ecy
  let c2 := base + 4 * eay + 8 * eax + 32 * eby + 64 * ebx + 128 * ecy + 256 * ecx
  min c1 c2

theorem flagCode14Adj_lt {M : Nat} (adj : Fin M → Fin M → Bool) (a x y z : Fin M) :
    flagCode14Adj adj a x y z < 64 := by
  unfold flagCode14Adj
  dsimp only
  have h1 := b2n_le_one (adj a x); have h2 := b2n_le_one (adj a y); have h3 := b2n_le_one (adj a z)
  have h4 := b2n_le_one (adj x y); have h5 := b2n_le_one (adj x z); have h6 := b2n_le_one (adj y z)
  omega

theorem flagCode35Adj_lt {M : Nat} (adj : Fin M → Fin M → Bool) (a b c x y : Fin M) :
    flagCode35Adj adj a b c x y < 1024 := by
  unfold flagCode35Adj
  dsimp only
  have h1 := b2n_le_one (adj a b); have h2 := b2n_le_one (adj a c); have h3 := b2n_le_one (adj b c)
  have h4 := b2n_le_one (adj x y); have h5 := b2n_le_one (adj a x); have h6 := b2n_le_one (adj a y)
  have h7 := b2n_le_one (adj b x); have h8 := b2n_le_one (adj b y); have h9 := b2n_le_one (adj c x)
  have h10 := b2n_le_one (adj c y)
  omega

/-- Signed per-7-tuple SOS inner products matching `pairBlk0..3` with exact `7 * c_int` weights. -/
def blk0Int (c1 c2 : Nat) : Int :=
  let (p0, n0, p1, n1, p2, n2, p3, n3) := blkWts0 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3) := blkWts0 c2
  35819 * ((p0 : Int) - n0) * ((q0 : Int) - m0) +
  150794 * ((p1 : Int) - n1) * ((q1 : Int) - m1) +
  440965 * ((p2 : Int) - n2) * ((q2 : Int) - m2) +
  2494156 * ((p3 : Int) - n3) * ((q3 : Int) - m3)

def blk1Int (c1 c2 : Nat) : Int :=
  let (p0, n0, p1, n1, p2, n2, p3, n3, p4, n4) := blkWts1 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3, q4, m4) := blkWts1 c2
  144886 * ((p0 : Int) - n0) * ((q0 : Int) - m0) +
  178325 * ((p1 : Int) - n1) * ((q1 : Int) - m1) +
  136703 * ((p2 : Int) - n2) * ((q2 : Int) - m2) +
  658511 * ((p3 : Int) - n3) * ((q3 : Int) - m3) +
  978663 * ((p4 : Int) - n4) * ((q4 : Int) - m4)

def blk2Int (c1 c2 : Nat) : Int :=
  let (p0, n0, p1, n1, p2, n2, p3, n3, p4, n4, p5, n5) := blkWts2 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3, q4, m4, q5, m5) := blkWts2 c2
  111076 * ((p0 : Int) - n0) * ((q0 : Int) - m0) +
  255157 * ((p1 : Int) - n1) * ((q1 : Int) - m1) +
  384412 * ((p2 : Int) - n2) * ((q2 : Int) - m2) +
  564417 * ((p3 : Int) - n3) * ((q3 : Int) - m3) +
  1708322 * ((p4 : Int) - n4) * ((q4 : Int) - m4) +
  2805089 * ((p5 : Int) - n5) * ((q5 : Int) - m5)

def blk3Int (c1 c2 : Nat) : Int :=
  let (p0, n0, p1, n1, p2, n2) := blkWts3 c1
  let (q0, m0, q1, m1, q2, m2) := blkWts3 c2
  238070 * ((p0 : Int) - n0) * ((q0 : Int) - m0) +
  463351 * ((p1 : Int) - n1) * ((q1 : Int) - m1) +
  1806567 * ((p2 : Int) - n2) * ((q2 : Int) - m2)

theorem blk0Int_eq_pairBlk0 (c1 c2 : Nat) :
    72 * blk0Int c1 c2 = 2 * (((pairBlk0 c1 c2).1 : Int) - ((pairBlk0 c1 c2).2 : Int)) := by
  unfold blk0Int pairBlk0
  grind

theorem blk1Int_eq_pairBlk1 (c1 c2 : Nat) :
    8 * blk1Int c1 c2 = 2 * (((pairBlk1 c1 c2).1 : Int) - ((pairBlk1 c1 c2).2 : Int)) := by
  unfold blk1Int pairBlk1
  grind

theorem blk2Int_eq_pairBlk2 (c1 c2 : Nat) :
    8 * blk2Int c1 c2 = 2 * (((pairBlk2 c1 c2).1 : Int) - ((pairBlk2 c1 c2).2 : Int)) := by
  unfold blk2Int pairBlk2
  grind

theorem blk3Int_eq_pairBlk3 (c1 c2 : Nat) :
    8 * blk3Int c1 c2 = 2 * (((pairBlk3 c1 c2).1 : Int) - ((pairBlk3 c1 c2).2 : Int)) := by
  unfold blk3Int pairBlk3
  grind

theorem blk0Int_comm (c1 c2 : Nat) : blk0Int c1 c2 = blk0Int c2 c1 := by
  unfold blk0Int; grind

theorem blk1Int_comm (c1 c2 : Nat) : blk1Int c1 c2 = blk1Int c2 c1 := by
  unfold blk1Int; grind

theorem blk2Int_comm (c1 c2 : Nat) : blk2Int c1 c2 = blk2Int c2 c1 := by
  unfold blk2Int; grind

theorem blk3Int_comm (c1 c2 : Nat) : blk3Int c1 c2 = blk3Int c2 c1 := by
  unfold blk3Int; grind

/-- 7-tuple Cauchy-Schwarz SOS kernel (Block 0 + Blocks 1, 2, 3). -/
def sosBlk0K7 {M : Nat} (adj : Fin M → Fin M → Bool) (a x1 x2 x3 y1 y2 y3 : Fin M) : Int :=
  blk0Int (flagCode14Adj adj a x1 x2 x3) (flagCode14Adj adj a y1 y2 y3)

def sosBlk123K7 {M : Nat} (adj : Fin M → Fin M → Bool) (a b c x1 x2 y1 y2 : Fin M) : Int :=
  if !adj a b && !adj a c && !adj b c then
    blk1Int (flagCode35Adj adj a b c x1 x2) (flagCode35Adj adj a b c y1 y2)
  else if !adj a b && !adj a c && adj b c then
    blk2Int (flagCode35Adj adj a b c x1 x2) (flagCode35Adj adj a b c y1 y2)
  else if !adj a b && adj a c && adj b c then
    blk3Int (flagCode35Adj adj a b c x1 x2) (flagCode35Adj adj a b c y1 y2)
  else 0

def sosK7 {M : Nat} (adj : Fin M → Fin M → Bool) (v0 v1 v2 v3 v4 v5 v6 : Fin M) : Int :=
  sosBlk0K7 adj v0 v1 v2 v3 v4 v5 v6 + sosBlk123K7 adj v0 v1 v2 v3 v4 v5 v6

/-- Combined Flag Algebra + Pointwise Inequalities 7-tuple kernel `K7`. -/
def K7 {M : Nat} (adj : Fin M → Fin M → Bool) (v0 v1 v2 v3 v4 v5 v6 : Fin M) : Int :=
  2 * ineqK7 adj v0 v1 v2 v3 v4 v5 v6 + sosK7 adj v0 v1 v2 v3 v4 v5 v6

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : (-x) * (-x) = x * x := by grind
    rw [← h1]
    exact Int.mul_nonneg (by omega) (by omega)

theorem sumFin3_sq_nonneg {M : Nat} (c : Int) (hc : 0 ≤ c) (f : Fin M → Fin M → Fin M → Int) :
    0 ≤ sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
          sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
            c * f x1 x2 x3 * f y1 y2 y3)))))) := by
  let S : Int := sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 => f y1 y2 y3)))
  have hinner : ∀ x1 x2 x3 : Fin M,
      sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 => c * f x1 x2 x3 * f y1 y2 y3))) =
      c * f x1 x2 x3 * S := by
    intro x1 x2 x3
    dsimp only [S]
    rw [← sumFin_mul_left]; apply sumFin_congr; intro y1
    rw [← sumFin_mul_left]; apply sumFin_congr; intro y2
    rw [← sumFin_mul_left]
  have houter : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
      sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 => c * f x1 x2 x3 * f y1 y2 y3)))))) =
      c * (S * S) := by
    have h1 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
        sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 => c * f x1 x2 x3 * f y1 y2 y3)))))) =
        sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 => c * f x1 x2 x3 * S))) := by
      apply sumFin_congr; intro x1; apply sumFin_congr; intro x2; apply sumFin_congr; intro x3
      exact hinner x1 x2 x3
    rw [h1]
    have h2 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 => c * f x1 x2 x3 * S))) =
        (c * S) * S := by
      dsimp only [S]
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x1
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x2
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x3
      grind
    rw [h2]; grind
  rw [houter]
  exact Int.mul_nonneg hc (sq_nonneg S)

theorem sumFin2_sq_nonneg {M : Nat} (c : Int) (hc : 0 ≤ c) (f : Fin M → Fin M → Int) :
    0 ≤ sumFin (fun x1 => sumFin (fun x2 =>
          sumFin (fun y1 => sumFin (fun y2 =>
            c * f x1 x2 * f y1 y2)))) := by
  let S : Int := sumFin (fun y1 => sumFin (fun y2 => f y1 y2))
  have hinner : ∀ x1 x2 : Fin M,
      sumFin (fun y1 => sumFin (fun y2 => c * f x1 x2 * f y1 y2)) = c * f x1 x2 * S := by
    intro x1 x2
    dsimp only [S]
    rw [← sumFin_mul_left]; apply sumFin_congr; intro y1
    rw [← sumFin_mul_left]
  have houter : sumFin (fun x1 => sumFin (fun x2 =>
      sumFin (fun y1 => sumFin (fun y2 => c * f x1 x2 * f y1 y2)))) =
      c * (S * S) := by
    have h1 : sumFin (fun x1 => sumFin (fun x2 =>
        sumFin (fun y1 => sumFin (fun y2 => c * f x1 x2 * f y1 y2)))) =
        sumFin (fun x1 => sumFin (fun x2 => c * f x1 x2 * S)) := by
      apply sumFin_congr; intro x1; apply sumFin_congr; intro x2; exact hinner x1 x2
    rw [h1]
    have h2 : sumFin (fun x1 => sumFin (fun x2 => c * f x1 x2 * S)) = (c * S) * S := by
      dsimp only [S]
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x1
      rw [← sumFin_mul_left]; apply sumFin_congr; intro x2
      grind
    rw [h2]; grind
  rw [houter]
  exact Int.mul_nonneg hc (sq_nonneg S)

private theorem sum6_add {M : Nat} (A B : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Int) :
    sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 =>
      A v1 v2 v3 v4 v5 v6 + B v1 v2 v3 v4 v5 v6)))))) =
    sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 =>
      A v1 v2 v3 v4 v5 v6)))))) +
    sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 =>
      B v1 v2 v3 v4 v5 v6)))))) := by
  rw [← sumFin_add]; apply sumFin_congr; intro v1
  rw [← sumFin_add]; apply sumFin_congr; intro v2
  rw [← sumFin_add]; apply sumFin_congr; intro v3
  rw [← sumFin_add]; apply sumFin_congr; intro v4
  rw [← sumFin_add]; apply sumFin_congr; intro v5
  exact sumFin_add _ _

private theorem sum4_add {M : Nat} (A B : Fin M → Fin M → Fin M → Fin M → Int) :
    sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 =>
      A v3 v4 v5 v6 + B v3 v4 v5 v6)))) =
    sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => A v3 v4 v5 v6)))) +
    sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => B v3 v4 v5 v6)))) := by
  rw [← sumFin_add]; apply sumFin_congr; intro v3
  rw [← sumFin_add]; apply sumFin_congr; intro v4
  rw [← sumFin_add]; apply sumFin_congr; intro v5
  exact sumFin_add _ _

/-- **With-replacement SOS positivity:** `0 ≤ sumFin7 (sosK7 adj)` for EVERY graph `(M, adj)`! -/
theorem sumFin7_sosK7_nonneg {M : Nat} (adj : Fin M → Fin M → Bool) :
    0 ≤ sumFin7 (sosK7 adj) := by
  unfold sosK7
  rw [sumFin7_add]
  have h0 : 0 ≤ sumFin7 (sosBlk0K7 adj) := by
    unfold sumFin7 sosBlk0K7 blk0Int
    apply sumFin_nonneg; intro a
    repeat rw [sum6_add]
    have t0 := sumFin3_sq_nonneg 35819 (by omega) (fun x1 x2 x3 =>
      ((blkWts0 (flagCode14Adj adj a x1 x2 x3)).1 : Int) - (blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.1)
    have t1 := sumFin3_sq_nonneg 150794 (by omega) (fun x1 x2 x3 =>
      ((blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.1 : Int) - (blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.2.1)
    have t2 := sumFin3_sq_nonneg 440965 (by omega) (fun x1 x2 x3 =>
      ((blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.2.2.1 : Int) - (blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.2.2.2.1)
    have t3 := sumFin3_sq_nonneg 2494156 (by omega) (fun x1 x2 x3 =>
      ((blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.2.2.2.2.1 : Int) - (blkWts0 (flagCode14Adj adj a x1 x2 x3)).2.2.2.2.2.2.2)
    exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t0 t1) t2) t3
  have h123 : 0 ≤ sumFin7 (sosBlk123K7 adj) := by
    unfold sumFin7 sosBlk123K7
    apply sumFin_nonneg; intro a
    apply sumFin_nonneg; intro b
    apply sumFin_nonneg; intro c
    split
    · unfold blk1Int
      repeat rw [sum4_add]
      have t0 := sumFin2_sq_nonneg 144886 (by omega) (fun x1 x2 =>
        ((blkWts1 (flagCode35Adj adj a b c x1 x2)).1 : Int) - (blkWts1 (flagCode35Adj adj a b c x1 x2)).2.1)
      have t1 := sumFin2_sq_nonneg 178325 (by omega) (fun x1 x2 =>
        ((blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.1 : Int) - (blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.1)
      have t2 := sumFin2_sq_nonneg 136703 (by omega) (fun x1 x2 =>
        ((blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.1 : Int) - (blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.1)
      have t3 := sumFin2_sq_nonneg 658511 (by omega) (fun x1 x2 =>
        ((blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.1 : Int) - (blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.1)
      have t4 := sumFin2_sq_nonneg 978663 (by omega) (fun x1 x2 =>
        ((blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.1 : Int) - (blkWts1 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.2)
      exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t0 t1) t2) t3) t4
    · split
      · unfold blk2Int
        repeat rw [sum4_add]
        have t0 := sumFin2_sq_nonneg 111076 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.1)
        have t1 := sumFin2_sq_nonneg 255157 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.1)
        have t2 := sumFin2_sq_nonneg 384412 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.1)
        have t3 := sumFin2_sq_nonneg 564417 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.1)
        have t4 := sumFin2_sq_nonneg 1708322 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.2.1)
        have t5 := sumFin2_sq_nonneg 2805089 (by omega) (fun x1 x2 =>
          ((blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.2.2.1 : Int) - (blkWts2 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2.2.2.2.2.2.2)
        exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg (Int.add_nonneg t0 t1) t2) t3) t4) t5
      · split
        · unfold blk3Int
          repeat rw [sum4_add]
          have t0 := sumFin2_sq_nonneg 238070 (by omega) (fun x1 x2 =>
            ((blkWts3 (flagCode35Adj adj a b c x1 x2)).1 : Int) - (blkWts3 (flagCode35Adj adj a b c x1 x2)).2.1)
          have t1 := sumFin2_sq_nonneg 463351 (by omega) (fun x1 x2 =>
            ((blkWts3 (flagCode35Adj adj a b c x1 x2)).2.2.1 : Int) - (blkWts3 (flagCode35Adj adj a b c x1 x2)).2.2.2.1)
          have t2 := sumFin2_sq_nonneg 1806567 (by omega) (fun x1 x2 =>
            ((blkWts3 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.1 : Int) - (blkWts3 (flagCode35Adj adj a b c x1 x2)).2.2.2.2.2)
          exact Int.add_nonneg (Int.add_nonneg t0 t1) t2
        · simp only [sumFin_const]
          grind
  exact Int.add_nonneg h0 h123

/-- 7-fold blow-up summation identity. -/
theorem sumFin7_blowup {n m : Nat} (hm : 0 < m)
    (F : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Int) :
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 : Fin (m * n) =>
      F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3)
        (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6)) =
    ((m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int)) * sumFin7 F := by
  unfold sumFin7
  have h6 : ∀ v0 v1 v2 v3 v4 v5 : Fin (m * n),
      sumFin (fun v6 : Fin (m * n) => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2)
        (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6)) =
      (m : Int) * sumFin (fun w6 : Fin n => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2)
        (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) w6) :=
    fun v0 v1 v2 v3 v4 v5 => sumFin_blowup hm _
  have h5 : ∀ v0 v1 v2 v3 v4 : Fin (m * n),
      sumFin (fun v5 : Fin (m * n) => sumFin (fun v6 : Fin (m * n) => F (blowupProj hm v0) (blowupProj hm v1)
        (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6))) =
      (m : Int) * ((m : Int) * sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1)
        (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) w5 w6))) := by
    intro v0 v1 v2 v3 v4
    rw [sumFin_congr _ _ (fun v5 => h6 v0 v1 v2 v3 v4 v5), sumFin_mul_left]
    rw [sumFin_blowup hm (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) w5 w6))]
  have h4 : ∀ v0 v1 v2 v3 : Fin (m * n),
      sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F (blowupProj hm v0) (blowupProj hm v1)
        (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6)))) =
      (m : Int) * ((m : Int) * ((m : Int) * sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 =>
        F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) w4 w5 w6))))) := by
    intro v0 v1 v2 v3
    rw [sumFin_congr _ _ (fun v4 => h5 v0 v1 v2 v3 v4), sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_blowup hm (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) w4 w5 w6)))]
  have h3 : ∀ v0 v1 v2 : Fin (m * n),
      sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F (blowupProj hm v0)
        (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6))))) =
      (m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * sumFin (fun w3 => sumFin (fun w4 => sumFin (fun w5 =>
        sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) w3 w4 w5 w6))))))) := by
    intro v0 v1 v2
    rw [sumFin_congr _ _ (fun v3 => h4 v0 v1 v2 v3), sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_blowup hm (fun w3 => sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) w3 w4 w5 w6))))]
  have h2 : ∀ v0 v1 : Fin (m * n),
      sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F (blowupProj hm v0)
        (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6)))))) =
      (m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * sumFin (fun w2 => sumFin (fun w3 =>
        sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) w2 w3 w4 w5 w6))))))))) := by
    intro v0 v1
    rw [sumFin_congr _ _ (fun v2 => h3 v0 v1 v2), sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_blowup hm (fun w2 => sumFin (fun w3 => sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) (blowupProj hm v1) w2 w3 w4 w5 w6)))))]
  have h1 : ∀ v0 : Fin (m * n),
      sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 =>
        F (blowupProj hm v0) (blowupProj hm v1) (blowupProj hm v2) (blowupProj hm v3) (blowupProj hm v4) (blowupProj hm v5) (blowupProj hm v6))))))) =
      (m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * ((m : Int) * sumFin (fun w1 => sumFin (fun w2 =>
        sumFin (fun w3 => sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) w1 w2 w3 w4 w5 w6))))))))))) := by
    intro v0
    rw [sumFin_congr _ _ (fun v1 => h2 v0 v1), sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_blowup hm (fun w1 => sumFin (fun w2 => sumFin (fun w3 => sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F (blowupProj hm v0) w1 w2 w3 w4 w5 w6))))))]
  rw [sumFin_congr _ _ h1, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
  rw [sumFin_blowup hm (fun w0 => sumFin (fun w1 => sumFin (fun w2 => sumFin (fun w3 => sumFin (fun w4 => sumFin (fun w5 => sumFin (fun w6 => F w0 w1 w2 w3 w4 w5 w6)))))))]
  grind

/-- **Blow-up Kernel Positivity:** `0 ≤ sumFin7 (K7 (blowupAdj hm adj))` on any counterexample! -/
theorem sumFin7_K7_blowup_nonneg {n m : Nat} (hm : 0 < m)
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * 261 * n * n < 10000 * ordEdgesSub adj S) :
    0 ≤ sumFin7 (K7 (blowupAdj hm adj)) := by
  unfold K7
  rw [sumFin7_add, sumFin7_mul_left]
  have hineq_eq : sumFin7 (ineqK7 (blowupAdj hm adj)) =
      ((m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int)) * sumFin7 (ineqK7 adj) :=
    sumFin7_blowup hm (ineqK7 adj)
  have hineq_nn : 0 ≤ sumFin7 (ineqK7 adj) := sumFin7_ineqK7_nonneg adj h_irrefl h_symm h_tf hn hno
  have hm7_nn : 0 ≤ (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) * (m : Int) := by
    have : 0 ≤ m * m * m * m * m * m * m := Nat.zero_le _
    exact_mod_cast this
  have h1 : 0 ≤ 2 * sumFin7 (ineqK7 (blowupAdj hm adj)) := by
    rw [hineq_eq]
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg hm7_nn hineq_nn)
  exact Int.add_nonneg h1 (sumFin7_sosK7_nonneg (blowupAdj hm adj))

/-- Uniform upper bound `K7 adj v0..v6 ≤ B_MAX` (`B_MAX = 10^17`). -/
def B_MAX : Int := 100000000000000000

private def le20k8 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, d, e, f, g, h, i) := t
  a ≤ 20000 && b ≤ 20000 && d ≤ 20000 && e ≤ 20000 && f ≤ 20000 && g ≤ 20000 && h ≤ 20000 && i ≤ 20000

private def le20k10 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, d, e, f, g, h, i, j, k) := t
  a ≤ 20000 && b ≤ 20000 && d ≤ 20000 && e ≤ 20000 && f ≤ 20000 &&
  g ≤ 20000 && h ≤ 20000 && i ≤ 20000 && j ≤ 20000 && k ≤ 20000

private def le20k12 (t : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, d, e, f, g, h, i, j, k, l, m) := t
  a ≤ 20000 && b ≤ 20000 && d ≤ 20000 && e ≤ 20000 && f ≤ 20000 && g ≤ 20000 &&
  h ≤ 20000 && i ≤ 20000 && j ≤ 20000 && k ≤ 20000 && l ≤ 20000 && m ≤ 20000

private def le20k6 (t : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, d, e, f, g) := t
  a ≤ 20000 && b ≤ 20000 && d ≤ 20000 && e ≤ 20000 && f ≤ 20000 && g ≤ 20000

private theorem bool_fn_ite {α : Type} (f : α → Bool) (P : Prop) [Decidable P] (a b : α)
    (ha : f a = true) (hb : f b = true) : f (if P then a else b) = true := by
  by_cases h : P <;> simp [h, ha, hb]

private theorem chkBlk0_all (c : Nat) : le20k8 (blkWts0 c) = true := by
  unfold blkWts0; repeat (any_goals apply bool_fn_ite)
  all_goals decide

private theorem chkBlk1_all (c : Nat) : le20k10 (blkWts1 c) = true := by
  unfold blkWts1; repeat (any_goals apply bool_fn_ite)
  all_goals decide

private theorem chkBlk2_all (c : Nat) : le20k12 (blkWts2 c) = true := by
  unfold blkWts2; repeat (any_goals apply bool_fn_ite)
  all_goals decide

private theorem chkBlk3_all (c : Nat) : le20k6 (blkWts3 c) = true := by
  unfold blkWts3; repeat (any_goals apply bool_fn_ite)
  all_goals decide

private theorem diff_prod_le (p n q m : Nat) (hp : p ≤ 20000) (hn : n ≤ 20000) (hq : q ≤ 20000) (hm : m ≤ 20000) :
    ((p : Int) - n) * ((q : Int) - m) ≤ 400000000 := by
  have hx : -20000 ≤ (p : Int) - n ∧ (p : Int) - n ≤ 20000 := by omega
  have hy : -20000 ≤ (q : Int) - m ∧ (q : Int) - m ≤ 20000 := by omega
  cases Int.le_total 0 ((p : Int) - n) with
  | inl hx0 =>
    have h1 : ((p : Int) - n) * ((q : Int) - m) ≤ ((p : Int) - n) * 20000 := Int.mul_le_mul_of_nonneg_left hy.2 hx0
    have h2 : ((p : Int) - n) * 20000 ≤ 20000 * 20000 := Int.mul_le_mul_of_nonneg_right hx.2 (by omega)
    omega
  | inr hx0 =>
    have h1 : (-((p : Int) - n)) * (-((q : Int) - m)) ≤ (-((p : Int) - n)) * 20000 :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (-((p : Int) - n)) * 20000 ≤ 20000 * 20000 := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hneg : (-((p : Int) - n)) * (-((q : Int) - m)) = ((p : Int) - n) * ((q : Int) - m) := by grind
    omega

theorem blk0Int_le (c1 c2 : Nat) : blk0Int c1 c2 ≤ 2000000000000000 := by
  have b1 := chkBlk0_all c1; have b2 := chkBlk0_all c2
  unfold blk0Int
  rcases e1 : blkWts0 c1 with ⟨p0, n0, p1, n1, p2, n2, p3, n3⟩
  rcases e2 : blkWts0 c2 with ⟨q0, m0, q1, m1, q2, m2, q3, m3⟩
  rw [e1] at b1; rw [e2] at b2
  unfold le20k8 at b1 b2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  rcases b1 with ⟨⟨⟨⟨⟨⟨⟨bp0, bn0⟩, bp1⟩, bn1⟩, bp2⟩, bn2⟩, bp3⟩, bn3⟩
  rcases b2 with ⟨⟨⟨⟨⟨⟨⟨bq0, bm0⟩, bq1⟩, bm1⟩, bq2⟩, bm2⟩, bq3⟩, bm3⟩
  dsimp only
  have d0 := diff_prod_le p0 n0 q0 m0 bp0 bn0 bq0 bm0
  have d1 := diff_prod_le p1 n1 q1 m1 bp1 bn1 bq1 bm1
  have d2 := diff_prod_le p2 n2 q2 m2 bp2 bn2 bq2 bm2
  have d3 := diff_prod_le p3 n3 q3 m3 bp3 bn3 bq3 bm3
  simp only [Int.mul_assoc]
  omega

theorem blk1Int_le (c1 c2 : Nat) : blk1Int c1 c2 ≤ 2000000000000000 := by
  have b1 := chkBlk1_all c1; have b2 := chkBlk1_all c2
  unfold blk1Int
  rcases e1 : blkWts1 c1 with ⟨p0, n0, p1, n1, p2, n2, p3, n3, p4, n4⟩
  rcases e2 : blkWts1 c2 with ⟨q0, m0, q1, m1, q2, m2, q3, m3, q4, m4⟩
  rw [e1] at b1; rw [e2] at b2
  unfold le20k10 at b1 b2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  rcases b1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨bp0, bn0⟩, bp1⟩, bn1⟩, bp2⟩, bn2⟩, bp3⟩, bn3⟩, bp4⟩, bn4⟩
  rcases b2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨bq0, bm0⟩, bq1⟩, bm1⟩, bq2⟩, bm2⟩, bq3⟩, bm3⟩, bq4⟩, bm4⟩
  dsimp only
  have d0 := diff_prod_le p0 n0 q0 m0 bp0 bn0 bq0 bm0
  have d1 := diff_prod_le p1 n1 q1 m1 bp1 bn1 bq1 bm1
  have d2 := diff_prod_le p2 n2 q2 m2 bp2 bn2 bq2 bm2
  have d3 := diff_prod_le p3 n3 q3 m3 bp3 bn3 bq3 bm3
  have d4 := diff_prod_le p4 n4 q4 m4 bp4 bn4 bq4 bm4
  simp only [Int.mul_assoc]
  omega

theorem blk2Int_le (c1 c2 : Nat) : blk2Int c1 c2 ≤ 3000000000000000 := by
  have b1 := chkBlk2_all c1; have b2 := chkBlk2_all c2
  unfold blk2Int
  rcases e1 : blkWts2 c1 with ⟨p0, n0, p1, n1, p2, n2, p3, n3, p4, n4, p5, n5⟩
  rcases e2 : blkWts2 c2 with ⟨q0, m0, q1, m1, q2, m2, q3, m3, q4, m4, q5, m5⟩
  rw [e1] at b1; rw [e2] at b2
  unfold le20k12 at b1 b2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  rcases b1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bp0, bn0⟩, bp1⟩, bn1⟩, bp2⟩, bn2⟩, bp3⟩, bn3⟩, bp4⟩, bn4⟩, bp5⟩, bn5⟩
  rcases b2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bq0, bm0⟩, bq1⟩, bm1⟩, bq2⟩, bm2⟩, bq3⟩, bm3⟩, bq4⟩, bm4⟩, bq5⟩, bm5⟩
  dsimp only
  have d0 := diff_prod_le p0 n0 q0 m0 bp0 bn0 bq0 bm0
  have d1 := diff_prod_le p1 n1 q1 m1 bp1 bn1 bq1 bm1
  have d2 := diff_prod_le p2 n2 q2 m2 bp2 bn2 bq2 bm2
  have d3 := diff_prod_le p3 n3 q3 m3 bp3 bn3 bq3 bm3
  have d4 := diff_prod_le p4 n4 q4 m4 bp4 bn4 bq4 bm4
  have d5 := diff_prod_le p5 n5 q5 m5 bp5 bn5 bq5 bm5
  simp only [Int.mul_assoc]
  omega

theorem blk3Int_le (c1 c2 : Nat) : blk3Int c1 c2 ≤ 2000000000000000 := by
  have b1 := chkBlk3_all c1; have b2 := chkBlk3_all c2
  unfold blk3Int
  rcases e1 : blkWts3 c1 with ⟨p0, n0, p1, n1, p2, n2⟩
  rcases e2 : blkWts3 c2 with ⟨q0, m0, q1, m1, q2, m2⟩
  rw [e1] at b1; rw [e2] at b2
  unfold le20k6 at b1 b2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  rcases b1 with ⟨⟨⟨⟨⟨bp0, bn0⟩, bp1⟩, bn1⟩, bp2⟩, bn2⟩
  rcases b2 with ⟨⟨⟨⟨⟨bq0, bm0⟩, bq1⟩, bm1⟩, bq2⟩, bm2⟩
  dsimp only
  have d0 := diff_prod_le p0 n0 q0 m0 bp0 bn0 bq0 bm0
  have d1 := diff_prod_le p1 n1 q1 m1 bp1 bn1 bq1 bm1
  have d2 := diff_prod_le p2 n2 q2 m2 bp2 bn2 bq2 bm2
  simp only [Int.mul_assoc]
  omega

theorem ineqK7_le {M : Nat} (adj : Fin M → Fin M → Bool) (u v x1 x2 y1 y2 z : Fin M) :
    ineqK7 adj u v x1 x2 y1 y2 z ≤ 40000000000000000 := by
  unfold ineqK7 W_rho1_nat W_R1_nat W_R1e_nat W_R1r_nat W_nea_nat W_nem_nat
  dsimp only
  cases adj u v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases adj u x1 || adj v x1 <;> cases adj u x2 || adj v x2 <;>
    cases adj y1 y2 <;> cases adj u y1 || adj v y1 <;> cases adj u y2 || adj v y2 <;>
    cases adj u z && !adj v z <;> cases adj u z && adj v z <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  · simp only [↓reduceIte]
    cases (adj y1 y2 && !((adj u y1 && adj v y2) || (adj u y2 && adj v y1))) <;>
    cases adj u z <;> cases adj x1 x2 <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; omega)

theorem K7_le_bound {M : Nat} (adj : Fin M → Fin M → Bool) (v0 v1 v2 v3 v4 v5 v6 : Fin M) :
    K7 adj v0 v1 v2 v3 v4 v5 v6 ≤ B_MAX := by
  unfold K7 sosK7 sosBlk0K7 sosBlk123K7 B_MAX
  have hi := ineqK7_le adj v0 v1 v2 v3 v4 v5 v6
  have h0 := blk0Int_le (flagCode14Adj adj v0 v1 v2 v3) (flagCode14Adj adj v0 v4 v5 v6)
  have h123 : (if !adj v0 v1 && !adj v0 v2 && !adj v1 v2 then
      blk1Int (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6)
    else if !adj v0 v1 && !adj v0 v2 && adj v1 v2 then
      blk2Int (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6)
    else if !adj v0 v1 && adj v0 v2 && adj v1 v2 then
      blk3Int (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6)
    else 0) ≤ 3000000000000000 := by
    split
    · have := blk1Int_le (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6); omega
    · split
      · exact blk2Int_le (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6)
      · split
        · have := blk3Int_le (flagCode35Adj adj v0 v1 v2 v3 v4) (flagCode35Adj adj v0 v1 v2 v5 v6); omega
        · omega
  omega

/-- 7-tuple accessor and induced 7-vertex graph. -/
def tup7 {M : Nat} (v0 v1 v2 v3 v4 v5 v6 : Fin M) (i : Fin 7) : Fin M :=
  match i.val with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | _ => v6

def induced7 {M : Nat} (adj : Fin M → Fin M → Bool) (v0 v1 v2 v3 v4 v5 v6 : Fin M) (i j : Fin 7) : Bool :=
  adj (tup7 v0 v1 v2 v3 v4 v5 v6 i) (tup7 v0 v1 v2 v3 v4 v5 v6 j)

theorem tup7_eta {M : Nat} (f : Fin 7 → Fin M) :
    tup7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) = f := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

/-- Adjacent transposition `swap7 k` on `Fin 7` (`k < 6`). -/
def swap7 (k : Nat) (i : Fin 7) : Fin 7 :=
  if hk : k < 6 then
    if i.val = k then ⟨k + 1, by omega⟩
    else if i.val = k + 1 then ⟨k, by omega⟩
    else i
  else i

theorem swap7_invol (k : Nat) (i : Fin 7) : swap7 k (swap7 k i) = i := by
  unfold swap7
  by_cases hk : k < 6
  · simp only [hk, ↓reduceDIte]
    by_cases h1 : i.val = k
    · simp [h1, Fin.ext_iff]
    · by_cases h2 : i.val = k + 1
      · simp [h2, Fin.ext_iff]
      · simp [h1, h2]
  · simp [hk]

theorem swap7_inj (k : Nat) (x y : Fin 7) (h : swap7 k x = swap7 k y) : x = y := by
  have h1 := congrArg (swap7 k) h
  rw [swap7_invol, swap7_invol] at h1
  exact h1

theorem sumFin7_comp_swap7 {M : Nat} (k : Nat) (G : (Fin 7 → Fin M) → Int) :
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (swap7 k i))) =
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (tup7 v0 v1 v2 v3 v4 v5 v6)) := by
  have hfun : ∀ (v0 v1 v2 v3 v4 v5 v6 : Fin M) (k : Nat),
      (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (swap7 k i)) =
      match k with
      | 0 => tup7 v1 v0 v2 v3 v4 v5 v6
      | 1 => tup7 v0 v2 v1 v3 v4 v5 v6
      | 2 => tup7 v0 v1 v3 v2 v4 v5 v6
      | 3 => tup7 v0 v1 v2 v4 v3 v5 v6
      | 4 => tup7 v0 v1 v2 v3 v5 v4 v6
      | 5 => tup7 v0 v1 v2 v3 v4 v6 v5
      | _ => tup7 v0 v1 v2 v3 v4 v5 v6 := by
    intro v0 v1 v2 v3 v4 v5 v6 k
    funext ⟨i, hi⟩
    match k with
    | 0 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | 1 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | 2 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | 3 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | 4 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | 5 => match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    | k' + 6 =>
      have hk : ¬(k' + 6 < 6) := by omega
      simp [swap7, hk]
  rw [sumFin7_congr _ _ (fun v0 v1 v2 v3 v4 v5 v6 => congrArg G (hfun v0 v1 v2 v3 v4 v5 v6 k))]
  match k with
  | 0 => exact sumFin_swap _
  | 1 => unfold sumFin7; apply sumFin_congr; intro v0; exact sumFin_swap _
  | 2 => unfold sumFin7; apply sumFin_congr; intro v0; apply sumFin_congr; intro v1; exact sumFin_swap _
  | 3 => unfold sumFin7; apply sumFin_congr; intro v0; apply sumFin_congr; intro v1; apply sumFin_congr; intro v2; exact sumFin_swap _
  | 4 => unfold sumFin7; apply sumFin_congr; intro v0; apply sumFin_congr; intro v1; apply sumFin_congr; intro v2; apply sumFin_congr; intro v3; exact sumFin_swap _
  | 5 => unfold sumFin7; apply sumFin_congr; intro v0; apply sumFin_congr; intro v1; apply sumFin_congr; intro v2; apply sumFin_congr; intro v3; apply sumFin_congr; intro v4; exact sumFin_swap _
  | _ + 6 => rfl

/-- Bubble-sort proof that EVERY bijection `p : Fin 7 → Fin 7` preserves `sumFin7`! -/
theorem sumFin7_reindex_aux {M : Nat} :
    ∀ (m : Nat), m ≤ 7 →
    ∀ (p : Fin 7 → Fin 7), (∀ x y, p x = p y → x = y) →
    (∀ i : Fin 7, m ≤ i.val → p i = i) →
    ∀ (G : (Fin 7 → Fin M) → Int),
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (p i))) =
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (tup7 v0 v1 v2 v3 v4 v5 v6)) := by
  intro m
  induction m with
  | zero =>
    intro _ p _ hfix G
    apply sumFin7_congr; intro v0 v1 v2 v3 v4 v5 v6
    congr 1; funext i; rw [hfix i (Nat.zero_le _)]
  | succ m ih =>
    intro hm p hinj hfix G
    have hval_le : ∀ (q : Fin 7 → Fin 7), (∀ x y, q x = q y → x = y) →
        (∀ i : Fin 7, m + 1 ≤ i.val → q i = i) → (q ⟨m, by omega⟩).val ≤ m := by
      intro q hq_inj hq_fix
      apply Classical.byContradiction
      intro hgt
      have hge : m + 1 ≤ (q ⟨m, by omega⟩).val := by omega
      have hfp := hq_fix (q ⟨m, by omega⟩) hge
      have heq := hq_inj (q ⟨m, by omega⟩) ⟨m, by omega⟩ hfp
      have := congrArg Fin.val heq
      simp at this; omega
    have hmove : ∀ (d : Nat) (q : Fin 7 → Fin 7),
        (∀ x y, q x = q y → x = y) →
        (∀ i : Fin 7, m + 1 ≤ i.val → q i = i) →
        (q ⟨m, by omega⟩).val + d = m →
        sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (q i))) =
        sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (tup7 v0 v1 v2 v3 v4 v5 v6)) := by
      intro d
      induction d with
      | zero =>
        intro q hq_inj hq_fix hsum
        have hqm : q ⟨m, by omega⟩ = ⟨m, by omega⟩ := Fin.ext (by omega)
        have hq_fix' : ∀ i : Fin 7, m ≤ i.val → q i = i := by
          intro i hi
          by_cases hmi : i.val = m
          · have : i = ⟨m, by omega⟩ := Fin.ext hmi
            rw [this]; exact hqm
          · exact hq_fix i (by omega)
        exact ih (by omega) q hq_inj hq_fix' G
      | succ d ihd =>
        intro q hq_inj hq_fix hsum
        let k := (q ⟨m, by omega⟩).val
        have hk6 : k < 6 := by omega
        let q' : Fin 7 → Fin 7 := fun i => swap7 k (q i)
        have hq'_inj : ∀ x y, q' x = q' y → x = y := fun x y h => hq_inj x y (swap7_inj k _ _ h)
        have hq'_fix : ∀ i : Fin 7, m + 1 ≤ i.val → q' i = i := by
          intro i hi
          dsimp only [q']
          rw [hq_fix i hi]
          unfold swap7; simp only [hk6, ↓reduceDIte]
          have h1 : i.val ≠ k := by omega
          have h2 : i.val ≠ k + 1 := by omega
          simp [h1, h2]
        have hq'_m : (q' ⟨m, by omega⟩).val = k + 1 := by
          dsimp only [q']
          unfold swap7; simp only [hk6, ↓reduceDIte]
          simp [k]
        have hstep : sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (q' i))) =
            sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (q i))) :=
          sumFin7_comp_swap7 k (fun f => G (fun i => f (q i)))
        rw [← hstep]
        exact ihd q' hq'_inj hq'_fix (by omega)
    have hle := hval_le p hinj hfix
    exact hmove (m - (p ⟨m, by omega⟩).val) p hinj hfix (by omega)

theorem sumFin7_reindex {M : Nat} (p : Fin 7 → Fin 7) (hinj : ∀ x y, p x = p y → x = y)
    (G : (Fin 7 → Fin M) → Int) :
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (p i))) =
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (tup7 v0 v1 v2 v3 v4 v5 v6)) :=
  sumFin7_reindex_aux 7 (Nat.le_refl 7) p hinj (fun i hi => by omega) G

theorem isInj7_iff_tup7_inj {M : Nat} (v0 v1 v2 v3 v4 v5 v6 : Fin M) :
    isInj7 v0 v1 v2 v3 v4 v5 v6 = true ↔
    (∀ i j : Fin 7, tup7 v0 v1 v2 v3 v4 v5 v6 i = tup7 v0 v1 v2 v3 v4 v5 v6 j → i = j) := by
  unfold isInj7
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h ⟨i, hi⟩ ⟨j, hj⟩ heq
    match i, hi, j, hj with
    | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ | 6, _, 6, _ => rfl
    | 0, _, 1, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    | 1, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    | 0, _, 2, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 2, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 0, _, 3, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 3, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 0, _, 4, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 4, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 0, _, 5, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 5, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 0, _, 6, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 6, _, 0, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 1, _, 2, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 2, _, 1, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 1, _, 3, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 3, _, 1, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 1, _, 4, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 4, _, 1, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.1.2
    | 1, _, 5, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.1.2
    | 5, _, 1, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.1.2
    | 1, _, 6, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.1.2
    | 6, _, 1, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.1.2
    | 2, _, 3, _ => exact absurd heq h.1.1.1.1.1.1.1.1.1.2
    | 3, _, 2, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.1.2
    | 2, _, 4, _ => exact absurd heq h.1.1.1.1.1.1.1.1.2
    | 4, _, 2, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.1.2
    | 2, _, 5, _ => exact absurd heq h.1.1.1.1.1.1.1.2
    | 5, _, 2, _ => exact absurd heq.symm h.1.1.1.1.1.1.1.2
    | 2, _, 6, _ => exact absurd heq h.1.1.1.1.1.1.2
    | 6, _, 2, _ => exact absurd heq.symm h.1.1.1.1.1.1.2
    | 3, _, 4, _ => exact absurd heq h.1.1.1.1.1.2
    | 4, _, 3, _ => exact absurd heq.symm h.1.1.1.1.1.2
    | 3, _, 5, _ => exact absurd heq h.1.1.1.1.2
    | 5, _, 3, _ => exact absurd heq.symm h.1.1.1.1.2
    | 3, _, 6, _ => exact absurd heq h.1.1.1.2
    | 6, _, 3, _ => exact absurd heq.symm h.1.1.1.2
    | 4, _, 5, _ => exact absurd heq h.1.1.2
    | 5, _, 4, _ => exact absurd heq.symm h.1.1.2
    | 4, _, 6, _ => exact absurd heq h.1.2
    | 6, _, 4, _ => exact absurd heq.symm h.1.2
    | 5, _, 6, _ => exact absurd heq h.2
    | 6, _, 5, _ => exact absurd heq.symm h.2
  · intro hinj
    have hne : ∀ (a b : Fin 7), a ≠ b → tup7 v0 v1 v2 v3 v4 v5 v6 a ≠ tup7 v0 v1 v2 v3 v4 v5 v6 b :=
      fun a b hab heq => hab (hinj a b heq)
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
      hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩, hne 0 4 (by decide)⟩,
      hne 0 5 (by decide)⟩, hne 0 6 (by decide)⟩, hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩,
      hne 1 4 (by decide)⟩, hne 1 5 (by decide)⟩, hne 1 6 (by decide)⟩, hne 2 3 (by decide)⟩,
      hne 2 4 (by decide)⟩, hne 2 5 (by decide)⟩, hne 2 6 (by decide)⟩, hne 3 4 (by decide)⟩,
      hne 3 5 (by decide)⟩, hne 3 6 (by decide)⟩, hne 4 5 (by decide)⟩, hne 4 6 (by decide)⟩,
      hne 5 6 (by decide)⟩

theorem sumFin7_swap_outer {M N : Nat}
    (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin N → Int) :
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => sumFin (fun p => F v0 v1 v2 v3 v4 v5 v6 p)) =
    sumFin (fun p => sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => F v0 v1 v2 v3 v4 v5 v6 p)) := by
  unfold sumFin7
  have s6 : ∀ v0 v1 v2 v3 v4 v5, sumFin (fun v6 => sumFin (fun p => F v0 v1 v2 v3 v4 v5 v6 p)) =
      sumFin (fun p => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p)) := fun _ _ _ _ _ _ => sumFin_swap _
  have s5 : ∀ v0 v1 v2 v3 v4, sumFin (fun v5 => sumFin (fun p => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))) =
      sumFin (fun p => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))) := fun _ _ _ _ _ => sumFin_swap _
  have s4 : ∀ v0 v1 v2 v3, sumFin (fun v4 => sumFin (fun p => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p)))) =
      sumFin (fun p => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p)))) := fun _ _ _ _ => sumFin_swap _
  have s3 : ∀ v0 v1 v2, sumFin (fun v3 => sumFin (fun p => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))))) =
      sumFin (fun p => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))))) := fun _ _ _ => sumFin_swap _
  have s2 : ∀ v0 v1, sumFin (fun v2 => sumFin (fun p => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p)))))) =
      sumFin (fun p => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p)))))) := fun _ _ => sumFin_swap _
  have s1 : ∀ v0, sumFin (fun v1 => sumFin (fun p => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))))))) =
      sumFin (fun p => sumFin (fun v1 => sumFin (fun v2 => sumFin (fun v3 => sumFin (fun v4 => sumFin (fun v5 => sumFin (fun v6 => F v0 v1 v2 v3 v4 v5 v6 p))))))) := fun _ => sumFin_swap _
  rw [sumFin_congr _ _ (fun v0 => sumFin_congr _ _ (fun v1 => sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => sumFin_congr _ _ (fun v4 => sumFin_congr _ _ (fun v5 => s6 v0 v1 v2 v3 v4 v5))))))]
  rw [sumFin_congr _ _ (fun v0 => sumFin_congr _ _ (fun v1 => sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => sumFin_congr _ _ (fun v4 => s5 v0 v1 v2 v3 v4)))))]
  rw [sumFin_congr _ _ (fun v0 => sumFin_congr _ _ (fun v1 => sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => s4 v0 v1 v2 v3))))]
  rw [sumFin_congr _ _ (fun v0 => sumFin_congr _ _ (fun v1 => sumFin_congr _ _ (fun v2 => s3 v0 v1 v2)))]
  rw [sumFin_congr _ _ (fun v0 => sumFin_congr _ _ (fun v1 => s2 v0 v1))]
  rw [sumFin_congr _ _ (fun v0 => s1 v0)]
  exact sumFin_swap _

theorem sumFin7_swap7 {M N : Nat}
    (F : Fin M → Fin M → Fin M → Fin M → Fin M → Fin M → Fin M →
         Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Int) :
    sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 =>
      F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)) =
    sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 => sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
      F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)) := by
  have h0 := sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p0 =>
    sumFin (fun p1 => sumFin (fun p2 => sumFin (fun p3 => sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 =>
      F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)))))))
  rw [show sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 =>
      F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)) =
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => sumFin (fun p0 => sumFin (fun p1 => sumFin (fun p2 =>
        sumFin (fun p3 => sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 =>
          F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)))))))) from rfl]
  rw [h0]
  show sumFin (fun p0 => _) = sumFin (fun p0 => sumFin (fun p1 => sumFin (fun p2 => sumFin (fun p3 =>
    sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 => sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
      F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6))))))))
  apply sumFin_congr; intro p0
  rw [sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p1 => sumFin (fun p2 => sumFin (fun p3 =>
    sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6))))))]
  apply sumFin_congr; intro p1
  rw [sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p2 => sumFin (fun p3 =>
    sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)))))]
  apply sumFin_congr; intro p2
  rw [sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p3 =>
    sumFin (fun p4 => sumFin (fun p5 => sumFin (fun p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6))))]
  apply sumFin_congr; intro p3
  rw [sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p4 =>
    sumFin (fun p5 => sumFin (fun p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)))]
  apply sumFin_congr; intro p4
  rw [sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p5 =>
    sumFin (fun p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6))]
  apply sumFin_congr; intro p5
  exact sumFin7_swap_outer (fun v0 v1 v2 v3 v4 v5 v6 p6 => F v0 v1 v2 v3 v4 v5 v6 p0 p1 p2 p3 p4 p5 p6)

/-- Count of elements in `Fin 7` avoiding a `Nodup` list `l` equals `7 - l.length`! -/
theorem sumFin7_avoid_list (l : List (Fin 7)) (hnd : l.Nodup) :
    sumFin (fun w : Fin 7 => if w ∉ l then (1 : Int) else 0) = 7 - (l.length : Int) := by
  induction l with
  | nil =>
    have : sumFin (fun (_ : Fin 7) => (1 : Int)) = 7 := by rw [sumFin_const]; rfl
    simpa using this
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have hsplit : sumFin (fun w : Fin 7 => if w ∉ (a :: t) then (1 : Int) else 0) =
        sumFin (fun w : Fin 7 => (if w ∉ t then (1 : Int) else 0) - (if w = a then (1 : Int) else 0)) := by
      apply sumFin_congr; intro w
      by_cases hwa : w = a
      · subst hwa; simp [hnd.1]
      · by_cases hwt : w ∈ t <;> simp [hwa, hwt]
    rw [hsplit, sumFin_sub, ih hnd.2, sumFin_ite_eq]
    simp only [List.length_cons]
    omega

theorem sumInj5_fin7_ones (u v : Fin 7) (huv : u ≠ v) :
    sumFin (fun v2 : Fin 7 => sumFin (fun v3 : Fin 7 => sumFin (fun v4 : Fin 7 =>
      sumFin (fun v5 : Fin 7 => sumFin (fun v6 : Fin 7 =>
        if isInj7 u v v2 v3 v4 v5 v6 then (1 : Int) else 0))))) = 120 := by
  have h6 : ∀ v2 v3 v4 v5 : Fin 7,
      let l : List (Fin 7) := [u, v, v2, v3, v4, v5]
      sumFin (fun v6 : Fin 7 => if isInj7 u v v2 v3 v4 v5 v6 then (1 : Int) else 0) =
      if l.Nodup then 1 else 0 := by
    intro v2 v3 v4 v5
    dsimp only
    by_cases hnd : [u, v, v2, v3, v4, v5].Nodup
    · simp only [hnd, ↓reduceIte]
      have hcon : sumFin (fun v6 : Fin 7 => if isInj7 u v v2 v3 v4 v5 v6 then (1 : Int) else 0) =
          sumFin (fun v6 : Fin 7 => if v6 ∉ ([u, v, v2, v3, v4, v5] : List (Fin 7)) then (1 : Int) else 0) := by
        apply sumFin_congr; intro v6
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        unfold isInj7
        have hbase : (decide (u ≠ v) && decide (u ≠ v2) && decide (u ≠ v3) && decide (u ≠ v4) && decide (u ≠ v5) &&
            decide (v ≠ v2) && decide (v ≠ v3) && decide (v ≠ v4) && decide (v ≠ v5) &&
            decide (v2 ≠ v3) && decide (v2 ≠ v4) && decide (v2 ≠ v5) &&
            decide (v3 ≠ v4) && decide (v3 ≠ v5) && decide (v4 ≠ v5)) = true := by
          simp [hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2,
                hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2.1, hnd.2.1.2.2.2,
                hnd.2.2.1.1, hnd.2.2.1.2.1, hnd.2.2.1.2.2,
                hnd.2.2.2.1.1, hnd.2.2.2.1.2, hnd.2.2.2.2.1]
        by_cases c0 : v6 = u <;> by_cases c1 : v6 = v <;> by_cases c2 : v6 = v2 <;>
        by_cases c3 : v6 = v3 <;> by_cases c4 : v6 = v4 <;> by_cases c5 : v6 = v5 <;>
        simp [c0, c1, c2, c3, c4, c5, Ne.symm,
              hnd.1.1, hnd.1.2.1, hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2,
              hnd.2.1.1, hnd.2.1.2.1, hnd.2.1.2.2.1, hnd.2.1.2.2.2,
              hnd.2.2.1.1, hnd.2.2.1.2.1, hnd.2.2.1.2.2,
              hnd.2.2.2.1.1, hnd.2.2.2.1.2, hnd.2.2.2.2.1]
      rw [hcon, sumFin7_avoid_list _ hnd]; rfl
    · simp only [hnd, ↓reduceIte]
      have hz : ∀ v6 : Fin 7, isInj7 u v v2 v3 v4 v5 v6 = false := by
        intro v6
        apply Classical.byContradiction; intro hne
        have ht : isInj7 u v v2 v3 v4 v5 v6 = true := by cases h : isInj7 u v v2 v3 v4 v5 v6 <;> simp_all
        unfold isInj7 at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        apply hnd
        simp [ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.1.1.2,
              ht.1.1.1.1.1.2,
              ht.1.1.1.1.2,
              ht.1.1.2]
      simp only [hz, Bool.false_eq_true, ↓reduceIte, sumFin_const]; rfl
  have hstep : ∀ (l : List (Fin 7)) (c : Int),
      sumFin (fun x : Fin 7 => if (x :: l).Nodup then c else 0) =
      if l.Nodup then (7 - (l.length : Int)) * c else 0 := by
    intro l c
    by_cases hnd : l.Nodup
    · simp only [hnd, ↓reduceIte]
      have hc : sumFin (fun x : Fin 7 => if (x :: l).Nodup then c else 0) =
          c * sumFin (fun x : Fin 7 => if x ∉ l then (1 : Int) else 0) := by
        rw [← sumFin_mul_left]; apply sumFin_congr; intro x
        simp only [List.nodup_cons, hnd, and_true]
        by_cases hx : x ∉ l <;> simp [hx]
      rw [hc, sumFin7_avoid_list l hnd]; exact Int.mul_comm _ _
    · simp only [hnd, ↓reduceIte]
      have hz : ∀ x : Fin 7, ¬(x :: l).Nodup := fun x h => hnd (List.nodup_cons.mp h).2
      simp only [hz, ↓reduceIte, sumFin_const]; simp
  have hperm_nd : ∀ (x : Fin 7) (l : List (Fin 7)), (l ++ [x]).Nodup ↔ (x :: l).Nodup := fun x l =>
    List.Perm.nodup_iff (List.perm_append_singleton x l)
  have h5 : ∀ v2 v3 v4 : Fin 7,
      sumFin (fun v5 : Fin 7 => if [u, v, v2, v3, v4, v5].Nodup then (1 : Int) else 0) =
      if [u, v, v2, v3, v4].Nodup then 2 else 0 := by
    intro v2 v3 v4
    have hcon : sumFin (fun v5 : Fin 7 => if [u, v, v2, v3, v4, v5].Nodup then (1 : Int) else 0) =
        sumFin (fun v5 : Fin 7 => if (v5 :: [u, v, v2, v3, v4]).Nodup then (1 : Int) else 0) := by
      apply sumFin_congr; intro v5
      have hp : [u, v, v2, v3, v4, v5].Nodup ↔ (v5 :: [u, v, v2, v3, v4]).Nodup := hperm_nd v5 [u, v, v2, v3, v4]
      by_cases h : (v5 :: [u, v, v2, v3, v4]).Nodup <;> simp [hp, h]
    rw [hcon, hstep]; simp
  have h4 : ∀ v2 v3 : Fin 7,
      sumFin (fun v4 : Fin 7 => if [u, v, v2, v3, v4].Nodup then (2 : Int) else 0) =
      if [u, v, v2, v3].Nodup then 6 else 0 := by
    intro v2 v3
    have hcon : sumFin (fun v4 : Fin 7 => if [u, v, v2, v3, v4].Nodup then (2 : Int) else 0) =
        sumFin (fun v4 : Fin 7 => if (v4 :: [u, v, v2, v3]).Nodup then (2 : Int) else 0) := by
      apply sumFin_congr; intro v4
      have hp : [u, v, v2, v3, v4].Nodup ↔ (v4 :: [u, v, v2, v3]).Nodup := hperm_nd v4 [u, v, v2, v3]
      by_cases h : (v4 :: [u, v, v2, v3]).Nodup <;> simp [hp, h]
    rw [hcon, hstep]; simp
  have h3 : ∀ v2 : Fin 7,
      sumFin (fun v3 : Fin 7 => if [u, v, v2, v3].Nodup then (6 : Int) else 0) =
      if [u, v, v2].Nodup then 24 else 0 := by
    intro v2
    have hcon : sumFin (fun v3 : Fin 7 => if [u, v, v2, v3].Nodup then (6 : Int) else 0) =
        sumFin (fun v3 : Fin 7 => if (v3 :: [u, v, v2]).Nodup then (6 : Int) else 0) := by
      apply sumFin_congr; intro v3
      have hp : [u, v, v2, v3].Nodup ↔ (v3 :: [u, v, v2]).Nodup := hperm_nd v3 [u, v, v2]
      by_cases h : (v3 :: [u, v, v2]).Nodup <;> simp [hp, h]
    rw [hcon, hstep]; simp
  have h2 : sumFin (fun v2 : Fin 7 => if [u, v, v2].Nodup then (24 : Int) else 0) = 120 := by
    have hcon : sumFin (fun v2 : Fin 7 => if [u, v, v2].Nodup then (24 : Int) else 0) =
        sumFin (fun v2 : Fin 7 => if (v2 :: [u, v]).Nodup then (24 : Int) else 0) := by
      apply sumFin_congr; intro v2
      have hp : [u, v, v2].Nodup ↔ (v2 :: [u, v]).Nodup := hperm_nd v2 [u, v]
      by_cases h : (v2 :: [u, v]).Nodup <;> simp [hp, h]
    rw [hcon, hstep]; simp [huv]
  rw [sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => sumFin_congr _ _ (fun v4 => sumFin_congr _ _ (fun v5 => h6 v2 v3 v4 v5))))]
  rw [sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => sumFin_congr _ _ (fun v4 => h5 v2 v3 v4)))]
  rw [sumFin_congr _ _ (fun v2 => sumFin_congr _ _ (fun v3 => h4 v2 v3))]
  rw [sumFin_congr _ _ h3, h2]

theorem sumInj7_fin7_ones : sumInj7 (M := 7) (fun _ _ _ _ _ _ _ => 1) = 5040 := by
  unfold sumInj7 sumFin7
  have huv : ∀ u v : Fin 7,
      sumFin (fun v2 : Fin 7 => sumFin (fun v3 : Fin 7 => sumFin (fun v4 : Fin 7 =>
        sumFin (fun v5 : Fin 7 => sumFin (fun v6 : Fin 7 =>
          if isInj7 u v v2 v3 v4 v5 v6 then (1 : Int) else 0))))) =
      if u ≠ v then 120 else 0 := by
    intro u v
    by_cases h : u = v
    · subst h
      have hz : ∀ v2 v3 v4 v5 v6 : Fin 7, isInj7 u u v2 v3 v4 v5 v6 = false := by intro _ _ _ _ _; unfold isInj7; simp
      simp only [hz, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, sumFin_const]; rfl
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      exact sumInj5_fin7_ones u v h
  rw [sumFin_congr _ _ (fun u => sumFin_congr _ _ (huv u))]
  have hv : ∀ u : Fin 7, sumFin (fun v : Fin 7 => if u ≠ v then (120 : Int) else 0) = 720 := by
    intro u
    have hc : sumFin (fun v : Fin 7 => if u ≠ v then (120 : Int) else 0) =
        120 * sumFin (fun v : Fin 7 => if v ∉ ([u] : List (Fin 7)) then (1 : Int) else 0) := by
      rw [← sumFin_mul_left]; apply sumFin_congr; intro v
      by_cases h : u = v <;> simp [h, Ne.symm]
    rw [hc, sumFin7_avoid_list [u] (by simp)]; rfl
  rw [sumFin_congr _ _ hv, sumFin_const]; rfl

/-- **Permutation Averaging Theorem:**
    `5040 * sumInj7 (K7 adj) = sumInj7 (fun v0..v6 => sumInj7 (K7 (induced7 adj v0..v6)))`! -/
theorem sumInj7_perm_avg {M : Nat} (adj : Fin M → Fin M → Bool) :
    5040 * sumInj7 (K7 adj) =
    sumInj7 (fun v0 v1 v2 v3 v4 v5 v6 => sumInj7 (M := 7) (K7 (induced7 adj v0 v1 v2 v3 v4 v5 v6))) := by
  unfold sumInj7
  have hpush : sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
      if isInj7 v0 v1 v2 v3 v4 v5 v6 then
        sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 =>
          if isInj7 p0 p1 p2 p3 p4 p5 p6 then K7 (induced7 adj v0 v1 v2 v3 v4 v5 v6) p0 p1 p2 p3 p4 p5 p6 else 0)
      else 0) =
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
        sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 =>
          if isInj7 p0 p1 p2 p3 p4 p5 p6 then
            (if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 (induced7 adj v0 v1 v2 v3 v4 v5 v6) p0 p1 p2 p3 p4 p5 p6 else 0)
          else 0)) := by
    apply sumFin7_congr; intro v0 v1 v2 v3 v4 v5 v6
    cases h : isInj7 v0 v1 v2 v3 v4 v5 v6
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
      rw [sumFin7_const]; simp
    · simp only [↓reduceIte]
  rw [hpush, sumFin7_swap7]
  have hterm : ∀ p0 p1 p2 p3 p4 p5 p6 : Fin 7,
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
        if isInj7 p0 p1 p2 p3 p4 p5 p6 then
          (if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 (induced7 adj v0 v1 v2 v3 v4 v5 v6) p0 p1 p2 p3 p4 p5 p6 else 0)
        else 0) =
      (if isInj7 p0 p1 p2 p3 p4 p5 p6 then (1 : Int) else 0) *
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 adj v0 v1 v2 v3 v4 v5 v6 else 0) := by
    intro p0 p1 p2 p3 p4 p5 p6
    cases hp : isInj7 p0 p1 p2 p3 p4 p5 p6
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
      rw [sumFin7_const]; simp
    · simp only [↓reduceIte, Int.one_mul]
      let p : Fin 7 → Fin 7 := tup7 p0 p1 p2 p3 p4 p5 p6
      have hpinj : ∀ x y, p x = p y → x = y := (isInj7_iff_tup7_inj p0 p1 p2 p3 p4 p5 p6).mp hp
      have hpsurj : ∀ y, ∃ x, p x = y := surj_of_inj_fin p hpinj
      let G : (Fin 7 → Fin M) → Int := fun f =>
        if isInj7 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) then
          K7 adj (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
        else 0
      have hlhs : sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 =>
          if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 (induced7 adj v0 v1 v2 v3 v4 v5 v6) p0 p1 p2 p3 p4 p5 p6 else 0) =
          sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => G (fun i => tup7 v0 v1 v2 v3 v4 v5 v6 (p i))) := by
        apply sumFin7_congr; intro v0 v1 v2 v3 v4 v5 v6
        dsimp only [G, p]
        have hinj_eq : isInj7 v0 v1 v2 v3 v4 v5 v6 =
            isInj7 (tup7 v0 v1 v2 v3 v4 v5 v6 p0) (tup7 v0 v1 v2 v3 v4 v5 v6 p1)
                   (tup7 v0 v1 v2 v3 v4 v5 v6 p2) (tup7 v0 v1 v2 v3 v4 v5 v6 p3)
                   (tup7 v0 v1 v2 v3 v4 v5 v6 p4) (tup7 v0 v1 v2 v3 v4 v5 v6 p5)
                   (tup7 v0 v1 v2 v3 v4 v5 v6 p6) := by
          apply Bool.eq_iff_iff.mpr
          rw [isInj7_iff_tup7_inj, isInj7_iff_tup7_inj]
          constructor
          · intro hv i j heq
            have h1 : tup7 (tup7 v0 v1 v2 v3 v4 v5 v6 p0) (tup7 v0 v1 v2 v3 v4 v5 v6 p1)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p2) (tup7 v0 v1 v2 v3 v4 v5 v6 p3)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p4) (tup7 v0 v1 v2 v3 v4 v5 v6 p5)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p6) = fun k => tup7 v0 v1 v2 v3 v4 v5 v6 (p k) :=
              tup7_eta (fun k => tup7 v0 v1 v2 v3 v4 v5 v6 (p k))
            rw [h1] at heq
            exact hpinj i j (hv (p i) (p j) heq)
          · intro hvp i j heq
            obtain ⟨a, ha⟩ := hpsurj i
            obtain ⟨b, hb⟩ := hpsurj j
            have h1 : tup7 (tup7 v0 v1 v2 v3 v4 v5 v6 p0) (tup7 v0 v1 v2 v3 v4 v5 v6 p1)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p2) (tup7 v0 v1 v2 v3 v4 v5 v6 p3)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p4) (tup7 v0 v1 v2 v3 v4 v5 v6 p5)
                (tup7 v0 v1 v2 v3 v4 v5 v6 p6) = fun k => tup7 v0 v1 v2 v3 v4 v5 v6 (p k) :=
              tup7_eta (fun k => tup7 v0 v1 v2 v3 v4 v5 v6 (p k))
            have hab := hvp a b (by rw [h1]; dsimp only; rw [ha, hb]; exact heq)
            rw [← ha, ← hb, hab]
        rw [hinj_eq]; rfl
      rw [hlhs, sumFin7_reindex p hpinj G]
      rfl
  rw [sumFin7_congr _ _ hterm]
  have hmul : sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 : Fin 7 =>
      (if isInj7 p0 p1 p2 p3 p4 p5 p6 then (1 : Int) else 0) *
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 adj v0 v1 v2 v3 v4 v5 v6 else 0)) =
      sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 : Fin 7 => if isInj7 p0 p1 p2 p3 p4 p5 p6 then (1 : Int) else 0) *
      sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 adj v0 v1 v2 v3 v4 v5 v6 else 0) := by
    let C := sumFin7 (fun v0 v1 v2 v3 v4 v5 v6 => if isInj7 v0 v1 v2 v3 v4 v5 v6 then K7 adj v0 v1 v2 v3 v4 v5 v6 else 0)
    have h1 : sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 : Fin 7 =>
        (if isInj7 p0 p1 p2 p3 p4 p5 p6 then (1 : Int) else 0) * C) =
        C * sumFin7 (fun p0 p1 p2 p3 p4 p5 p6 : Fin 7 => if isInj7 p0 p1 p2 p3 p4 p5 p6 then (1 : Int) else 0) := by
      rw [← sumFin7_mul_left]
      apply sumFin7_congr; intro p0 p1 p2 p3 p4 p5 p6; exact Int.mul_comm _ _
    rw [h1]; exact Int.mul_comm _ _
  rw [hmul]
  have h5040 := sumInj7_fin7_ones
  unfold sumInj7 at h5040
  rw [h5040]

/-- **Isomorphism Invariance of `sumInj7 (K7 H)`:**
    If `π : Fin 7 → Fin 7` is a graph isomorphism from `H'` to `H`, then `sumInj7 (K7 H) = sumInj7 (K7 H')`! -/
theorem sumInj7_K7_iso_invar (H H' : Fin 7 → Fin 7 → Bool) (π : Fin 7 → Fin 7)
    (hinj : ∀ x y, π x = π y → x = y) (hsurj : ∀ y, ∃ x, π x = y)
    (hadj : ∀ i j, H (π i) (π j) = H' i j) :
    sumInj7 (K7 H) = sumInj7 (K7 H') := by
  unfold sumInj7 sumFin7
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v0
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v1
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v2
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v3
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v4
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v5
  rw [← sumFin_perm π hinj hsurj]; apply sumFin_congr; intro v6
  have hinj_eq : isInj7 (π v0) (π v1) (π v2) (π v3) (π v4) (π v5) (π v6) =
      isInj7 v0 v1 v2 v3 v4 v5 v6 := by
    have hne : ∀ a b : Fin 7, decide (π a ≠ π b) = decide (a ≠ b) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hpi : π a ≠ π b := fun h => hab (hinj a b h)
        simp [hab, hpi]
    unfold isInj7
    simp only [hne]
  dsimp only
  rw [hinj_eq]
  have hK : K7 H (π v0) (π v1) (π v2) (π v3) (π v4) (π v5) (π v6) = K7 H' v0 v1 v2 v3 v4 v5 v6 := by
    unfold K7 ineqK7 sosK7 sosBlk0K7 sosBlk123K7 flagCode14Adj flagCode35Adj
    simp only [hadj]
  rw [hK]

end Erdos128

