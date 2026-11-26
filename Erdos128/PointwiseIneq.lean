module
public import Erdos128.Basic
public import Erdos128.Concavity

@[expose] public section

namespace Erdos128

/-- Square of any integer is nonnegative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- Degree of vertex `u` as a `Nat`. -/
def degNat {n : Nat} (adj : Fin n → Fin n → Bool) (u : Fin n) : Nat :=
  sumFinNat (fun x => if adj u x then 1 else 0)

/-- Total ordered edge count `E_ord = ∑_{x, y} 1_{x~y}` as a `Nat`. -/
def totalOrdEdges {n : Nat} (adj : Fin n → Fin n → Bool) : Nat :=
  sumFinNat (fun x => sumFinNat (fun y => if adj x y then 1 else 0))

/-- Ordered edge count between disjoint neighborhoods `N(u)` and `N(v)` (for an edge `u ~ v`). -/
def crossEdgesUV {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) : Nat :=
  sumFinNat (fun x => sumFinNat (fun y =>
    if adj x y && ((adj u x && adj v y) || (adj u y && adj v x)) then 1 else 0))

/-- Union neighborhood indicator `U(u, v, x) := adj u x || adj v x`. -/
def inUnion {n : Nat} (adj : Fin n → Fin n → Bool) (u v x : Fin n) : Bool :=
  adj u x || adj v x

/-- Size `|N(u) ∪ N(v)|` as a `Nat`. -/
def unionSize {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) : Nat :=
  sumFinNat (fun x => if inUnion adj u v x then 1 else 0)

/-- Ordered edge count inside `U = N(u) ∪ N(v)`. -/
def unionOrdEdges {n : Nat} (adj : Fin n → Fin n → Bool) (u v : Fin n) : Nat :=
  sumFinNat (fun x => sumFinNat (fun y =>
    if adj x y && inUnion adj u v x && inUnion adj u v y then 1 else 0))

/-- Helper: `sumFinNat (fun x => if P x then c else 0) = c * sumFinNat (fun x => if P x then 1 else 0)`. -/
theorem sumFinNat_ite_const {n : Nat} (P : Fin n → Bool) (c : Nat) :
    sumFinNat (fun x => if P x then c else 0) = c * sumFinNat (fun x => if P x then 1 else 0) := by
  unfold sumFinNat
  rw [← foldl_sum_mul_left_nat]
  apply foldl_sum_congr_nat
  intro x _
  cases P x <;> simp

/-- Helper: `sumFinNat (fun _ => 1) = n`. -/
theorem sumFinNat_ones (n : Nat) : sumFinNat (fun (_ : Fin n) => 1) = n := by
  unfold sumFinNat
  have hlen : ∀ l : List (Fin n), l.foldl (fun acc (_ : Fin n) => acc + 1) 0 = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons _ t ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
      rw [foldl_add_nat t (fun _ => 1) 1, ih]
      omega
  rw [hlen, List.length_finRange]

/-- AM-GM in integers: `4 * (a * b) ≤ (a + b)^2`. -/
theorem four_mul_le_sq_add (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h := int_sq_nonneg (a - b)
  grind

/-- Pure `Int` polynomial identity for `H_int` in Case 1 (`2*s ≤ N`). -/
theorem ht_id_case1 (TN TD Q P N s E EU : Int) :
    4 * TN * TD * (Q * (N * N * EU + N * (N - 2 * s) * E) - 8 * P * N * N * ((N - s) * (N - s))) +
    ((TN * N - TD * (N - 2 * s)) * (TN * N - TD * (N - 2 * s))) * (Q * E - 8 * P * N * N) =
    4 * TN * TD * Q * N * N * EU
    + (2 * TN * TD * N * (N - 2 * s) + TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s)) * Q * E
    - (16 * TN * TD * (s * s + (N - s) * (N - s)) + 8 * (TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s))) * P * N * N := by
  grind

/-- Pure `Int` polynomial identity for `H_int` in Case 2 (`2*s ≥ N`). -/
theorem ht_id_case2 (TN TD Q P N s E EU : Int) :
    4 * TN * TD * (Q * (N * N * EU) - 8 * P * N * N * (s * s)) +
    ((TN * N + TD * (N - 2 * s)) * (TN * N + TD * (N - 2 * s))) * (Q * E - 8 * P * N * N) =
    4 * TN * TD * Q * N * N * EU
    + (2 * TN * TD * N * (N - 2 * s) + TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s)) * Q * E
    - (16 * TN * TD * (s * s + (N - s) * (N - s)) + 8 * (TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s))) * P * N * N := by
  grind

/-- Helper: `sumFinNat (fun x => if P x then 1 else 0) + sumFinNat (fun x => if !P x then 1 else 0) = n`. -/
theorem sumFinNat_bool_partition {n : Nat} (P : Fin n → Bool) :
    sumFinNat (fun x => if P x then 1 else 0) + sumFinNat (fun x => if !P x then 1 else 0) = n := by
  have h : sumFinNat (fun x => if P x then 1 else 0) + sumFinNat (fun x => if !P x then 1 else 0) =
      sumFinNat (fun (_ : Fin n) => 1) := by
    unfold sumFinNat
    rw [← foldl_sum_add_nat]
    apply foldl_sum_congr_nat
    intro x _
    cases P x <;> simp
  rw [h, sumFinNat_ones]

/-- Helper: if `P` and `Q` are disjoint (`∀ x, P x = true → Q x = false`), then
    `count(P) + count(Q) + count(!P && !Q) = n`. -/
theorem sumFinNat_tri_partition {n : Nat} (P Q : Fin n → Bool)
    (hdisj : ∀ x, P x = true → Q x = false) :
    sumFinNat (fun x => if P x then 1 else 0) +
    sumFinNat (fun x => if Q x then 1 else 0) +
    sumFinNat (fun x => if !P x && !Q x then 1 else 0) = n := by
  have h : sumFinNat (fun x => if P x then 1 else 0) +
      sumFinNat (fun x => if Q x then 1 else 0) +
      sumFinNat (fun x => if !P x && !Q x then 1 else 0) =
      sumFinNat (fun (_ : Fin n) => 1) := by
    unfold sumFinNat
    rw [← foldl_sum_add_nat, ← foldl_sum_add_nat]
    apply foldl_sum_congr_nat
    intro x _
    cases hPx : P x
    · cases hQx : Q x <;> simp
    · have hQx := hdisj x hPx
      simp [hQx]
  rw [h, sumFinNat_ones]

/-- **Lemma 2a (`deg_lt_half`):** In any triangle-free graph `G` with no sparse half
    (`β > p/q > 0`), EVERY vertex `v` strictly satisfies `2 * deg(v) < n`! -/
theorem deg_lt_half {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (p q : Nat) (hp : 0 < p) (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * p * n * n < q * ordEdgesSub adj S)
    (v : Fin n) :
    2 * degNat adj v < n := by
  apply Classical.byContradiction
  intro hge
  have hD_pos : 0 < 2 * degNat adj v := by omega
  let D : Nat := 2 * degNat adj v
  let w : Fin n → Nat := fun x => if adj v x then n else 0
  have hbnd : ∀ x, w x ≤ D := by
    intro x; dsimp only [w, D]
    cases adj v x <;> simp <;> omega
  have hsum : 2 * sumFinNat w = n * D := by
    dsimp only [w, D]
    rw [sumFinNat_ite_const (adj v) n]
    change 2 * (n * degNat adj v) = n * (2 * degNat adj v)
    grind
  have hgt := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w hbnd hsum
  have hq0 : quadForm adj (fun x => (w x : Int)) = 0 := by
    unfold quadForm
    have hinner : ∀ x, sumFin (fun y => if adj x y then (w x : Int) * (w y : Int) else 0) = 0 := by
      intro x
      have hz : ∀ y, (if adj x y then (w x : Int) * (w y : Int) else 0) = 0 := by
        intro y
        cases hxy : adj x y
        · rfl
        · cases hvx : adj v x
          · simp [w, hvx]
          · have hvy : adj v y = false := h_tf v x y hvx hxy
            simp [w, hvy]
      rw [sumFin_congr _ _ hz, sumFin_const]; simp
    rw [sumFin_congr _ _ hinner, sumFin_const]; simp
  rw [hq0] at hgt
  have hpos : (0 : Int) < 2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int)) := by
    have : 0 < 2 * p * n * n * (D * D) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hp) hn) hn) (Nat.mul_pos hD_pos hD_pos)
    exact_mod_cast this
  omega

/-- **Lemma 2b (`rho_ge_8beta`):** Putting uniform half `w ≡ 1, D = 2` yields
    `8 * p * n^2 < q * totalOrdEdges adj`! -/
theorem rho_ge_8beta {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (p q : Nat) (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * p * n * n < q * ordEdgesSub adj S) :
    (8 * (p : Int) * (n : Int) * (n : Int)) < (q : Int) * (totalOrdEdges adj : Int) := by
  let D : Nat := 2
  let w : Fin n → Nat := fun _ => 1
  have hsum : 2 * sumFinNat w = n * D := by
    change 2 * sumFinNat (fun _ => 1) = n * 2
    rw [sumFinNat_ones]; omega
  have hgt := half_quadForm_gt adj h_irrefl h_symm p q hn hno D (by omega) w (fun _ => by dsimp only [w, D]; omega) hsum
  have hq : quadForm adj (fun x => (w x : Int)) = (totalOrdEdges adj : Int) := by
    unfold quadForm totalOrdEdges
    rw [sumFin_natCast]
    apply sumFin_congr; intro x
    rw [sumFin_natCast]
    apply sumFin_congr; intro y
    cases adj x y <;> simp [w]
  rw [hq] at hgt
  have h8 : 2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int)) =
      8 * (p : Int) * (n : Int) * (n : Int) := by
    dsimp only [D]; grind
  omega

/-- **Lemma 2c (`edge_R1_nonneg`):** For EVERY edge `(u, v)` (`adj u v = true`),
    `q * (totalOrdEdges - crossEdgesUV u v) ≥ 8 * p * n^2`! -/
theorem edge_R1_nonneg {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (h_tf : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (p q : Nat) (hp : 0 < p) (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * p * n * n < q * ordEdgesSub adj S)
    (u v : Fin n) (huv : adj u v = true) :
    (8 * (p : Int) * (n : Int) * (n : Int)) ≤
      (q : Int) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int)) := by
  let a1 : Nat := degNat adj u
  let a2 : Nat := degNat adj v
  have ha1 : 2 * a1 < n := deg_lt_half adj h_irrefl h_symm h_tf p q hp hn hno u
  have ha2 : 2 * a2 < n := deg_lt_half adj h_irrefl h_symm h_tf p q hp hn hno v
  have hdisj : ∀ x, adj u x = true → adj v x = false := by
    intro x hux
    have hvu : adj v u = true := by rw [h_symm]; exact huv
    exact h_tf v u x hvu hux
  let b : Nat := sumFinNat (fun x => if !adj u x && !adj v x then 1 else 0)
  have hpart : a1 + a2 + b = n := sumFinNat_tri_partition (adj u) (adj v) hdisj
  have hb_pos : 0 < b := by omega
  let D : Nat := 2 * b
  have hD_pos : 0 < D := by omega
  let c1 : Nat := n - 2 * a1
  let c2 : Nat := n - 2 * a2
  have hc1_pos : 0 < c1 := by omega
  have hc2_pos : 0 < c2 := by omega
  have hc_sum : c1 + c2 = D := by omega
  let w1 : Fin n → Nat := fun x => if adj u x then D else if adj v x then 0 else c1
  let w2 : Fin n → Nat := fun x => if adj v x then D else if adj u x then 0 else c2
  have hbnd1 : ∀ x, w1 x ≤ D := by
    intro x; dsimp only [w1]
    cases adj u x
    · cases adj v x <;> simp <;> omega
    · simp
  have hbnd2 : ∀ x, w2 x ≤ D := by
    intro x; dsimp only [w2]
    cases adj v x
    · cases adj u x <;> simp <;> omega
    · simp
  have hsum1 : 2 * sumFinNat w1 = n * D := by
    have hsplit : sumFinNat w1 = D * a1 + c1 * b := by
      have h1 : sumFinNat w1 =
          sumFinNat (fun x => if adj u x then D else 0) +
          sumFinNat (fun x => if !adj u x && !adj v x then c1 else 0) := by
        unfold sumFinNat
        rw [← foldl_sum_add_nat]
        apply foldl_sum_congr_nat
        intro x _; dsimp only [w1]
        cases hux : adj u x
        · cases hvx : adj v x <;> simp
        · have hvx := hdisj x hux; simp [hvx]
      rw [h1, sumFinNat_ite_const (adj u) D, sumFinNat_ite_const (fun x => !adj u x && !adj v x) c1]
      rfl
    rw [hsplit]
    have hD_i : (D : Int) = 2 * (b : Int) := by omega
    have hc1_i : (c1 : Int) = (n : Int) - 2 * (a1 : Int) := by omega
    have hInt : (2 * ((D : Int) * (a1 : Int) + (c1 : Int) * (b : Int))) = (n : Int) * (D : Int) := by
      grind
    exact_mod_cast hInt
  have hsum2 : 2 * sumFinNat w2 = n * D := by
    have hsplit : sumFinNat w2 = D * a2 + c2 * b := by
      have h1 : sumFinNat w2 =
          sumFinNat (fun x => if adj v x then D else 0) +
          sumFinNat (fun x => if !adj u x && !adj v x then c2 else 0) := by
        unfold sumFinNat
        rw [← foldl_sum_add_nat]
        apply foldl_sum_congr_nat
        intro x _; dsimp only [w2]
        cases hvx : adj v x
        · cases hux : adj u x <;> simp
        · have hux : adj u x = false := by
            cases h : adj u x
            · rfl
            · have := hdisj x h; simp [hvx] at this
          simp [hux]
      rw [h1, sumFinNat_ite_const (adj v) D, sumFinNat_ite_const (fun x => !adj u x && !adj v x) c2]
      rfl
    rw [hsplit]
    have hD_i : (D : Int) = 2 * (b : Int) := by omega
    have hc2_i : (c2 : Int) = (n : Int) - 2 * (a2 : Int) := by omega
    have hInt : (2 * ((D : Int) * (a2 : Int) + (c2 : Int) * (b : Int))) = (n : Int) * (D : Int) := by
      grind
    exact_mod_cast hInt
  have hgt1 := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w1 hbnd1 hsum1
  have hgt2 := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w2 hbnd2 hsum2
  -- Combine c2 * quadForm(w1) + c1 * quadForm(w2) = D * c1 * c2 * (totalOrdEdges - crossEdgesUV)!
  have hcomb : (c2 : Int) * quadForm adj (fun x => (w1 x : Int)) +
      (c1 : Int) * quadForm adj (fun x => (w2 x : Int)) =
      (D : Int) * (c1 : Int) * (c2 : Int) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int)) := by
    unfold quadForm totalOrdEdges crossEdgesUV
    rw [sumFin_natCast, sumFin_natCast, ← sumFin_sub]
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro x
    rw [sumFin_natCast, sumFin_natCast, ← sumFin_sub]
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro y
    cases hxy : adj x y
    · simp
    · have hux_not_uy : adj u x = true → adj u y = false := fun hux => h_tf u x y hux hxy
      have hvx_not_vy : adj v x = true → adj v y = false := fun hvx => h_tf v x y hvx hxy
      have hDc : (D : Int) = (c1 : Int) + (c2 : Int) := by omega
      cases hux : adj u x <;> cases hvx : adj v x <;> cases huy : adj u y <;> cases hvy : adj v y
      all_goals
        try (have h := hdisj x hux; rw [hvx] at h; cases h)
        try (have h := hdisj y huy; rw [hvy] at h; cases h)
        try (have h := hux_not_uy hux; rw [huy] at h; cases h)
        try (have h := hvx_not_vy hvx; rw [hvy] at h; cases h)
      all_goals
        simp [w1, w2, hux, hvx, huy, hvy]
        try grind
  -- Combine c2 * hgt1 + c1 * hgt2
  have hc1_p : (0 : Int) < (c1 : Int) := by omega
  have hc2_p : (0 : Int) < (c2 : Int) := by omega
  have h1 := Int.mul_lt_mul_of_pos_left hgt1 hc2_p
  have h2 := Int.mul_lt_mul_of_pos_left hgt2 hc1_p
  have hadd : (D : Int) * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) <
      (D : Int) * ((q : Int) * ((c1 : Int) * (c2 : Int)) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) := by
    have hDc : (D : Int) = (c1 : Int) + (c2 : Int) := by omega
    have hL : (D : Int) * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) =
        (c2 : Int) * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) +
        (c1 : Int) * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) := by grind
    have hR : (D : Int) * ((q : Int) * ((c1 : Int) * (c2 : Int)) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) =
        (c2 : Int) * ((q : Int) * quadForm adj (fun x => (w1 x : Int))) +
        (c1 : Int) * ((q : Int) * quadForm adj (fun x => (w2 x : Int))) := by
      grind
    omega
  have hD_p : (0 : Int) < (D : Int) := by omega
  have hcancelD := Int.lt_of_mul_lt_mul_left hadd (Int.le_of_lt hD_p)
  have hDiff_nn : 0 ≤ (totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int) := by
    unfold totalOrdEdges crossEdgesUV
    rw [sumFin_natCast, sumFin_natCast, ← sumFin_sub]
    apply sumFin_nonneg; intro x
    rw [sumFin_natCast, sumFin_natCast, ← sumFin_sub]
    apply sumFin_nonneg; intro y
    cases adj x y
    · simp
    · cases ((adj u x && adj v y) || (adj u y && adj v x)) <;> simp
  have hAMGM : 4 * ((c1 : Int) * (c2 : Int)) ≤ (D : Int) * (D : Int) := by
    have hDc : (D : Int) = (c1 : Int) + (c2 : Int) := by omega
    rw [hDc]
    exact four_mul_le_sq_add (c1 : Int) (c2 : Int)
  have hqDiff_nn : 0 ≤ (q : Int) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int)) :=
    Int.mul_nonneg (Int.natCast_nonneg q) hDiff_nn
  have hbound := Int.mul_le_mul_of_nonneg_right hAMGM hqDiff_nn
  have hD2_pos : (0 : Int) < (D : Int) * (D : Int) := Int.mul_pos hD_p hD_p
  have hfinal : ((D : Int) * (D : Int)) * (8 * (p : Int) * (n : Int) * (n : Int)) <
      ((D : Int) * (D : Int)) * ((q : Int) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) := by
    have h4 : 4 * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) <
        4 * ((q : Int) * ((c1 : Int) * (c2 : Int)) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) := by
      omega
    have hL : 4 * (2 * (p : Int) * (n : Int) * (n : Int) * ((D : Int) * (D : Int))) =
        ((D : Int) * (D : Int)) * (8 * (p : Int) * (n : Int) * (n : Int)) := by grind only
    have hR : 4 * ((q : Int) * ((c1 : Int) * (c2 : Int)) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) =
        (4 * ((c1 : Int) * (c2 : Int))) * ((q : Int) * ((totalOrdEdges adj : Int) - (crossEdgesUV adj u v : Int))) := by grind only
    omega
  exact Int.le_of_lt (Int.lt_of_mul_lt_mul_left hfinal (Int.le_of_lt hD2_pos))

/-- **Lemma 2d (`nonedge_Ht_nonneg`):** Universal Symmetric AM-GM Subset Inequality!
    For ANY pair `(u, v)` and ANY rational parameter `t = tn / td` (`tn, td > 0`),
    the exact degree-2-in-`s` integer polynomial `H_int(u, v; tn, td)` is ALWAYS `≥ 0`! -/
theorem nonedge_Ht_nonneg {n : Nat}
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ x, adj x x = false)
    (h_symm : ∀ x y, adj x y = adj y x)
    (p q : Nat) (hn : 0 < n)
    (hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * p * n * n < q * ordEdgesSub adj S)
    (u v : Fin n) (tn td : Nat) (htn : 0 < tn) (htd : 0 < td) :
    let s : Int := (unionSize adj u v : Int)
    let N : Int := (n : Int)
    let EU : Int := (unionOrdEdges adj u v : Int)
    let E : Int := (totalOrdEdges adj : Int)
    let TN : Int := (tn : Int)
    let TD : Int := (td : Int)
    let Q : Int := (q : Int)
    let P : Int := (p : Int)
    0 ≤ 4 * TN * TD * Q * N * N * EU
      + (2 * TN * TD * N * (N - 2 * s) + TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s)) * Q * E
      - (16 * TN * TD * (s * s + (N - s) * (N - s)) + 8 * (TN * TN * N * N + TD * TD * (N - 2 * s) * (N - 2 * s))) * P * N * N := by
  intro s N EU E TN TD Q P
  have hrho : 0 ≤ Q * E - 8 * P * N * N := by
    have := rho_ge_8beta adj h_irrefl h_symm p q hn hno
    dsimp only [Q, E, P, N]; omega
  have htn_nn : 0 ≤ 4 * TN * TD := by
    have : 0 < 4 * tn * td := Nat.mul_pos (Nat.mul_pos (by omega) htn) htd
    dsimp only [TN, TD]; exact_mod_cast Nat.le_of_lt this
  let sNat : Nat := unionSize adj u v
  let bNat : Nat := sumFinNat (fun x => if !inUnion adj u v x then 1 else 0)
  have hpart : sNat + bNat = n := sumFinNat_bool_partition (inUnion adj u v)
  by_cases hle : 2 * sNat ≤ n
  · -- Case 1: 2 * s ≤ n
    have hb_pos : 0 < bNat := by omega
    let D : Nat := 2 * bNat
    have hD_pos : 0 < D := by omega
    let c : Nat := n - 2 * sNat
    let w1 : Fin n → Nat := fun x => if inUnion adj u v x then D else c
    let w0 : Fin n → Nat := fun x => if inUnion adj u v x then 0 else n
    have hbnd1 : ∀ x, w1 x ≤ D := by
      intro x; dsimp only [w1]; cases inUnion adj u v x <;> simp <;> omega
    have hbnd0 : ∀ x, w0 x ≤ D := by
      intro x; dsimp only [w0]; cases inUnion adj u v x <;> simp <;> omega
    have hsum1 : 2 * sumFinNat w1 = n * D := by
      have hs : sumFinNat w1 = D * sNat + c * bNat := by
        have h1 : sumFinNat w1 =
            sumFinNat (fun x => if inUnion adj u v x then D else 0) +
            sumFinNat (fun x => if !inUnion adj u v x then c else 0) := by
          unfold sumFinNat
          rw [← foldl_sum_add_nat]
          apply foldl_sum_congr_nat; intro x _
          dsimp only [w1]; cases inUnion adj u v x <;> simp
        rw [h1, sumFinNat_ite_const (inUnion adj u v) D, sumFinNat_ite_const (fun x => !inUnion adj u v x) c]
        rfl
      rw [hs]
      have hD_i : (D : Int) = 2 * (bNat : Int) := by omega
      have hc_i : (c : Int) = (n : Int) - 2 * (sNat : Int) := by omega
      have hInt : (2 * ((D : Int) * (sNat : Int) + (c : Int) * (bNat : Int))) = (n : Int) * (D : Int) := by
        grind
      exact_mod_cast hInt
    have hsum0 : 2 * sumFinNat w0 = n * D := by
      have hs : sumFinNat w0 = n * bNat := by
        have h1 : sumFinNat w0 = sumFinNat (fun x => if !inUnion adj u v x then n else 0) := by
          unfold sumFinNat; apply foldl_sum_congr_nat; intro x _
          dsimp only [w0]; cases inUnion adj u v x <;> simp
        rw [h1, sumFinNat_ite_const (fun x => !inUnion adj u v x) n]
      rw [hs]; dsimp only [D]; grind only
    have hgt1 := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w1 hbnd1 hsum1
    have hgt0 := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w0 hbnd0 hsum0
    have hcomb : N * quadForm adj (fun x => (w1 x : Int)) +
        (c : Int) * quadForm adj (fun x => (w0 x : Int)) =
        (D : Int) * (N * N * EU + N * (c : Int) * E) := by
      dsimp only [EU, E]
      unfold quadForm unionOrdEdges totalOrdEdges
      rw [sumFin_natCast, sumFin_natCast]
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
      rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left]
      apply sumFin_congr; intro x
      rw [sumFin_natCast, sumFin_natCast]
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left]
      rw [← sumFin_add, ← sumFin_add, ← sumFin_mul_left]
      apply sumFin_congr; intro y
      cases hxy : adj x y
      · simp
      · have hDc : (D : Int) = N + (c : Int) := by dsimp only [N]; omega
        cases hUx : inUnion adj u v x <;> cases hUy : inUnion adj u v y
        all_goals
          dsimp only [w1, w0]
          simp only [hUx, hUy, ↓reduceIte, Bool.and_false, Bool.and_true, Bool.false_eq_true]
          grind
    have hN_pos : (0 : Int) < N := by dsimp only [N]; omega
    have hc_nn : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
    have h1 := Int.mul_lt_mul_of_pos_left hgt1 hN_pos
    have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hgt0) hc_nn
    have hDc : N + (c : Int) = (D : Int) := by dsimp only [N]; omega
    have hadd : (D : Int) * (2 * P * N * N * ((D : Int) * (D : Int))) <
        (D : Int) * (Q * (N * N * EU + N * (c : Int) * E)) := by
      have hL : (D : Int) * (2 * P * N * N * ((D : Int) * (D : Int))) =
          N * (2 * P * N * N * ((D : Int) * (D : Int))) + (c : Int) * (2 * P * N * N * ((D : Int) * (D : Int))) := by grind
      have hR : (D : Int) * (Q * (N * N * EU + N * (c : Int) * E)) =
          N * (Q * quadForm adj (fun x => (w1 x : Int))) + (c : Int) * (Q * quadForm adj (fun x => (w0 x : Int))) := by
        grind
      dsimp only [P, Q, N] at h1 h2 hL hR ⊢
      omega
    have hD_p : (0 : Int) < (D : Int) := by omega
    have hF_lt := Int.lt_of_mul_lt_mul_left hadd (Int.le_of_lt hD_p)
    have hF : 0 ≤ Q * (N * N * EU + N * (N - 2 * s) * E) - 8 * P * N * N * ((N - s) * (N - s)) := by
      have hc_eq : (c : Int) = N - 2 * s := by dsimp only [N, s]; omega
      have hDb : (D : Int) = 2 * (N - s) := by dsimp only [N, s]; omega
      have h4 : 2 * P * N * N * ((D : Int) * (D : Int)) = 8 * P * N * N * ((N - s) * (N - s)) := by
        rw [hDb]; grind
      rw [hc_eq] at hF_lt
      omega
    have hterm1 : 0 ≤ 4 * TN * TD * (Q * (N * N * EU + N * (N - 2 * s) * E) - 8 * P * N * N * ((N - s) * (N - s))) :=
      Int.mul_nonneg htn_nn hF
    have hterm2 : 0 ≤ ((TN * N - TD * (N - 2 * s)) * (TN * N - TD * (N - 2 * s))) * (Q * E - 8 * P * N * N) :=
      Int.mul_nonneg (int_sq_nonneg _) hrho
    have hId := ht_id_case1 TN TD Q P N s E EU
    omega
  · -- Case 2: 2 * s > n
    have hs_pos : 0 < sNat := by omega
    let D : Nat := 2 * sNat
    have hD_pos : 0 < D := by omega
    let w2 : Fin n → Nat := fun x => if inUnion adj u v x then n else 0
    have hbnd2 : ∀ x, w2 x ≤ D := by
      intro x; dsimp only [w2, D]; cases inUnion adj u v x <;> simp <;> omega
    have hsum2 : 2 * sumFinNat w2 = n * D := by
      dsimp only [w2, D]; rw [sumFinNat_ite_const (inUnion adj u v) n]
      change 2 * (n * sNat) = n * (2 * sNat); grind only
    have hgt2 := half_quadForm_gt adj h_irrefl h_symm p q hn hno D hD_pos w2 hbnd2 hsum2
    have hq2 : quadForm adj (fun x => (w2 x : Int)) = N * N * EU := by
      dsimp only [EU, N]
      unfold quadForm unionOrdEdges
      rw [sumFin_natCast, ← sumFin_mul_left]
      apply sumFin_congr; intro x
      rw [sumFin_natCast, ← sumFin_mul_left]
      apply sumFin_congr; intro y
      cases hxy : adj x y
      · simp
      · cases hUx : inUnion adj u v x <;> cases hUy : inUnion adj u v y <;> simp [w2, hUx, hUy]
    rw [hq2] at hgt2
    have hG : 0 ≤ Q * (N * N * EU) - 8 * P * N * N * (s * s) := by
      have hDs : (D : Int) = 2 * s := by dsimp only [s]; omega
      have h4 : 2 * P * N * N * ((D : Int) * (D : Int)) = 8 * P * N * N * (s * s) := by
        rw [hDs]; grind
      dsimp only [P, Q, N] at hgt2 h4 ⊢
      omega
    have hterm1 : 0 ≤ 4 * TN * TD * (Q * (N * N * EU) - 8 * P * N * N * (s * s)) :=
      Int.mul_nonneg htn_nn hG
    have hterm2 : 0 ≤ ((TN * N + TD * (N - 2 * s)) * (TN * N + TD * (N - 2 * s))) * (Q * E - 8 * P * N * N) :=
      Int.mul_nonneg (int_sq_nonneg _) hrho
    have hId := ht_id_case2 TN TD Q P N s E EU
    omega

end Erdos128
