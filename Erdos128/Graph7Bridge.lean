module
public import Erdos128.BlowupSos

@[expose] public section

namespace Erdos128

/-- Adjacency predicate on `Fin 7` induced by a `Graph7`. -/
def adjOfG7 (g : Graph7) (i j : Fin 7) : Bool := (gEdge g i.val j.val == 1)

def is01G7 (g : Graph7) : Prop := ∀ i j : Fin 7, gEdge g i.val j.val ≤ 1

private def chkCanonG7_01 : Bool :=
  (List.range 107).all fun idx =>
    (List.range 7).all fun i =>
      (List.range 7).all fun j =>
        decide (gEdge (canonG7 idx) i j ≤ 1)

private theorem chkCanonG7_01_true : chkCanonG7_01 = true := by decide

theorem canonG7_01 (idx : Fin 107) : is01G7 (canonG7 idx.val) := by
  intro i j
  have h := chkCanonG7_01_true
  unfold chkCanonG7_01 at h
  rw [List.all_eq_true] at h
  have h1 := h idx.val (List.mem_range.mpr idx.isLt)
  rw [List.all_eq_true] at h1
  have h2 := h1 i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 j.val (List.mem_range.mpr j.isLt))

theorem canonG7_adj_eq (idx : Fin 107) (i j : Fin 7) :
    adjOfG7 (canonG7 idx.val) i j = maskAdj (canonRows7 idx.val) i j := by
  have h := checkCanonG7Match_true
  unfold checkCanonG7Match at h
  rw [List.all_eq_true] at h
  have h1 := h idx.val (List.mem_range.mpr idx.isLt)
  rw [List.all_eq_true] at h1
  have h2 := h1 i.val (List.mem_range.mpr i.isLt)
  rw [List.all_eq_true] at h2
  have h3 := h2 j.val (List.mem_range.mpr j.isLt)
  simp only [beq_iff_eq] at h3
  exact h3

theorem gEdge_symm_fin (g : Graph7) (i j : Fin 7) :
    gEdge g i.val j.val = gEdge g j.val i.val := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ => rfl

theorem b2n_adjOfG7 (g : Graph7) (h01 : is01G7 g) (i j : Fin 7) :
    b2n (adjOfG7 g i j) = gEdge g i.val j.val := by
  have h := h01 i j
  unfold b2n adjOfG7
  cases he : (gEdge g i.val j.val == 1)
  · simp only [beq_eq_false_iff_ne] at he
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [beq_iff_eq] at he
    simp only [↓reduceIte]; omega

theorem flagCode14Adj_eq (g : Graph7) (h01 : is01G7 g) (a x y z : Fin 7) :
    flagCode14Adj (adjOfG7 g) a x y z = flagCode14G g a.val x.val y.val z.val := by
  unfold flagCode14Adj flagCode14G
  simp only [b2n_adjOfG7 g h01]

theorem flagCode35Adj_eq (g : Graph7) (h01 : is01G7 g) (a b c x y : Fin 7) :
    flagCode35Adj (adjOfG7 g) a b c x y = flagCode35G g a.val b.val c.val x.val y.val := by
  unfold flagCode35Adj flagCode35G
  simp only [b2n_adjOfG7 g h01]

theorem flagCode14G_symm_xy (g : Graph7) (a x y z : Fin 7) :
    flagCode14G g a.val x.val y.val z.val = flagCode14G g a.val y.val x.val z.val := by
  unfold flagCode14G
  dsimp only
  rw [gEdge_symm_fin g y x]
  omega

theorem flagCode14G_symm_yz (g : Graph7) (a x y z : Fin 7) :
    flagCode14G g a.val x.val y.val z.val = flagCode14G g a.val x.val z.val y.val := by
  unfold flagCode14G
  dsimp only
  rw [gEdge_symm_fin g z y]
  omega

theorem flagCode35G_symm_xy (g : Graph7) (a b c x y : Fin 7) :
    flagCode35G g a.val b.val c.val x.val y.val = flagCode35G g a.val b.val c.val y.val x.val := by
  unfold flagCode35G
  dsimp only
  rw [gEdge_symm_fin g y x]
  omega

private theorem finRange4_eq : List.finRange 4 = [0, 1, 2, 3] := by decide
private theorem finRange5_eq : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
private theorem finRange6_eq : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
private theorem finRange7_eq : List.finRange 7 =
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] := by decide

private theorem ite_and_zero (a b : Bool) (x : Int) :
    (if a then (if b then x else 0) else 0) = if a && b then x else 0 := by
  cases a <;> cases b <;> rfl

private theorem bool3_swap12 (a b c : Bool) : (a && b && c) = (b && a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool3_swap23 (a b c : Bool) : (a && b && c) = (a && c && b) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Generic filter-sum lemma over `List.finRange n`. -/
theorem sumFin_filter_eq {n : Nat} (P : Fin n → Bool) (f : Fin n → Int) :
    sumFin (fun w : Fin n => if P w then f w else 0) =
    ((List.finRange n).filter P).foldl (fun acc w => acc + f w) 0 := by
  unfold sumFin
  have hgen : ∀ (l : List (Fin n)),
      l.foldl (fun acc w => acc + if P w then f w else 0) 0 =
      (l.filter P).foldl (fun acc w => acc + f w) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons, List.filter_cons, Int.zero_add]
      cases hP : P hd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [↓reduceIte, List.foldl_cons, Int.zero_add]
        rw [foldl_add_int tl _ (f hd), foldl_add_int (tl.filter P) f (f hd), ih]
  exact hgen (List.finRange n)

/-- Convert a `List (Fin 7)` of length `k` into `sumFin` over `Fin k`. -/
theorem foldl_eq_sumFin_of_list {k : Nat} (l : List (Fin 7)) (g : Fin k → Fin 7)
    (heq : l = (List.finRange k).map g) (f : Fin 7 → Int) :
    l.foldl (fun acc w => acc + f w) 0 = sumFin (fun i : Fin k => f (g i)) := by
  rw [heq]
  unfold sumFin
  have hgen : ∀ (xs : List (Fin k)) (init : Int),
      (xs.map g).foldl (fun acc w => acc + f w) init =
      xs.foldl (fun acc i => acc + f (g i)) init := by
    intro xs init
    induction xs generalizing init with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
  exact hgen (List.finRange k) 0

/-- 1. Avoid-1 map `rem6Fin : Fin 7 → Fin 6 → Fin 7` matching `rem6`! -/
def rem6Fin (a : Fin 7) (i : Fin 6) : Fin 7 :=
  let (r0, r1, r2, r3, r4, r5) := rem6 a.val
  match i.val with
  | 0 => ⟨r0 % 7, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨r1 % 7, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨r2 % 7, Nat.mod_lt _ (by omega)⟩
  | 3 => ⟨r3 % 7, Nat.mod_lt _ (by omega)⟩
  | 4 => ⟨r4 % 7, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨r5 % 7, Nat.mod_lt _ (by omega)⟩

private theorem rem6Fin_filter (a : Fin 7) :
    (List.finRange 7).filter (fun w => decide (w ≠ a)) = (List.finRange 6).map (rem6Fin a) := by
  have h : (List.finRange 7).all (fun a =>
      decide ((List.finRange 7).filter (fun w => decide (w ≠ a)) = (List.finRange 6).map (rem6Fin a))) = true := by
    decide
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h a (List.mem_finRange a))

private theorem rem6Fin_val (a : Fin 7) :
    let (r0, r1, r2, r3, r4, r5) := rem6 a.val
    (rem6Fin a 0).val = r0 ∧ (rem6Fin a 1).val = r1 ∧ (rem6Fin a 2).val = r2 ∧
    (rem6Fin a 3).val = r3 ∧ (rem6Fin a 4).val = r4 ∧ (rem6Fin a 5).val = r5 := by
  have h : (List.finRange 7).all (fun a =>
      let (r0, r1, r2, r3, r4, r5) := rem6 a.val
      (rem6Fin a 0).val == r0 && (rem6Fin a 1).val == r1 && (rem6Fin a 2).val == r2 &&
      (rem6Fin a 3).val == r3 && (rem6Fin a 4).val == r4 && (rem6Fin a 5).val == r5) = true := by
    decide
  rw [List.all_eq_true] at h
  have ha := h a (List.mem_finRange a)
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  exact ⟨ha.1.1.1.1.1, ha.1.1.1.1.2, ha.1.1.1.2, ha.1.1.2, ha.1.2, ha.2⟩

private theorem rem6Fin_inj (a : Fin 7) (i j : Fin 6) : rem6Fin a i = rem6Fin a j → i = j := by
  have h : (List.finRange 7).all (fun a =>
      (List.finRange 6).all (fun i =>
        (List.finRange 6).all (fun j =>
          !(rem6Fin a i == rem6Fin a j) || (i == j)))) = true := by decide
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_finRange a); rw [List.all_eq_true] at h1
  have h2 := h1 i (List.mem_finRange i); rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange j)
  intro heq; simp [heq] at h3; exact h3

private theorem rem6Fin_ne (a : Fin 7) (i : Fin 6) : rem6Fin a i ≠ a := by
  have h : (List.finRange 7).all (fun a =>
      (List.finRange 6).all (fun i => decide (rem6Fin a i ≠ a))) = true := by decide
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_finRange a); rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 i (List.mem_finRange i))

theorem sumFin_avoid1 (a : Fin 7) (f : Fin 7 → Int) :
    sumFin (fun w : Fin 7 => if w ≠ a then f w else 0) =
    sumFin (fun i : Fin 6 => f (rem6Fin a i)) := by
  have h1 : sumFin (fun w : Fin 7 => if w ≠ a then f w else 0) =
      sumFin (fun w : Fin 7 => if decide (w ≠ a) then f w else 0) := by
    apply sumFin_congr; intro w; simp
  rw [h1, sumFin_filter_eq, foldl_eq_sumFin_of_list _ (rem6Fin a) (rem6Fin_filter a)]

/-- Generic 3-variable strictly-ordered sum identity on `Fin 6` for symmetric `H`! -/
theorem sumFin_ord3_fin6 (H : Fin 6 → Fin 6 → Fin 6 → Int)
    (h12 : ∀ a b c, H a b c = H b a c)
    (h23 : ∀ a b c, H a b c = H a c b) :
    sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then H a b c else 0))) =
    6 * sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if decide (a.val < b.val) && decide (b.val < c.val) then H a b c else 0))) := by
  -- Partition `a ≠ b ∧ a ≠ c ∧ b ≠ c` into the 6 strict orderings!
  let ind (x y z : Fin 6) : Int := if decide (x.val < y.val) && decide (y.val < z.val) then H x y z else 0
  have hpart : ∀ a b c : Fin 6,
      (if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then H a b c else 0) =
      ind a b c + ind a c b + ind b a c + ind b c a + ind c a b + ind c b a := by
    intro a b c
    dsimp only [ind]
    have h13 : H a b c = H c b a := by rw [h12, h23, h12]
    have hcab : H a b c = H c a b := by rw [h23, h12]
    have hbca : H a b c = H b c a := by rw [h12, h23]
    have hab := h12 a b c; have hbc := h23 a b c
    by_cases e1 : a = b <;> by_cases e2 : a = c <;> by_cases e3 : b = c
    all_goals (
      try (subst e1; simp [Fin.ext_iff]; omega)
      try (subst e2; simp [Fin.ext_iff]; omega)
      try (subst e3; simp [Fin.ext_iff]; omega)
    )
    -- All 3 distinct: omega splits the 6 orderings!
    have n1 : a.val ≠ b.val := fun h => e1 (Fin.ext h)
    have n2 : a.val ≠ c.val := fun h => e2 (Fin.ext h)
    have n3 : b.val ≠ c.val := fun h => e3 (Fin.ext h)
    by_cases l1 : a.val < b.val <;> by_cases l2 : b.val < c.val <;> by_cases l3 : a.val < c.val <;>
      simp [e1, e2, e3, l1, l2, l3] <;> omega
  have hsum3_add : ∀ (A B : Fin 6 → Fin 6 → Fin 6 → Int),
      sumFin (fun a => sumFin (fun b => sumFin (fun c => A a b c + B a b c))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => A a b c))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => B a b c))) := by
    intro A B; rw [← sumFin_add]; apply sumFin_congr; intro a; rw [← sumFin_add]; apply sumFin_congr; intro b; exact sumFin_add _ _
  have h1 : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then H a b c else 0))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a c b))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind b a c))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind b c a))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c a b))) +
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c b a))) := by
    have hc : sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then H a b c else 0))) =
        sumFin (fun a => sumFin (fun b => sumFin (fun c =>
          ind a b c + ind a c b + ind b a c + ind b c a + ind c a b + ind c b a))) := by
      apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c; exact hpart a b c
    rw [hc]; repeat rw [hsum3_add]
  have s_acb : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a c b))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) := by
    apply sumFin_congr; intro a; exact sumFin_swap _
  have s_bac : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind b a c))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) := sumFin_swap _
  have s_bca : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind b c a))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) := by
    rw [sumFin_swap]; apply sumFin_congr; intro b; exact sumFin_swap _
  have s_cab : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c a b))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) := by
    have t : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c a b))) =
        sumFin (fun a => sumFin (fun c => sumFin (fun b => ind c a b))) := by
      apply sumFin_congr; intro a; exact sumFin_swap _
    rw [t, sumFin_swap]
  have s_cba : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c b a))) =
      sumFin (fun a => sumFin (fun b => sumFin (fun c => ind a b c))) := by
    have t : sumFin (fun a => sumFin (fun b => sumFin (fun c => ind c b a))) =
        sumFin (fun a => sumFin (fun c => sumFin (fun b => ind c b a))) := by
      apply sumFin_congr; intro a; exact sumFin_swap _
    rw [t, sumFin_swap]; apply sumFin_congr; intro c; exact sumFin_swap _
  rw [h1, s_acb, s_bac, s_bca, s_cab, s_cba]
  dsimp only [ind]; omega

/-- Block 0 exact 6-variable reduction on `Fin 6`! -/
theorem sumInj6_fin6_symm (H : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → Int)
    (hx12 : ∀ a b c d e f, H a b c d e f = H b a c d e f)
    (hx23 : ∀ a b c d e f, H a b c d e f = H a c b d e f)
    (hy12 : ∀ a b c d e f, H a b c d e f = H a b c e d f)
    (hy23 : ∀ a b c d e f, H a b c d e f = H a b c d f e)
    (hxy  : ∀ a b c d e f, H a b c d e f = H d e f a b c) :
    sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
      sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
        if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
           decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
           decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
           decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)
        then H x1 x2 x3 y1 y2 y3 else 0)))))) =
    72 * (H 0 1 2 3 4 5 + H 0 1 3 2 4 5 + H 0 1 4 2 3 5 + H 0 1 5 2 3 4 + H 0 2 3 1 4 5 +
          H 0 2 4 1 3 5 + H 0 2 5 1 3 4 + H 0 3 4 1 2 5 + H 0 3 5 1 2 4 + H 0 4 5 1 2 3) := by
  let disj (x1 x2 x3 y1 y2 y3 : Fin 6) : Bool :=
    decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
    decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
    decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3)
  let G (x1 x2 x3 : Fin 6) : Int :=
    sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
      if decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3) then
        (if disj x1 x2 x3 y1 y2 y3 then H x1 x2 x3 y1 y2 y3 else 0)
      else 0)))
  have hstep1 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
      sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
        if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
           decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
           decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
           decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)
        then H x1 x2 x3 y1 y2 y3 else 0)))))) =
      sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
        if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x2 ≠ x3) then G x1 x2 x3 else 0))) := by
    apply sumFin_congr; intro x1; apply sumFin_congr; intro x2; apply sumFin_congr; intro x3
    dsimp only [G, disj]
    cases hx : (decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x2 ≠ x3))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : sumFin (fun y1 : Fin 6 => sumFin (fun y2 : Fin 6 => sumFin (fun y3 : Fin 6 =>
          if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
             decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
             decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
             decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)
          then H x1 x2 x3 y1 y2 y3 else 0))) =
          sumFin (fun (_ : Fin 6) => sumFin (fun (_ : Fin 6) => sumFin (fun (_ : Fin 6) => (0 : Int)))) := by
        apply sumFin_congr; intro y1; apply sumFin_congr; intro y2; apply sumFin_congr; intro y3
        have hfalse : (decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
            decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
            decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
            decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)) = false := by
          simp only [Bool.and_eq_false_iff] at hx ⊢
          rcases hx with (h | h) | h <;> simp [h]
        rw [hfalse]; rfl
      rw [h0]; simp [sumFin_const]
    · simp only [↓reduceIte]
      apply sumFin_congr; intro y1; apply sumFin_congr; intro y2; apply sumFin_congr; intro y3
      rw [ite_and_zero]
      have heq : (decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
          decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
          decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
          decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)) =
          ((decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)) &&
           (decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
            decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
            decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true] at hx ⊢
        rcases hx with ⟨⟨h1, h2⟩, h3⟩
        constructor
        · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, d1⟩, d2⟩, d3⟩, _⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, hy1⟩, hy2⟩, hy3⟩
          exact ⟨⟨⟨hy1, hy2⟩, hy3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩⟩
        · rintro ⟨⟨⟨hy1, hy2⟩, hy3⟩, ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩⟩
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, d1⟩, d2⟩, d3⟩, h3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, hy1⟩, hy2⟩, hy3⟩
      rw [heq]
  rw [hstep1]
  have hdisj_eq : ∀ (a b c d e f : Fin 6) (a' b' c' d' e' f' : Fin 6),
      (disj a b c d e f = true ↔ disj a' b' c' d' e' f' = true) → disj a b c d e f = disj a' b' c' d' e' f' :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => Bool.eq_iff_iff.mpr h
  have hG12 : ∀ a b c, G a b c = G b a c := by
    intro a b c; dsimp only [G]
    apply sumFin_congr; intro y1; apply sumFin_congr; intro y2; apply sumFin_congr; intro y3
    have hd : disj a b c y1 y2 y3 = disj b a c y1 y2 y3 := by
      apply hdisj_eq; dsimp only [disj]; simp only [Bool.and_eq_true]
      constructor <;> rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ <;>
        exact ⟨⟨⟨⟨⟨⟨⟨⟨h4, h5⟩, h6⟩, h1⟩, h2⟩, h3⟩, h7⟩, h8⟩, h9⟩
    rw [hd, hx12]
  have hG23 : ∀ a b c, G a b c = G a c b := by
    intro a b c; dsimp only [G]
    apply sumFin_congr; intro y1; apply sumFin_congr; intro y2; apply sumFin_congr; intro y3
    have hd : disj a b c y1 y2 y3 = disj a c b y1 y2 y3 := by
      apply hdisj_eq; dsimp only [disj]; simp only [Bool.and_eq_true]
      constructor <;> rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ <;>
        exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h7⟩, h8⟩, h9⟩, h4⟩, h5⟩, h6⟩
    rw [hd, hx23]
  rw [sumFin_ord3_fin6 G hG12 hG23]
  have hGord : ∀ x1 x2 x3 : Fin 6,
      G x1 x2 x3 = 6 * sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
        if decide (y1.val < y2.val) && decide (y2.val < y3.val) then
          (if disj x1 x2 x3 y1 y2 y3 then H x1 x2 x3 y1 y2 y3 else 0)
        else 0))) := by
    intro x1 x2 x3
    apply sumFin_ord3_fin6
    · intro a b c
      have hd : disj x1 x2 x3 a b c = disj x1 x2 x3 b a c := by
        apply hdisj_eq; dsimp only [disj]; simp only [Bool.and_eq_true]
        constructor <;> rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ <;>
          exact ⟨⟨⟨⟨⟨⟨⟨⟨h2, h1⟩, h3⟩, h5⟩, h4⟩, h6⟩, h8⟩, h7⟩, h9⟩
      rw [hd, hy12]
    · intro a b c
      have hd : disj x1 x2 x3 a b c = disj x1 x2 x3 a c b := by
        apply hdisj_eq; dsimp only [disj]; simp only [Bool.and_eq_true]
        constructor <;> rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ <;>
          exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h2⟩, h4⟩, h6⟩, h5⟩, h7⟩, h9⟩, h8⟩
      rw [hd, hy23]
  -- Evaluate the small 20-term ordered sum over Fin 6!
  have hord20 : ∀ f : Fin 6 → Fin 6 → Fin 6 → Int,
      sumFin (fun a => sumFin (fun b => sumFin (fun c =>
        if decide (a.val < b.val) && decide (b.val < c.val) then f a b c else 0))) =
      f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 1 5 + f 0 2 3 + f 0 2 4 + f 0 2 5 + f 0 3 4 + f 0 3 5 + f 0 4 5 +
      f 1 2 3 + f 1 2 4 + f 1 2 5 + f 1 3 4 + f 1 3 5 + f 1 4 5 + f 2 3 4 + f 2 3 5 + f 2 4 5 + f 3 4 5 := by
    intro f
    simp only [sumFin, finRange6_eq, List.foldl_cons, List.foldl_nil]
    simp +decide only [↓reduceIte, Int.zero_add, Int.add_zero]
    omega
  rw [hord20 (fun a b c => G a b c)]
  simp only [hGord, hord20]
  dsimp only [disj]
  simp +decide only [↓reduceIte, Int.zero_add, Int.add_zero]
  -- Now only the 20 complementary pairs remain! Pair them with hxy!
  have e0 := hxy 0 1 2 3 4 5; have e1 := hxy 0 1 3 2 4 5; have e2 := hxy 0 1 4 2 3 5
  have e3 := hxy 0 1 5 2 3 4; have e4 := hxy 0 2 3 1 4 5; have e5 := hxy 0 2 4 1 3 5
  have e6 := hxy 0 2 5 1 3 4; have e7 := hxy 0 3 4 1 2 5; have e8 := hxy 0 3 5 1 2 4
  have e9 := hxy 0 4 5 1 2 3
  omega

/-- Block 0 exact bridge: `sumInj7 (sosBlk0K7 (adjOfG7 g)) = 2 * ((evalSosBlk0G g).1 - (evalSosBlk0G g).2)`. -/
theorem sumInj7_sosBlk0_eq (g : Graph7) (h01 : is01G7 g) :
    sumInj7 (sosBlk0K7 (adjOfG7 g)) =
    2 * (((evalSosBlk0G g).1 : Int) - ((evalSosBlk0G g).2 : Int)) := by
  have hone : ∀ a : Fin 7,
      sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
        sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
          if isInj7 a x1 x2 x3 y1 y2 y3 then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0)))))) =
      2 * (((evalSosBlk0One g a.val).1 : Int) - ((evalSosBlk0One g a.val).2 : Int)) := by
    intro a
    -- Pull `x1 ≠ a`, ..., `y3 ≠ a` out and replace each `Fin 7` sum by `Fin 6` via `sumFin_avoid1 a`!
    have hsplit_a : ∀ (x1 x2 x3 y1 y2 y3 : Fin 7),
        (if isInj7 a x1 x2 x3 y1 y2 y3 then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0) =
        if x1 ≠ a then if x2 ≠ a then if x3 ≠ a then if y1 ≠ a then if y2 ≠ a then if y3 ≠ a then
          (if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
              decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
              decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
              decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)
           then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0)
        else 0 else 0 else 0 else 0 else 0 else 0 := by
      intro x1 x2 x3 y1 y2 y3
      unfold isInj7
      by_cases h1 : x1 = a <;> by_cases h2 : x2 = a <;> by_cases h3 : x3 = a <;>
      by_cases h4 : y1 = a <;> by_cases h5 : y2 = a <;> by_cases h6 : y3 = a <;>
      simp [h1, h2, h3, h4, h5, h6, Ne.symm]
    have h6 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
        sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
          if isInj7 a x1 x2 x3 y1 y2 y3 then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0)))))) =
        sumFin (fun i1 : Fin 6 => sumFin (fun i2 : Fin 6 => sumFin (fun i3 : Fin 6 =>
          sumFin (fun j1 : Fin 6 => sumFin (fun j2 : Fin 6 => sumFin (fun j3 : Fin 6 =>
            if decide (i1 ≠ i2) && decide (i1 ≠ i3) && decide (i1 ≠ j1) && decide (i1 ≠ j2) && decide (i1 ≠ j3) &&
               decide (i2 ≠ i3) && decide (i2 ≠ j1) && decide (i2 ≠ j2) && decide (i2 ≠ j3) &&
               decide (i3 ≠ j1) && decide (i3 ≠ j2) && decide (i3 ≠ j3) &&
               decide (j1 ≠ j2) && decide (j1 ≠ j3) && decide (j2 ≠ j3)
            then blk0Int (flagCode14G g a.val (rem6Fin a i1).val (rem6Fin a i2).val (rem6Fin a i3).val)
                         (flagCode14G g a.val (rem6Fin a j1).val (rem6Fin a j2).val (rem6Fin a j3).val)
            else 0)))))) := by
      have hc : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun x3 =>
          sumFin (fun y1 => sumFin (fun y2 => sumFin (fun y3 =>
            if isInj7 a x1 x2 x3 y1 y2 y3 then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0)))))) =
          sumFin (fun x1 => if x1 ≠ a then sumFin (fun x2 => if x2 ≠ a then sumFin (fun x3 => if x3 ≠ a then
            sumFin (fun y1 => if y1 ≠ a then sumFin (fun y2 => if y2 ≠ a then sumFin (fun y3 => if y3 ≠ a then
              (if decide (x1 ≠ x2) && decide (x1 ≠ x3) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ y3) &&
                  decide (x2 ≠ x3) && decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ y3) &&
                  decide (x3 ≠ y1) && decide (x3 ≠ y2) && decide (x3 ≠ y3) &&
                  decide (y1 ≠ y2) && decide (y1 ≠ y3) && decide (y2 ≠ y3)
               then sosBlk0K7 (adjOfG7 g) a x1 x2 x3 y1 y2 y3 else 0)
            else 0) else 0) else 0) else 0) else 0) else 0) := by
        have hzero : ∀ (P : Prop) [Decidable P] (F : Fin 7 → Int),
            sumFin (fun w => if P then F w else 0) = if P then sumFin F else 0 := by
          intro P _ F; by_cases hP : P <;> simp [hP, sumFin_const]
        apply sumFin_congr; intro x1; rw [← hzero]; apply sumFin_congr; intro x2
        rw [← hzero, ← hzero]; apply sumFin_congr; intro x3
        rw [← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro y1
        rw [← hzero, ← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro y2
        rw [← hzero, ← hzero, ← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro y3
        exact hsplit_a x1 x2 x3 y1 y2 y3
      rw [hc]
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro i1
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro i2
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro i3
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro j1
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro j2
      rw [sumFin_avoid1 a]; apply sumFin_congr; intro j3
      have hne : ∀ u v : Fin 6, decide (rem6Fin a u ≠ rem6Fin a v) = decide (u ≠ v) := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp
        · have hru : rem6Fin a u ≠ rem6Fin a v := fun h => huv (rem6Fin_inj a u v h)
          simp [huv, hru]
      simp only [hne, sosBlk0K7, flagCode14Adj_eq g h01]
    rw [h6]
    let H (i1 i2 i3 j1 j2 j3 : Fin 6) : Int :=
      blk0Int (flagCode14G g a.val (rem6Fin a i1).val (rem6Fin a i2).val (rem6Fin a i3).val)
              (flagCode14G g a.val (rem6Fin a j1).val (rem6Fin a j2).val (rem6Fin a j3).val)
    have hsum := sumInj6_fin6_symm H
      (fun i1 i2 i3 j1 j2 j3 => by dsimp only [H]; rw [flagCode14G_symm_xy g a (rem6Fin a i1) (rem6Fin a i2) (rem6Fin a i3)])
      (fun i1 i2 i3 j1 j2 j3 => by dsimp only [H]; rw [flagCode14G_symm_yz g a (rem6Fin a i1) (rem6Fin a i2) (rem6Fin a i3)])
      (fun i1 i2 i3 j1 j2 j3 => by dsimp only [H]; rw [flagCode14G_symm_xy g a (rem6Fin a j1) (rem6Fin a j2) (rem6Fin a j3)])
      (fun i1 i2 i3 j1 j2 j3 => by dsimp only [H]; rw [flagCode14G_symm_yz g a (rem6Fin a j1) (rem6Fin a j2) (rem6Fin a j3)])
      (fun i1 i2 i3 j1 j2 j3 => by dsimp only [H]; exact blk0Int_comm _ _)
    rw [hsum]
    dsimp only [H]
    have hv := rem6Fin_val a
    unfold evalSosBlk0One addPN
    rcases hr : rem6 a.val with ⟨r0, r1, r2, r3, r4, r5⟩
    rw [hr] at hv
    dsimp only at hv ⊢
    simp only [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
    have p0 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r1 r2) (flagCode14G g a.val r3 r4 r5)
    have p1 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r1 r3) (flagCode14G g a.val r2 r4 r5)
    have p2 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r1 r4) (flagCode14G g a.val r2 r3 r5)
    have p3 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r1 r5) (flagCode14G g a.val r2 r3 r4)
    have p4 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r2 r3) (flagCode14G g a.val r1 r4 r5)
    have p5 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r2 r4) (flagCode14G g a.val r1 r3 r5)
    have p6 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r2 r5) (flagCode14G g a.val r1 r3 r4)
    have p7 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r3 r4) (flagCode14G g a.val r1 r2 r5)
    have p8 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r3 r5) (flagCode14G g a.val r1 r2 r4)
    have p9 := blk0Int_eq_pairBlk0 (flagCode14G g a.val r0 r4 r5) (flagCode14G g a.val r1 r2 r3)
    omega
  unfold sumInj7 sumFin7
  rw [sumFin_congr _ _ hone]
  simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, evalSosBlk0G, addPN]
  omega

/-- 2. Avoid-3 map `rem4Fin : Fin 7 → Fin 7 → Fin 7 → Fin 4 → Fin 7` matching `rem4Of`! -/
def rem4Fin (a b c : Fin 7) (i : Fin 4) : Fin 7 :=
  let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
  match i.val with
  | 0 => ⟨r0 % 7, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨r1 % 7, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨r2 % 7, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨r3 % 7, Nat.mod_lt _ (by omega)⟩

private theorem rem4Fin_props (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (List.finRange 7).filter (fun w => decide (w ≠ a) && decide (w ≠ b) && decide (w ≠ c)) =
      (List.finRange 4).map (rem4Fin a b c) ∧
    (∀ i j : Fin 4, rem4Fin a b c i = rem4Fin a b c j → i = j) ∧
    let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
    (rem4Fin a b c 0).val = r0 ∧ (rem4Fin a b c 1).val = r1 ∧
    (rem4Fin a b c 2).val = r2 ∧ (rem4Fin a b c 3).val = r3 := by
  have h : (List.finRange 7).all (fun a => (List.finRange 7).all (fun b => (List.finRange 7).all (fun c =>
      if decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c) then
        decide ((List.finRange 7).filter (fun w => decide (w ≠ a) && decide (w ≠ b) && decide (w ≠ c)) =
                (List.finRange 4).map (rem4Fin a b c)) &&
        ((List.finRange 4).all fun i => (List.finRange 4).all fun j =>
          !(rem4Fin a b c i == rem4Fin a b c j) || (i == j)) &&
        (let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
         (rem4Fin a b c 0).val == r0 && (rem4Fin a b c 1).val == r1 &&
         (rem4Fin a b c 2).val == r2 && (rem4Fin a b c 3).val == r3)
      else true))) = true := by decide
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_finRange a); rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_finRange b); rw [List.all_eq_true] at h2
  have h3 := h2 c (List.mem_finRange c)
  have hd : (decide (a ≠ b) && decide (a ≠ c) && decide (b ≠ c)) = true := by simp [hab, hac, hbc]
  simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  refine ⟨h3.1.1, ?_, h3.2.1.1.1, h3.2.1.1.2, h3.2.1.2, h3.2.2⟩
  intro i j heq
  have hi := h3.1.2
  rw [List.all_eq_true] at hi
  have hj := hi i (List.mem_finRange i); rw [List.all_eq_true] at hj
  have hij := hj j (List.mem_finRange j)
  simp [heq] at hij; exact hij

theorem sumFin_avoid3 (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 7 → Int) :
    sumFin (fun w : Fin 7 => if decide (w ≠ a) && decide (w ≠ b) && decide (w ≠ c) then f w else 0) =
    sumFin (fun i : Fin 4 => f (rem4Fin a b c i)) := by
  rw [sumFin_filter_eq, foldl_eq_sumFin_of_list _ (rem4Fin a b c) (rem4Fin_props a b c hab hac hbc).1]

/-- Blocks 1, 2, 3 exact 4-variable reduction on `Fin 4`! -/
theorem sumInj4_fin4_symm (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Int)
    (hx : ∀ a b c d, H a b c d = H b a c d)
    (hy : ∀ a b c d, H a b c d = H a b d c)
    (hxy : ∀ a b c d, H a b c d = H c d a b) :
    sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
      if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) &&
         decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (y1 ≠ y2)
      then H x1 x2 y1 y2 else 0)))) =
    8 * (H 0 1 2 3 + H 0 2 1 3 + H 0 3 1 2) := by
  simp only [sumFin, finRange4_eq, List.foldl_cons, List.foldl_nil]
  simp +decide only [↓reduceIte, Int.zero_add, Int.add_zero]
  -- Normalize all 24 permutations of Fin 4 to (0123), (0213), (0312)!
  have a1 : H 0 1 3 2 = H 0 1 2 3 := hy 0 1 3 2
  have a2 : H 1 0 2 3 = H 0 1 2 3 := hx 1 0 2 3
  have a3 : H 1 0 3 2 = H 0 1 2 3 := by rw [hx, hy]
  have a4 : H 2 3 0 1 = H 0 1 2 3 := hxy 2 3 0 1
  have a5 : H 2 3 1 0 = H 0 1 2 3 := by rw [hy, hxy]
  have a6 : H 3 2 0 1 = H 0 1 2 3 := by rw [hx, hxy]
  have a7 : H 3 2 1 0 = H 0 1 2 3 := by rw [hx, hy, hxy]
  have b1 : H 0 2 3 1 = H 0 2 1 3 := hy 0 2 3 1
  have b2 : H 2 0 1 3 = H 0 2 1 3 := hx 2 0 1 3
  have b3 : H 2 0 3 1 = H 0 2 1 3 := by rw [hx, hy]
  have b4 : H 1 3 0 2 = H 0 2 1 3 := hxy 1 3 0 2
  have b5 : H 1 3 2 0 = H 0 2 1 3 := by rw [hy, hxy]
  have b6 : H 3 1 0 2 = H 0 2 1 3 := by rw [hx, hxy]
  have b7 : H 3 1 2 0 = H 0 2 1 3 := by rw [hx, hy, hxy]
  have c1 : H 0 3 2 1 = H 0 3 1 2 := hy 0 3 2 1
  have c2 : H 3 0 1 2 = H 0 3 1 2 := hx 3 0 1 2
  have c3 : H 3 0 2 1 = H 0 3 1 2 := by rw [hx, hy]
  have c4 : H 1 2 0 3 = H 0 3 1 2 := hxy 1 2 0 3
  have c5 : H 1 2 3 0 = H 0 3 1 2 := by rw [hy, hxy]
  have c6 : H 2 1 0 3 = H 0 3 1 2 := by rw [hx, hxy]
  have c7 : H 2 1 3 0 = H 0 3 1 2 := by rw [hx, hy, hxy]
  omega

/-- Blocks 1, 2, 3 exact bridge: `sumInj7 (sosBlk123K7 (adjOfG7 g)) = 2 * ((evalSosBlk123G g).1 - (evalSosBlk123G g).2)`. -/
theorem sumInj7_sosBlk123_eq (g : Graph7) (h01 : is01G7 g) :
    sumInj7 (sosBlk123K7 (adjOfG7 g)) =
    2 * (((evalSosBlk123G g).1 : Int) - ((evalSosBlk123G g).2 : Int)) := by
  have hzero : ∀ (P : Prop) [Decidable P] (F : Fin 7 → Int),
      sumFin (fun w => if P then F w else 0) = if P then sumFin F else 0 := by
    intro P _ F; by_cases hP : P <;> simp [hP, sumFin_const]
  have h1c : ∀ (a b c : Fin 7),
      sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
        if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)))) =
      let eab := gEdge g a.val b.val; let eac := gEdge g a.val c.val; let ebc := gEdge g b.val c.val
      let res : Nat × Nat :=
        if b.val == a.val || c.val == a.val || c.val == b.val then (0, 0)
        else if eab == 0 && eac == 0 && ebc == 0 then
          let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
          addPN (addPN (pairBlk1 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3))
                       (pairBlk1 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)))
                (pairBlk1 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2))
        else if eab == 0 && eac == 0 && ebc == 1 then
          let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
          addPN (addPN (pairBlk2 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3))
                       (pairBlk2 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)))
                (pairBlk2 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2))
        else if eab == 0 && eac == 1 && ebc == 1 then
          let (r0, r1, r2, r3) := rem4Of a.val b.val c.val
          addPN (addPN (pairBlk3 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3))
                       (pairBlk3 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)))
                (pairBlk3 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2))
        else (0, 0)
      2 * ((res.1 : Int) - (res.2 : Int)) := by
    intro a b c
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
    · obtain ⟨hab, hac, hbc⟩ := hdist
      have hne_val : (b.val == a.val || c.val == a.val || c.val == b.val) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨fun h => hab (Fin.ext h.symm), fun h => hac (Fin.ext h.symm)⟩, fun h => hbc (Fin.ext h.symm)⟩
      -- Convert 4-fold sum to Fin 4 using sumFin_avoid3!
      have h4 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
          if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)))) =
          sumFin (fun i1 : Fin 4 => sumFin (fun i2 : Fin 4 => sumFin (fun j1 : Fin 4 => sumFin (fun j2 : Fin 4 =>
            if decide (i1 ≠ i2) && decide (i1 ≠ j1) && decide (i1 ≠ j2) &&
               decide (i2 ≠ j1) && decide (i2 ≠ j2) && decide (j1 ≠ j2)
            then sosBlk123K7 (adjOfG7 g) a b c (rem4Fin a b c i1) (rem4Fin a b c i2) (rem4Fin a b c j1) (rem4Fin a b c j2)
            else 0)))) := by
        have hsp : ∀ x1 x2 y1 y2 : Fin 7,
            (if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0) =
            if decide (x1 ≠ a) && decide (x1 ≠ b) && decide (x1 ≠ c) then
            if decide (x2 ≠ a) && decide (x2 ≠ b) && decide (x2 ≠ c) then
            if decide (y1 ≠ a) && decide (y1 ≠ b) && decide (y1 ≠ c) then
            if decide (y2 ≠ a) && decide (y2 ≠ b) && decide (y2 ≠ c) then
              (if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) &&
                  decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (y1 ≠ y2)
               then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)
            else 0 else 0 else 0 else 0 := by
          intro x1 x2 y1 y2
          repeat rw [ite_and_zero]
          have hcond : isInj7 a b c x1 x2 y1 y2 =
              ((decide (x1 ≠ a) && decide (x1 ≠ b) && decide (x1 ≠ c)) &&
               ((decide (x2 ≠ a) && decide (x2 ≠ b) && decide (x2 ≠ c)) &&
                ((decide (y1 ≠ a) && decide (y1 ≠ b) && decide (y1 ≠ c)) &&
                 ((decide (y2 ≠ a) && decide (y2 ≠ b) && decide (y2 ≠ c)) &&
                  (decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) &&
                   decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (y1 ≠ y2)))))) := by
            apply Bool.eq_iff_iff.mpr; unfold isInj7; simp only [Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, ax1⟩, ax2⟩, ay1⟩, ay2⟩, _⟩, bx1⟩, bx2⟩, by1⟩, by2⟩, cx1⟩, cx2⟩, cy1⟩, cy2⟩, x12⟩, x1y1⟩, x1y2⟩, x2y1⟩, x2y2⟩, y12⟩
              exact ⟨⟨⟨ax1.symm, bx1.symm⟩, cx1.symm⟩, ⟨⟨⟨ax2.symm, bx2.symm⟩, cx2.symm⟩, ⟨⟨⟨ay1.symm, by1.symm⟩, cy1.symm⟩,
                ⟨⟨⟨ay2.symm, by2.symm⟩, cy2.symm⟩, ⟨⟨⟨⟨⟨x12, x1y1⟩, x1y2⟩, x2y1⟩, x2y2⟩, y12⟩⟩⟩⟩⟩
            · rintro ⟨⟨⟨ax1, bx1⟩, cx1⟩, ⟨⟨⟨ax2, bx2⟩, cx2⟩, ⟨⟨⟨ay1, by1⟩, cy1⟩, ⟨⟨⟨ay2, by2⟩, cy2⟩, ⟨⟨⟨⟨⟨x12, x1y1⟩, x1y2⟩, x2y1⟩, x2y2⟩, y12⟩⟩⟩⟩⟩
              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hac⟩, ax1.symm⟩, ax2.symm⟩, ay1.symm⟩, ay2.symm⟩, hbc⟩, bx1.symm⟩, bx2.symm⟩, by1.symm⟩, by2.symm⟩,
                cx1.symm⟩, cx2.symm⟩, cy1.symm⟩, cy2.symm⟩, x12⟩, x1y1⟩, x1y2⟩, x2y1⟩, x2y2⟩, y12⟩
          rw [hcond]; simp only [Bool.and_assoc]
        have hc : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
            if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)))) =
            sumFin (fun x1 => if decide (x1 ≠ a) && decide (x1 ≠ b) && decide (x1 ≠ c) then
            sumFin (fun x2 => if decide (x2 ≠ a) && decide (x2 ≠ b) && decide (x2 ≠ c) then
            sumFin (fun y1 => if decide (y1 ≠ a) && decide (y1 ≠ b) && decide (y1 ≠ c) then
            sumFin (fun y2 => if decide (y2 ≠ a) && decide (y2 ≠ b) && decide (y2 ≠ c) then
              (if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) &&
                  decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (y1 ≠ y2)
               then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)
            else 0) else 0) else 0) else 0) := by
          apply sumFin_congr; intro x1; rw [← hzero]; apply sumFin_congr; intro x2
          rw [← hzero, ← hzero]; apply sumFin_congr; intro y1
          rw [← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro y2
          exact hsp x1 x2 y1 y2
        rw [hc]
        rw [sumFin_avoid3 a b c hab hac hbc]; apply sumFin_congr; intro i1
        rw [sumFin_avoid3 a b c hab hac hbc]; apply sumFin_congr; intro i2
        rw [sumFin_avoid3 a b c hab hac hbc]; apply sumFin_congr; intro j1
        rw [sumFin_avoid3 a b c hab hac hbc]; apply sumFin_congr; intro j2
        have hinj := (rem4Fin_props a b c hab hac hbc).2.1
        have hne : ∀ u v : Fin 4, decide (rem4Fin a b c u ≠ rem4Fin a b c v) = decide (u ≠ v) := by
          intro u v
          by_cases huv : u = v
          · subst huv; simp
          · have hru : rem4Fin a b c u ≠ rem4Fin a b c v := fun h => huv (hinj u v h)
            simp [huv, hru]
        simp only [hne]
      rw [h4]
      let H (i1 i2 j1 j2 : Fin 4) : Int :=
        sosBlk123K7 (adjOfG7 g) a b c (rem4Fin a b c i1) (rem4Fin a b c i2) (rem4Fin a b c j1) (rem4Fin a b c j2)
      have hsymX : ∀ p q r s, H p q r s = H q p r s := by
        intro p q r s; dsimp only [H]; unfold sosBlk123K7
        simp only [flagCode35Adj_eq g h01]
        rw [flagCode35G_symm_xy g a b c (rem4Fin a b c p) (rem4Fin a b c q)]
      have hsymY : ∀ p q r s, H p q r s = H p q s r := by
        intro p q r s; dsimp only [H]; unfold sosBlk123K7
        simp only [flagCode35Adj_eq g h01]
        rw [flagCode35G_symm_xy g a b c (rem4Fin a b c r) (rem4Fin a b c s)]
      have hsymXY : ∀ p q r s, H p q r s = H r s p q := by
        intro p q r s; dsimp only [H]; unfold sosBlk123K7
        split
        · exact blk1Int_comm _ _
        · split
          · exact blk2Int_comm _ _
          · split
            · exact blk3Int_comm _ _
            · rfl
      rw [sumInj4_fin4_symm H hsymX hsymY hsymXY]
      dsimp only [H]
      have hv := (rem4Fin_props a b c hab hac hbc).2.2
      have h01ab := h01 a b; have h01ac := h01 a c; have h01bc := h01 b c
      unfold sosBlk123K7 addPN
      simp only [flagCode35Adj_eq g h01]
      unfold adjOfG7
      rcases hr : rem4Of a.val b.val c.val with ⟨r0, r1, r2, r3⟩
      rw [hr] at hv
      dsimp only at hv ⊢
      simp only [hne_val, Bool.false_eq_true, ↓reduceIte, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]
      have hab01 : gEdge g a.val b.val = 0 ∨ gEdge g a.val b.val = 1 := by omega
      have hac01 : gEdge g a.val c.val = 0 ∨ gEdge g a.val c.val = 1 := by omega
      have hbc01 : gEdge g b.val c.val = 0 ∨ gEdge g b.val c.val = 1 := by omega
      rcases hab01 with e1 | e1 <;> rcases hac01 with e2 | e2 <;> rcases hbc01 with e3 | e3 <;>
        simp +decide only [e1, e2, e3, ↓reduceIte]
      · have p0 := blk1Int_eq_pairBlk1 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3)
        have p1 := blk1Int_eq_pairBlk1 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)
        have p2 := blk1Int_eq_pairBlk1 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2)
        omega
      · have p0 := blk2Int_eq_pairBlk2 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3)
        have p1 := blk2Int_eq_pairBlk2 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)
        have p2 := blk2Int_eq_pairBlk2 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2)
        omega
      · have p0 := blk3Int_eq_pairBlk3 (flagCode35G g a.val b.val c.val r0 r1) (flagCode35G g a.val b.val c.val r2 r3)
        have p1 := blk3Int_eq_pairBlk3 (flagCode35G g a.val b.val c.val r0 r2) (flagCode35G g a.val b.val c.val r1 r3)
        have p2 := blk3Int_eq_pairBlk3 (flagCode35G g a.val b.val c.val r0 r3) (flagCode35G g a.val b.val c.val r1 r2)
        omega
    · -- At least two of (a, b, c) are equal -> both sides are 0!
      have heq : a = b ∨ a = c ∨ b = c := by
        by_cases h1 : a = b
        · exact Or.inl h1
        · by_cases h2 : a = c
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : b = c
            · exact Or.inr (Or.inr h3)
            · exact absurd ⟨h1, h2, h3⟩ hdist
      have htrue : (b.val == a.val || c.val == a.val || c.val == b.val) = true := by
        rcases heq with h | h | h <;> subst h <;> simp
      have hlhs : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
          if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)))) = 0 := by
        have hz : ∀ x1 x2 y1 y2 : Fin 7, isInj7 a b c x1 x2 y1 y2 = false := by
          intro x1 x2 y1 y2; unfold isInj7
          rcases heq with h | h | h <;> subst h <;> simp
        simp only [hz, Bool.false_eq_true, ↓reduceIte, sumFin_const]; grind
      rw [hlhs]; simp [htrue]
  -- Sum h1c over a, b, c : Fin 7!
  have hab_eq : ∀ (a b : Fin 7),
      sumFin (fun c => sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
        if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0))))) =
      2 * (((evalSosBlk123AB g a.val b.val).1 : Int) - ((evalSosBlk123AB g a.val b.val).2 : Int)) := by
    intro a b
    rw [sumFin_congr _ _ (h1c a b)]
    unfold evalSosBlk123AB
    cases hba : (b.val == a.val)
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, addPN]
      omega
    · simp only [Bool.true_or, ↓reduceIte, sumFin_const]; grind
  unfold sumInj7 sumFin7
  have ha_eq : ∀ a : Fin 7,
      sumFin (fun b => sumFin (fun c => sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 =>
        if isInj7 a b c x1 x2 y1 y2 then sosBlk123K7 (adjOfG7 g) a b c x1 x2 y1 y2 else 0)))))) =
      2 * (((evalSosBlk123A g a.val).1 : Int) - ((evalSosBlk123A g a.val).2 : Int)) := by
    intro a
    rw [sumFin_congr _ _ (hab_eq a)]
    simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, evalSosBlk123A, addPN]
    omega
  rw [sumFin_congr _ _ ha_eq]
  simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, evalSosBlk123G, addPN]
  omega

/-- 3. Avoid-2 map `rem5Fin : Fin 7 → Fin 7 → Fin 5 → Fin 7` matching `r5` in `evalIneqUV`! -/
def rem5Of (u v : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let l := [0, 1, 2, 3, 4, 5, 6].filter fun w => w != u && w != v
  (l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0)

def rem5Fin (u v : Fin 7) (i : Fin 5) : Fin 7 :=
  let (q0, q1, q2, q3, q4) := rem5Of u.val v.val
  match i.val with
  | 0 => ⟨q0 % 7, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨q1 % 7, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨q2 % 7, Nat.mod_lt _ (by omega)⟩
  | 3 => ⟨q3 % 7, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨q4 % 7, Nat.mod_lt _ (by omega)⟩

private theorem rem5Fin_props (u v : Fin 7) (huv : u ≠ v) :
    (List.finRange 7).filter (fun w => decide (w ≠ u) && decide (w ≠ v)) =
      (List.finRange 5).map (rem5Fin u v) ∧
    (∀ i j : Fin 5, rem5Fin u v i = rem5Fin u v j → i = j) ∧
    let (q0, q1, q2, q3, q4) := rem5Of u.val v.val
    (rem5Fin u v 0).val = q0 ∧ (rem5Fin u v 1).val = q1 ∧ (rem5Fin u v 2).val = q2 ∧
    (rem5Fin u v 3).val = q3 ∧ (rem5Fin u v 4).val = q4 := by
  have h : (List.finRange 7).all (fun u => (List.finRange 7).all (fun v =>
      if decide (u ≠ v) then
        decide ((List.finRange 7).filter (fun w => decide (w ≠ u) && decide (w ≠ v)) =
                (List.finRange 5).map (rem5Fin u v)) &&
        ((List.finRange 5).all fun i => (List.finRange 5).all fun j =>
          !(rem5Fin u v i == rem5Fin u v j) || (i == j)) &&
        (let (q0, q1, q2, q3, q4) := rem5Of u.val v.val
         (rem5Fin u v 0).val == q0 && (rem5Fin u v 1).val == q1 && (rem5Fin u v 2).val == q2 &&
         (rem5Fin u v 3).val == q3 && (rem5Fin u v 4).val == q4)
      else true)) = true := by decide
  rw [List.all_eq_true] at h
  have h1 := h u (List.mem_finRange u); rw [List.all_eq_true] at h1
  have h2 := h1 v (List.mem_finRange v)
  have hd : decide (u ≠ v) = true := by simp [huv]
  simp only [hd, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  refine ⟨h2.1.1, ?_, h2.2.1.1.1.1, h2.2.1.1.1.2, h2.2.1.1.2, h2.2.1.2, h2.2.2⟩
  intro i j heq
  have hi := h2.1.2; rw [List.all_eq_true] at hi
  have hj := hi i (List.mem_finRange i); rw [List.all_eq_true] at hj
  have hij := hj j (List.mem_finRange j)
  simp [heq] at hij; exact hij

theorem sumFin_avoid2 (u v : Fin 7) (huv : u ≠ v) (f : Fin 7 → Int) :
    sumFin (fun w : Fin 7 => if decide (w ≠ u) && decide (w ≠ v) then f w else 0) =
    sumFin (fun i : Fin 5 => f (rem5Fin u v i)) := by
  rw [sumFin_filter_eq, foldl_eq_sumFin_of_list _ (rem5Fin u v) (rem5Fin_props u v huv).1]

/-- Exact 5-variable reduction on `Fin 5` for functions symmetric in `(y1, y2)`! -/
theorem sumInj5_fin5_symY (F : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int)
    (hsymY : ∀ x1 x2 y1 y2 z, F x1 x2 y1 y2 z = F x1 x2 y2 y1 z) :
    sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
      if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
         decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
         decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)
      then F x1 x2 y1 y2 z else 0))))) =
    let pairF (y1 y2 w0 w1 w2 : Fin 5) : Int :=
      2 * (F w1 w2 y1 y2 w0 + F w2 w1 y1 y2 w0 +
           F w0 w2 y1 y2 w1 + F w2 w0 y1 y2 w1 +
           F w0 w1 y1 y2 w2 + F w1 w0 y1 y2 w2)
    pairF 0 1 2 3 4 + pairF 0 2 1 3 4 + pairF 0 3 1 2 4 + pairF 0 4 1 2 3 + pairF 1 2 0 3 4 +
    pairF 1 3 0 2 4 + pairF 1 4 0 2 3 + pairF 2 3 0 1 4 + pairF 2 4 0 1 3 + pairF 3 4 0 1 2 := by
  -- Swap `(y1, y2)` to the outside!
  have hsw : ∀ (G : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Int),
      sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z))))) =
      sumFin (fun y1 => sumFin (fun y2 => sumFin (fun x1 => sumFin (fun x2 => sumFin (fun z => G x1 x2 y1 y2 z))))) := by
    intro G
    have s1 : ∀ x1, sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z)))) =
        sumFin (fun y1 => sumFin (fun x2 => sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z)))) :=
      fun _ => sumFin_swap _
    have s2 : ∀ y1 x1, sumFin (fun x2 => sumFin (fun y2 => sumFin (fun z => G x1 x2 y1 y2 z))) =
        sumFin (fun y2 => sumFin (fun x2 => sumFin (fun z => G x1 x2 y1 y2 z))) :=
      fun _ _ => sumFin_swap _
    rw [sumFin_congr _ _ s1, sumFin_swap]
    apply sumFin_congr; intro y1
    rw [sumFin_congr _ _ (s2 y1), sumFin_swap]
  rw [hsw]
  -- Split `(y1, y2)` into `y1 < y2` and `y2 < y1`!
  let inner (y1 y2 : Fin 5) : Int :=
    sumFin (fun x1 => sumFin (fun x2 => sumFin (fun z =>
      if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
         decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
         decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)
      then F x1 x2 y1 y2 z else 0)))
  have hinner_sym : ∀ y1 y2, inner y1 y2 = inner y2 y1 := by
    intro y1 y2; dsimp only [inner]
    apply sumFin_congr; intro x1; apply sumFin_congr; intro x2; apply sumFin_congr; intro z
    have hc : (decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
               decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
               decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)) =
              (decide (x1 ≠ x2) && decide (x1 ≠ y2) && decide (x1 ≠ y1) && decide (x1 ≠ z) &&
               decide (x2 ≠ y2) && decide (x2 ≠ y1) && decide (x2 ≠ z) &&
               decide (y2 ≠ y1) && decide (y2 ≠ z) && decide (y1 ≠ z)) := by
      have hy : decide (y1 ≠ y2) = decide (y2 ≠ y1) := by by_cases h : y1 = y2 <;> simp [h, Ne.symm]
      rw [hy]
      cases decide (x1 ≠ x2) <;> cases decide (x1 ≠ y1) <;> cases decide (x1 ≠ y2) <;> cases decide (x1 ≠ z) <;>
      cases decide (x2 ≠ y1) <;> cases decide (x2 ≠ y2) <;> cases decide (x2 ≠ z) <;>
      cases decide (y2 ≠ y1) <;> cases decide (y1 ≠ z) <;> cases decide (y2 ≠ z) <;> rfl
    rw [hc, hsymY]
  have hinner_diag : ∀ y : Fin 5, inner y y = 0 := by
    intro y; dsimp only [inner]; simp [sumFin_const]
  have h10 : sumFin (fun y1 => sumFin (fun y2 => inner y1 y2)) =
      2 * (inner 0 1 + inner 0 2 + inner 0 3 + inner 0 4 + inner 1 2 +
           inner 1 3 + inner 1 4 + inner 2 3 + inner 2 4 + inner 3 4) := by
    simp only [sumFin, finRange5_eq, List.foldl_cons, List.foldl_nil, hinner_diag]
    have e01 := hinner_sym 1 0; have e02 := hinner_sym 2 0; have e03 := hinner_sym 3 0; have e04 := hinner_sym 4 0
    have e12 := hinner_sym 2 1; have e13 := hinner_sym 3 1; have e14 := hinner_sym 4 1
    have e23 := hinner_sym 3 2; have e24 := hinner_sym 4 2; have e34 := hinner_sym 4 3
    omega
  rw [h10]
  -- Each `inner y1 y2` has ONLY 6 nonzero terms out of 125!
  have hi_eval : ∀ (y1 y2 w0 w1 w2 : Fin 5),
      (y1, y2, w0, w1, w2) ∈ [(0, 1, 2, 3, 4), (0, 2, 1, 3, 4), (0, 3, 1, 2, 4), (0, 4, 1, 2, 3), (1, 2, 0, 3, 4),
                              (1, 3, 0, 2, 4), (1, 4, 0, 2, 3), (2, 3, 0, 1, 4), (2, 4, 0, 1, 3), (3, 4, 0, 1, 2)] →
      inner y1 y2 = F w1 w2 y1 y2 w0 + F w2 w1 y1 y2 w0 +
                    F w0 w2 y1 y2 w1 + F w2 w0 y1 y2 w1 +
                    F w0 w1 y1 y2 w2 + F w1 w0 y1 y2 w2 := by
    intro y1 y2 w0 w1 w2 hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    all_goals (
      dsimp only [inner]
      simp only [sumFin, finRange5_eq, List.foldl_cons, List.foldl_nil]
      simp +decide only [↓reduceIte, Int.zero_add, Int.add_zero]
      omega
    )
  have i0 := hi_eval 0 1 2 3 4 (by simp)
  have i1 := hi_eval 0 2 1 3 4 (by simp)
  have i2 := hi_eval 0 3 1 2 4 (by simp)
  have i3 := hi_eval 0 4 1 2 3 (by simp)
  have i4 := hi_eval 1 2 0 3 4 (by simp)
  have i5 := hi_eval 1 3 0 2 4 (by simp)
  have i6 := hi_eval 1 4 0 2 3 (by simp)
  have i7 := hi_eval 2 3 0 1 4 (by simp)
  have i8 := hi_eval 2 4 0 1 3 (by simp)
  have i9 := hi_eval 3 4 0 1 2 (by simp)
  rw [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9]
  dsimp only
  omega

private theorem sumFin7_gEdge (g : Graph7) :
    sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if u ≠ v then (gEdge g u.val v.val : Int) else 0)) =
    2 * ((g.e01 + g.e02 + g.e03 + g.e04 + g.e05 + g.e06 + g.e12 + g.e13 + g.e14 + g.e15 + g.e16 +
          g.e23 + g.e24 + g.e25 + g.e26 + g.e34 + g.e35 + g.e36 + g.e45 + g.e46 + g.e56 : Nat) : Int) := by
  simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil]
  simp +decide only [↓reduceIte, Int.zero_add, Int.add_zero, gEdge]
  omega

private theorem sumFin7_offdiag_ones :
    sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if u ≠ v then (1 : Int) else 0)) = 42 := by decide

private theorem evalIneqUV_eq_edge (g : Graph7) (u v : Nat) (hne : (u == v) = false) (he : (gEdge g u v == 1) = true) :
    let r5 := [0, 1, 2, 3, 4, 5, 6].filter fun w => w != u && w != v
    evalIneqUV g u v = evalIneqUV_edge g u v (r5.getD 0 0) (r5.getD 1 0) (r5.getD 2 0) (r5.getD 3 0) (r5.getD 4 0) := by
  unfold evalIneqUV
  simp only [hne, he, Bool.false_eq_true, ↓reduceIte]

private theorem evalIneqUV_eq_ne (g : Graph7) (u v : Nat) (hne : (u == v) = false) (he : (gEdge g u v == 1) = false) :
    let r5 := [0, 1, 2, 3, 4, 5, 6].filter fun w => w != u && w != v
    evalIneqUV g u v = evalIneqUV_ne g u v (r5.getD 0 0) (r5.getD 1 0) (r5.getD 2 0) (r5.getD 3 0) (r5.getD 4 0) := by
  unfold evalIneqUV
  simp only [hne, he, Bool.false_eq_true, ↓reduceIte]

private theorem sumInj7_ineqK7_uv (g : Graph7) (h01 : is01G7 g) (u v : Fin 7) :
    sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
      if isInj7 u v x1 x2 y1 y2 z then
        (if adjOfG7 g u v then
           let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
           (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adjOfG7 g u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adjOfG7 g x1 x2 then 1 else 0) * f_r
         else
           let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
           let ux1 := inU x1; let ux2 := inU x2
           let axy := if adjOfG7 g y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
           let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
           let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
           (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
           + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2)))
      else 0))))) =
    ((evalIneqUV g u.val v.val).1 : Int) - ((evalIneqUV g u.val v.val).2 : Int) := by
  have hzero : ∀ (P : Prop) [Decidable P] (F : Fin 7 → Int),
      sumFin (fun w => if P then F w else 0) = if P then sumFin F else 0 := by
    intro P _ F; by_cases hP : P <;> simp [hP, sumFin_const]
  by_cases huv : u = v
  · subst huv
    have hz : ∀ x1 x2 y1 y2 z : Fin 7, isInj7 u u x1 x2 y1 y2 z = false := by intro _ _ _ _ _; unfold isInj7; simp
    simp only [hz, Bool.false_eq_true, ↓reduceIte, sumFin_const, evalIneqUV, beq_self_eq_true]; grind
  · let F (x1 x2 y1 y2 z : Fin 7) : Int :=
      if adjOfG7 g u v then
        let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
        (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adjOfG7 g u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adjOfG7 g x1 x2 then 1 else 0) * f_r
      else
        let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
        let ux1 := inU x1; let ux2 := inU x2
        let axy := if adjOfG7 g y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
        let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
        let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
        (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
        + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2))
    have hsymY : ∀ x1 x2 y1 y2 z, F x1 x2 y1 y2 z = F x1 x2 y2 y1 z := by
      intro x1 x2 y1 y2 z; dsimp only [F]
      have hs : adjOfG7 g y1 y2 = adjOfG7 g y2 y1 := by unfold adjOfG7; rw [gEdge_symm_fin g y1 y2]
      rw [hs]
      cases adjOfG7 g u v
      · simp only [Bool.false_eq_true, ↓reduceIte]; grind
      · simp only [↓reduceIte, Bool.or_comm]
    have hred5 : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
        if isInj7 u v x1 x2 y1 y2 z then F x1 x2 y1 y2 z else 0))))) =
        let r := rem5Fin u v
        let pairF (y1 y2 w0 w1 w2 : Fin 5) : Int :=
          2 * (F (r w1) (r w2) (r y1) (r y2) (r w0) + F (r w2) (r w1) (r y1) (r y2) (r w0) +
               F (r w0) (r w2) (r y1) (r y2) (r w1) + F (r w2) (r w0) (r y1) (r y2) (r w1) +
               F (r w0) (r w1) (r y1) (r y2) (r w2) + F (r w1) (r w0) (r y1) (r y2) (r w2))
        pairF 0 1 2 3 4 + pairF 0 2 1 3 4 + pairF 0 3 1 2 4 + pairF 0 4 1 2 3 + pairF 1 2 0 3 4 +
        pairF 1 3 0 2 4 + pairF 1 4 0 2 3 + pairF 2 3 0 1 4 + pairF 2 4 0 1 3 + pairF 3 4 0 1 2 := by
      have hsp : ∀ x1 x2 y1 y2 z : Fin 7,
          (if isInj7 u v x1 x2 y1 y2 z then F x1 x2 y1 y2 z else 0) =
          if decide (x1 ≠ u) && decide (x1 ≠ v) then
          if decide (x2 ≠ u) && decide (x2 ≠ v) then
          if decide (y1 ≠ u) && decide (y1 ≠ v) then
          if decide (y2 ≠ u) && decide (y2 ≠ v) then
          if decide (z ≠ u) && decide (z ≠ v) then
            (if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
                decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
                decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)
             then F x1 x2 y1 y2 z else 0)
          else 0 else 0 else 0 else 0 else 0 := by
        intro x1 x2 y1 y2 z
        repeat rw [ite_and_zero]
        have hcond : isInj7 u v x1 x2 y1 y2 z =
            ((decide (x1 ≠ u) && decide (x1 ≠ v)) &&
             ((decide (x2 ≠ u) && decide (x2 ≠ v)) &&
              ((decide (y1 ≠ u) && decide (y1 ≠ v)) &&
               ((decide (y2 ≠ u) && decide (y2 ≠ v)) &&
                ((decide (z ≠ u) && decide (z ≠ v)) &&
                 (decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
                  decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
                  decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z))))))) := by
          apply Bool.eq_iff_iff.mpr; unfold isInj7; simp only [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ux1⟩, ux2⟩, uy1⟩, uy2⟩, uz⟩, vx1⟩, vx2⟩, vy1⟩, vy2⟩, vz⟩, x12⟩, x1y1⟩, x1y2⟩, x1z⟩, x2y1⟩, x2y2⟩, x2z⟩, y12⟩, y1z⟩, y2z⟩
            exact ⟨⟨ux1.symm, vx1.symm⟩, ⟨⟨ux2.symm, vx2.symm⟩, ⟨⟨uy1.symm, vy1.symm⟩, ⟨⟨uy2.symm, vy2.symm⟩,
              ⟨⟨uz.symm, vz.symm⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨x12, x1y1⟩, x1y2⟩, x1z⟩, x2y1⟩, x2y2⟩, x2z⟩, y12⟩, y1z⟩, y2z⟩⟩⟩⟩⟩⟩
          · rintro ⟨⟨ux1, vx1⟩, ⟨⟨ux2, vx2⟩, ⟨⟨uy1, vy1⟩, ⟨⟨uy2, vy2⟩, ⟨⟨uz, vz⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨x12, x1y1⟩, x1y2⟩, x1z⟩, x2y1⟩, x2y2⟩, x2z⟩, y12⟩, y1z⟩, y2z⟩⟩⟩⟩⟩⟩
            exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨huv, ux1.symm⟩, ux2.symm⟩, uy1.symm⟩, uy2.symm⟩, uz.symm⟩, vx1.symm⟩, vx2.symm⟩, vy1.symm⟩, vy2.symm⟩, vz.symm⟩,
              x12⟩, x1y1⟩, x1y2⟩, x1z⟩, x2y1⟩, x2y2⟩, x2z⟩, y12⟩, y1z⟩, y2z⟩
        rw [hcond]; simp only [Bool.and_assoc]
      have hc : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
          if isInj7 u v x1 x2 y1 y2 z then F x1 x2 y1 y2 z else 0))))) =
          sumFin (fun x1 => if decide (x1 ≠ u) && decide (x1 ≠ v) then
          sumFin (fun x2 => if decide (x2 ≠ u) && decide (x2 ≠ v) then
          sumFin (fun y1 => if decide (y1 ≠ u) && decide (y1 ≠ v) then
          sumFin (fun y2 => if decide (y2 ≠ u) && decide (y2 ≠ v) then
          sumFin (fun z => if decide (z ≠ u) && decide (z ≠ v) then
            (if decide (x1 ≠ x2) && decide (x1 ≠ y1) && decide (x1 ≠ y2) && decide (x1 ≠ z) &&
                decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
                decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)
             then F x1 x2 y1 y2 z else 0)
          else 0) else 0) else 0) else 0) else 0) := by
        apply sumFin_congr; intro x1; rw [← hzero]; apply sumFin_congr; intro x2
        rw [← hzero, ← hzero]; apply sumFin_congr; intro y1
        rw [← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro y2
        rw [← hzero, ← hzero, ← hzero, ← hzero]; apply sumFin_congr; intro z
        exact hsp x1 x2 y1 y2 z
      rw [hc, sumFin_avoid2 u v huv]
      have hc2 : sumFin (fun i1 : Fin 5 =>
          sumFin (fun x2 => if decide (x2 ≠ u) && decide (x2 ≠ v) then
          sumFin (fun y1 => if decide (y1 ≠ u) && decide (y1 ≠ v) then
          sumFin (fun y2 => if decide (y2 ≠ u) && decide (y2 ≠ v) then
          sumFin (fun z => if decide (z ≠ u) && decide (z ≠ v) then
            (if decide (rem5Fin u v i1 ≠ x2) && decide (rem5Fin u v i1 ≠ y1) && decide (rem5Fin u v i1 ≠ y2) && decide (rem5Fin u v i1 ≠ z) &&
                decide (x2 ≠ y1) && decide (x2 ≠ y2) && decide (x2 ≠ z) &&
                decide (y1 ≠ y2) && decide (y1 ≠ z) && decide (y2 ≠ z)
             then F (rem5Fin u v i1) x2 y1 y2 z else 0)
          else 0) else 0) else 0) else 0)) =
          sumFin (fun i1 : Fin 5 => sumFin (fun i2 : Fin 5 => sumFin (fun j1 : Fin 5 => sumFin (fun j2 : Fin 5 => sumFin (fun k : Fin 5 =>
            if decide (i1 ≠ i2) && decide (i1 ≠ j1) && decide (i1 ≠ j2) && decide (i1 ≠ k) &&
               decide (i2 ≠ j1) && decide (i2 ≠ j2) && decide (i2 ≠ k) &&
               decide (j1 ≠ j2) && decide (j1 ≠ k) && decide (j2 ≠ k)
            then F (rem5Fin u v i1) (rem5Fin u v i2) (rem5Fin u v j1) (rem5Fin u v j2) (rem5Fin u v k) else 0))))) := by
        have hinj := (rem5Fin_props u v huv).2.1
        have hne : ∀ a b : Fin 5, decide (rem5Fin u v a ≠ rem5Fin u v b) = decide (a ≠ b) := by
          intro a b; by_cases hab : a = b
          · subst hab; simp
          · have hru : rem5Fin u v a ≠ rem5Fin u v b := fun h => hab (hinj a b h)
            simp [hab, hru]
        apply sumFin_congr; intro i1; rw [sumFin_avoid2 u v huv]
        apply sumFin_congr; intro i2; rw [sumFin_avoid2 u v huv]
        apply sumFin_congr; intro j1; rw [sumFin_avoid2 u v huv]
        apply sumFin_congr; intro j2; rw [sumFin_avoid2 u v huv]
        apply sumFin_congr; intro k; simp only [hne]
      rw [hc2]
      exact sumInj5_fin5_symY (fun i1 i2 j1 j2 k => F (rem5Fin u v i1) (rem5Fin u v i2) (rem5Fin u v j1) (rem5Fin u v j2) (rem5Fin u v k))
        (fun i1 i2 j1 j2 k => hsymY _ _ _ _ _)
    change sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
        if isInj7 u v x1 x2 y1 y2 z then F x1 x2 y1 y2 z else 0))))) = _
    rw [hred5]
    have hv := (rem5Fin_props u v huv).2.2
    have huv_beq : (u.val == v.val) = false := by simp only [beq_eq_false_iff_ne]; exact fun h => huv (Fin.ext h)
    have hb_int : ∀ a b : Fin 7, (if adjOfG7 g a b then (1 : Int) else 0) = (gEdge g a.val b.val : Int) := by
      intro a b; have := b2n_adjOfG7 g h01 a b; unfold b2n at this; cases ha : adjOfG7 g a b <;> simp [ha] at this ⊢ <;> omega
    have hq0 : ([0, 1, 2, 3, 4, 5, 6].filter fun w => w != u.val && w != v.val).getD 0 0 = (rem5Fin u v 0).val := hv.1.symm
    have hq1 : ([0, 1, 2, 3, 4, 5, 6].filter fun w => w != u.val && w != v.val).getD 1 0 = (rem5Fin u v 1).val := hv.2.1.symm
    have hq2 : ([0, 1, 2, 3, 4, 5, 6].filter fun w => w != u.val && w != v.val).getD 2 0 = (rem5Fin u v 2).val := hv.2.2.1.symm
    have hq3 : ([0, 1, 2, 3, 4, 5, 6].filter fun w => w != u.val && w != v.val).getD 3 0 = (rem5Fin u v 3).val := hv.2.2.2.1.symm
    have hq4 : ([0, 1, 2, 3, 4, 5, 6].filter fun w => w != u.val && w != v.val).getD 4 0 = (rem5Fin u v 4).val := hv.2.2.2.2.symm
    cases huv_e : (gEdge g u.val v.val == 1)
    · -- Non-edge case (`gEdge g u v = 0`): match each `pairF` with `pairNE7`!
      have hbody : evalIneqUV g u.val v.val = evalIneqUV_ne g u.val v.val
          (rem5Fin u v 0).val (rem5Fin u v 1).val (rem5Fin u v 2).val (rem5Fin u v 3).val (rem5Fin u v 4).val := by
        have h1 := evalIneqUV_eq_ne g u.val v.val huv_beq huv_e
        dsimp only at h1
        rw [h1, hq0, hq1, hq2, hq3, hq4]
      rw [hbody]
      let neVal (st : Nat × Nat × Nat × Nat) : Int :=
        ((W_nea_nat * st.1 + W_nem_nat * st.2.2.1 : Nat) : Int) - ((W_nea_nat * st.2.1 + W_nem_nat * st.2.2.2 : Nat) : Int)
      have hz1 : ∀ (y1 y2 a b z : Fin 7) (st : Nat × Nat × Nat × Nat),
          neVal (zStep7 g u.val v.val z.val (inU7 g u.val v.val a.val + inU7 g u.val v.val b.val) (gEdge g y1.val y2.val)
            (gEdge g y1.val y2.val * inU7 g u.val v.val y1.val * inU7 g u.val v.val y2.val) st) =
          neVal st + 2 * (F a b y1 y2 z + F b a y1 y2 z) := by
        intro y1 y2 a b z st
        rcases st with ⟨ap, an, mp, mn⟩
        have h1 := h01 u z; have h2 := h01 v z
        have hxy_eq := hb_int y1 y2
        have heu : gEdge g u.val z.val = 0 ∨ gEdge g u.val z.val = 1 := by omega
        have hev : gEdge g v.val z.val = 0 ∨ gEdge g v.val z.val = 1 := by omega
        have huy_eq : ((gEdge g y1.val y2.val * inU7 g u.val v.val y1.val * inU7 g u.val v.val y2.val : Nat) : Int) =
            (if adjOfG7 g y1 y2 then (1 : Int) else 0) *
            (if adjOfG7 g u y1 || adjOfG7 g v y1 then 1 else 0) *
            (if adjOfG7 g u y2 || adjOfG7 g v y2 then 1 else 0) := by
          unfold inU7 adjOfG7
          rw [Int.natCast_mul, Int.natCast_mul, ← hxy_eq]
          unfold adjOfG7
          cases (gEdge g u.val y1.val == 1 || gEdge g v.val y1.val == 1) <;>
          cases (gEdge g u.val y2.val == 1 || gEdge g v.val y2.val == 1) <;> simp
        unfold inU7 adjOfG7 at huy_eq hxy_eq
        dsimp only [neVal, F]
        unfold zStep7 inU7 adjOfG7
        simp only [huv_e, Bool.false_eq_true, ↓reduceIte]
        rw [← huy_eq, hxy_eq]
        rcases heu with eu | eu
        · simp [eu]
        · rcases hev with ev | ev <;>
          cases (gEdge g u.val a.val == 1 || gEdge g v.val a.val == 1) <;>
          cases (gEdge g u.val b.val == 1 || gEdge g v.val b.val == 1) <;>
          (simp [eu, ev]; unfold W_nea_nat W_nem_nat; omega)
      have hpairNE : ∀ (y1 y2 w0 w1 w2 : Fin 7) (st : Nat × Nat × Nat × Nat),
          neVal (pairNE7 g u.val v.val y1.val y2.val (inU7 g u.val v.val y1.val) (inU7 g u.val v.val y2.val)
            w0.val (inU7 g u.val v.val w0.val) w1.val (inU7 g u.val v.val w1.val) w2.val (inU7 g u.val v.val w2.val) st) =
          neVal st + 2 * (F w1 w2 y1 y2 w0 + F w2 w1 y1 y2 w0 +
                          F w0 w2 y1 y2 w1 + F w2 w0 y1 y2 w1 +
                          F w0 w1 y1 y2 w2 + F w1 w0 y1 y2 w2) := by
        intro y1 y2 w0 w1 w2 st
        unfold pairNE7
        have hu0 : inU7 g u.val v.val w0.val + inU7 g u.val v.val w1.val + inU7 g u.val v.val w2.val - inU7 g u.val v.val w0.val =
            inU7 g u.val v.val w1.val + inU7 g u.val v.val w2.val := by omega
        have hu1 : inU7 g u.val v.val w0.val + inU7 g u.val v.val w1.val + inU7 g u.val v.val w2.val - inU7 g u.val v.val w1.val =
            inU7 g u.val v.val w0.val + inU7 g u.val v.val w2.val := by omega
        have hu2 : inU7 g u.val v.val w0.val + inU7 g u.val v.val w1.val + inU7 g u.val v.val w2.val - inU7 g u.val v.val w2.val =
            inU7 g u.val v.val w0.val + inU7 g u.val v.val w1.val := by omega
        dsimp only
        rw [hu0, hu1, hu2, hz1 y1 y2 w0 w1 w2, hz1 y1 y2 w0 w2 w1, hz1 y1 y2 w1 w2 w0]
        omega
      let r := rem5Fin u v
      have hch : ((evalIneqUV_ne g u.val v.val (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).1 : Int) -
                 ((evalIneqUV_ne g u.val v.val (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).2 : Int) =
                 neVal (pairNE7 g u.val v.val (r 3).val (r 4).val (inU7 g u.val v.val (r 3).val) (inU7 g u.val v.val (r 4).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 2).val (inU7 g u.val v.val (r 2).val)
                 (pairNE7 g u.val v.val (r 2).val (r 4).val (inU7 g u.val v.val (r 2).val) (inU7 g u.val v.val (r 4).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 3).val (inU7 g u.val v.val (r 3).val)
                 (pairNE7 g u.val v.val (r 2).val (r 3).val (inU7 g u.val v.val (r 2).val) (inU7 g u.val v.val (r 3).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 4).val (inU7 g u.val v.val (r 4).val)
                 (pairNE7 g u.val v.val (r 1).val (r 4).val (inU7 g u.val v.val (r 1).val) (inU7 g u.val v.val (r 4).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 2).val (inU7 g u.val v.val (r 2).val) (r 3).val (inU7 g u.val v.val (r 3).val)
                 (pairNE7 g u.val v.val (r 1).val (r 3).val (inU7 g u.val v.val (r 1).val) (inU7 g u.val v.val (r 3).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 2).val (inU7 g u.val v.val (r 2).val) (r 4).val (inU7 g u.val v.val (r 4).val)
                 (pairNE7 g u.val v.val (r 1).val (r 2).val (inU7 g u.val v.val (r 1).val) (inU7 g u.val v.val (r 2).val) (r 0).val (inU7 g u.val v.val (r 0).val) (r 3).val (inU7 g u.val v.val (r 3).val) (r 4).val (inU7 g u.val v.val (r 4).val)
                 (pairNE7 g u.val v.val (r 0).val (r 4).val (inU7 g u.val v.val (r 0).val) (inU7 g u.val v.val (r 4).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 2).val (inU7 g u.val v.val (r 2).val) (r 3).val (inU7 g u.val v.val (r 3).val)
                 (pairNE7 g u.val v.val (r 0).val (r 3).val (inU7 g u.val v.val (r 0).val) (inU7 g u.val v.val (r 3).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 2).val (inU7 g u.val v.val (r 2).val) (r 4).val (inU7 g u.val v.val (r 4).val)
                 (pairNE7 g u.val v.val (r 0).val (r 2).val (inU7 g u.val v.val (r 0).val) (inU7 g u.val v.val (r 2).val) (r 1).val (inU7 g u.val v.val (r 1).val) (r 3).val (inU7 g u.val v.val (r 3).val) (r 4).val (inU7 g u.val v.val (r 4).val)
                 (pairNE7 g u.val v.val (r 0).val (r 1).val (inU7 g u.val v.val (r 0).val) (inU7 g u.val v.val (r 1).val) (r 2).val (inU7 g u.val v.val (r 2).val) (r 3).val (inU7 g u.val v.val (r 3).val) (r 4).val (inU7 g u.val v.val (r 4).val) (0, 0, 0, 0))))))))))) := rfl
      rw [hch, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE, hpairNE]
      have hz0 : neVal (0, 0, 0, 0) = 0 := by dsimp only [neVal]; simp
      rw [hz0]; dsimp only [r]; omega
    · -- Edge case (`gEdge g u v = 1`): match each `pairF` with `pairStep7`!
      have hbody : evalIneqUV g u.val v.val = evalIneqUV_edge g u.val v.val
          (rem5Fin u v 0).val (rem5Fin u v 1).val (rem5Fin u v 2).val (rem5Fin u v 3).val (rem5Fin u v 4).val := by
        have h1 := evalIneqUV_eq_edge g u.val v.val huv_beq huv_e
        dsimp only at h1
        rw [h1, hq0, hq1, hq2, hq3, hq4]
      rw [hbody]
      let edgeVal (st : Nat × Nat × Nat × Nat × Nat × Nat) : Int :=
        ((W_R1_nat * 10000 * st.1 + W_R1e_nat * 10000 * st.2.2.1 + W_R1r_nat * 10000 * st.2.2.2.2.1 : Nat) : Int) -
        ((W_R1_nat * 2088 * st.2.1 + W_R1e_nat * 2088 * st.2.2.2.1 + W_R1r_nat * 2088 * st.2.2.2.2.2 : Nat) : Int)
      have hpairE : ∀ (y1 y2 w0 w1 w2 : Fin 7) (st : Nat × Nat × Nat × Nat × Nat × Nat),
          edgeVal (pairStep7 g u.val v.val y1.val y2.val w0.val w1.val w2.val st) =
          edgeVal st + 2 * (F w1 w2 y1 y2 w0 + F w2 w1 y1 y2 w0 +
                            F w0 w2 y1 y2 w1 + F w2 w0 y1 y2 w1 +
                            F w0 w1 y1 y2 w2 + F w1 w0 y1 y2 w2) := by
        intro y1 y2 w0 w1 w2 st
        rcases st with ⟨a, b, c, d, e, f⟩
        have hnc : (gEdge g y1.val y2.val == 1 &&
            (gEdge g u.val y1.val * gEdge g v.val y2.val + gEdge g u.val y2.val * gEdge g v.val y1.val == 0)) =
            (adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1))) := by
          have h1 := h01 u y1; have h2 := h01 v y2; have h3 := h01 u y2; have h4 := h01 v y1
          have e1 : gEdge g u.val y1.val = 0 ∨ gEdge g u.val y1.val = 1 := by omega
          have e2 : gEdge g v.val y2.val = 0 ∨ gEdge g v.val y2.val = 1 := by omega
          have e3 : gEdge g u.val y2.val = 0 ∨ gEdge g u.val y2.val = 1 := by omega
          have e4 : gEdge g v.val y1.val = 0 ∨ gEdge g v.val y1.val = 1 := by omega
          unfold adjOfG7
          rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;> rcases e4 with e4 | e4 <;>
            simp [e1, e2, e3, e4]
        have hs01 : gEdge g w1.val w0.val = gEdge g w0.val w1.val := gEdge_symm_fin g w1 w0
        have hs02 : gEdge g w2.val w0.val = gEdge g w0.val w2.val := gEdge_symm_fin g w2 w0
        have hs12 : gEdge g w2.val w1.val = gEdge g w1.val w2.val := gEdge_symm_fin g w2 w1
        have hb_w0 := hb_int u w0; have hb_w1 := hb_int u w1; have hb_w2 := hb_int u w2
        have hb_01 := hb_int w0 w1; have hb_10 := hb_int w1 w0
        have hb_02 := hb_int w0 w2; have hb_20 := hb_int w2 w0
        have hb_12 := hb_int w1 w2; have hb_21 := hb_int w2 w1
        dsimp only [edgeVal, F]
        unfold pairStep7
        dsimp only
        rw [hnc]
        have huv_a : adjOfG7 g u v = true := huv_e
        simp only [huv_a, ↓reduceIte, hb_w0, hb_w1, hb_w2, hb_01, hb_10, hb_02, hb_20, hb_12, hb_21, hs01, hs02, hs12]
        cases (adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1))) <;>
          (simp; unfold W_R1_nat W_R1e_nat W_R1r_nat; omega)
      let r := rem5Fin u v
      have hch : ((evalIneqUV_edge g u.val v.val (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).1 : Int) -
                 ((evalIneqUV_edge g u.val v.val (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val).2 : Int) =
                 edgeVal (pairStep7 g u.val v.val (r 3).val (r 4).val (r 0).val (r 1).val (r 2).val
                 (pairStep7 g u.val v.val (r 2).val (r 4).val (r 0).val (r 1).val (r 3).val
                 (pairStep7 g u.val v.val (r 2).val (r 3).val (r 0).val (r 1).val (r 4).val
                 (pairStep7 g u.val v.val (r 1).val (r 4).val (r 0).val (r 2).val (r 3).val
                 (pairStep7 g u.val v.val (r 1).val (r 3).val (r 0).val (r 2).val (r 4).val
                 (pairStep7 g u.val v.val (r 1).val (r 2).val (r 0).val (r 3).val (r 4).val
                 (pairStep7 g u.val v.val (r 0).val (r 4).val (r 1).val (r 2).val (r 3).val
                 (pairStep7 g u.val v.val (r 0).val (r 3).val (r 1).val (r 2).val (r 4).val
                 (pairStep7 g u.val v.val (r 0).val (r 2).val (r 1).val (r 3).val (r 4).val
                 (pairStep7 g u.val v.val (r 0).val (r 1).val (r 2).val (r 3).val (r 4).val (0, 0, 0, 0, 0, 0))))))))))) := rfl
      rw [hch, hpairE, hpairE, hpairE, hpairE, hpairE, hpairE, hpairE, hpairE, hpairE, hpairE]
      have hz0 : edgeVal (0, 0, 0, 0, 0, 0) = 0 := by dsimp only [edgeVal]; simp
      rw [hz0]; dsimp only [r]; omega

/-- Pointwise inequality exact bridge: `sumInj7 (ineqK7 (adjOfG7 g)) = (evalIneqG g).1 - (evalIneqG g).2`. -/
theorem sumInj7_ineqK7_eq (g : Graph7) (h01 : is01G7 g) :
    sumInj7 (ineqK7 (adjOfG7 g)) =
    ((evalIneqG g).1 : Int) - ((evalIneqG g).2 : Int) := by
  -- Split `ineqK7 = rho1Term + edgeOrNeTerm`!
  unfold sumInj7 ineqK7
  have hsplit : sumFin7 (fun u v x1 x2 y1 y2 z : Fin 7 =>
      if isInj7 u v x1 x2 y1 y2 z then
        (let b (a c : Fin 7) : Int := if adjOfG7 g a c then 1 else 0
         let rho1Term : Int := (W_rho1_nat : Int) * (10000 * b u v - 2088)
         let edgeOrNeTerm : Int :=
           if adjOfG7 g u v then
             let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
             (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * b u z * f_r + (W_R1r_nat : Int) * b x1 x2 * f_r
           else
             let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
             let ux1 := inU x1; let ux2 := inU x2
             let axy := b y1 y2; let uy := axy * inU y1 * inU y2
             let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
             let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
             (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
             + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2))
         rho1Term + edgeOrNeTerm)
      else 0) =
      sumFin7 (fun u v x1 x2 y1 y2 z : Fin 7 =>
        if isInj7 u v x1 x2 y1 y2 z then (W_rho1_nat : Int) * (10000 * (if adjOfG7 g u v then 1 else 0) - 2088) else 0) +
      sumFin7 (fun u v x1 x2 y1 y2 z : Fin 7 =>
        if isInj7 u v x1 x2 y1 y2 z then
          (if adjOfG7 g u v then
             let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
             (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adjOfG7 g u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adjOfG7 g x1 x2 then 1 else 0) * f_r
           else
             let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
             let ux1 := inU x1; let ux2 := inU x2
             let axy := if adjOfG7 g y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
             let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
             let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
             (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
             + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2)))
        else 0) := by
    rw [← sumFin7_add]
    apply sumFin7_congr; intro u v x1 x2 y1 y2 z
    cases isInj7 u v x1 x2 y1 y2 z <;> simp
  rw [hsplit]
  -- Part 1: rho1Term matches `rhoTerm` in `evalIneqG`!
  have hrho1 : sumFin7 (fun u v x1 x2 y1 y2 z : Fin 7 =>
      if isInj7 u v x1 x2 y1 y2 z then (W_rho1_nat : Int) * (10000 * (if adjOfG7 g u v then 1 else 0) - 2088) else 0) =
      let eCnt : Nat := 2 * (g.e01 + g.e02 + g.e03 + g.e04 + g.e05 + g.e06 + g.e12 + g.e13 + g.e14 + g.e15 + g.e16 +
                             g.e23 + g.e24 + g.e25 + g.e26 + g.e34 + g.e35 + g.e36 + g.e45 + g.e46 + g.e56)
      ((W_rho1_nat * 1200000 * eCnt : Nat) : Int) - ((W_rho1_nat * 10523520 : Nat) : Int) := by
    unfold sumFin7
    have hpair : ∀ u v : Fin 7,
        sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
          if isInj7 u v x1 x2 y1 y2 z then (W_rho1_nat : Int) * (10000 * (if adjOfG7 g u v then 1 else 0) - 2088) else 0))))) =
        if u ≠ v then 120 * ((W_rho1_nat : Int) * (10000 * (gEdge g u.val v.val : Int) - 2088)) else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv
        have hz : ∀ x1 x2 y1 y2 z : Fin 7, isInj7 u u x1 x2 y1 y2 z = false := by intro _ _ _ _ _; unfold isInj7; simp
        simp only [hz, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, sumFin_const]; grind
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte]
        have hcnt := sumInj5_fin7_ones u v huv
        have hb : (if adjOfG7 g u v then (1 : Int) else 0) = (gEdge g u.val v.val : Int) := by
          have := b2n_adjOfG7 g h01 u v; unfold b2n at this; cases ha : adjOfG7 g u v <;> simp [ha] at this ⊢ <;> omega
        rw [hb]
        let C : Int := (W_rho1_nat : Int) * (10000 * (gEdge g u.val v.val : Int) - 2088)
        have hmul : sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
            if isInj7 u v x1 x2 y1 y2 z then C else 0))))) =
            C * sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
              if isInj7 u v x1 x2 y1 y2 z then (1 : Int) else 0))))) := by
          rw [← sumFin_mul_left]; apply sumFin_congr; intro x1
          rw [← sumFin_mul_left]; apply sumFin_congr; intro x2
          rw [← sumFin_mul_left]; apply sumFin_congr; intro y1
          rw [← sumFin_mul_left]; apply sumFin_congr; intro y2
          rw [← sumFin_mul_left]; apply sumFin_congr; intro z
          cases isInj7 u v x1 x2 y1 y2 z <;> simp
        rw [hmul, hcnt]; grind
    rw [sumFin_congr _ _ (fun u => sumFin_congr _ _ (hpair u))]
    have hsplit_pair : sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 =>
        if u ≠ v then 120 * ((W_rho1_nat : Int) * (10000 * (gEdge g u.val v.val : Int) - 2088)) else 0)) =
        ((W_rho1_nat * 1200000 : Nat) : Int) * sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if u ≠ v then (gEdge g u.val v.val : Int) else 0)) -
        ((W_rho1_nat * 250560 : Nat) : Int) * sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => if u ≠ v then (1 : Int) else 0)) := by
      rw [← sumFin_mul_left, ← sumFin_mul_left]
      have hs1 : ∀ (c : Int) (f : Fin 7 → Fin 7 → Int),
          sumFin (fun u : Fin 7 => c * sumFin (fun v : Fin 7 => f u v)) =
          sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => c * f u v)) :=
        fun c f => sumFin_congr _ _ (fun u => (sumFin_mul_left c (f u)).symm)
      rw [hs1, hs1]
      have hsub2 : ∀ (A B : Fin 7 → Fin 7 → Int),
          sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => A u v)) -
          sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => B u v)) =
          sumFin (fun u : Fin 7 => sumFin (fun v : Fin 7 => A u v - B u v)) := by
        intro A B
        have hsub1 : ∀ (f g : Fin 7 → Int), sumFin f - sumFin g = sumFin (fun x => f x - g x) := by
          intro f g; have := sumFin_add (fun x => f x - g x) g
          have hc : sumFin (fun x => f x - g x + g x) = sumFin f := sumFin_congr _ _ (fun x => by omega)
          omega
        rw [hsub1]; apply sumFin_congr; intro u; exact hsub1 _ _
      rw [hsub2]
      apply sumFin_congr; intro u; apply sumFin_congr; intro v
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, Int.mul_one]
        unfold W_rho1_nat; omega
    rw [hsplit_pair, sumFin7_gEdge g, sumFin7_offdiag_ones]
    unfold W_rho1_nat; dsimp only; omega
  -- Part 2: combine ∑_{u, v} evalIneqUV = evalIneqG!
  have hpart2 : sumFin7 (fun u v x1 x2 y1 y2 z : Fin 7 =>
      if isInj7 u v x1 x2 y1 y2 z then
        (if adjOfG7 g u v then
           let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
           (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adjOfG7 g u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adjOfG7 g x1 x2 then 1 else 0) * f_r
         else
           let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
           let ux1 := inU x1; let ux2 := inU x2
           let axy := if adjOfG7 g y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
           let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
           let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
           (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
           + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2)))
      else 0) =
      let rest := addPN (addPN (addPN (evalIneqU g 0) (evalIneqU g 1)) (addPN (evalIneqU g 2) (evalIneqU g 3)))
                        (addPN (addPN (evalIneqU g 4) (evalIneqU g 5)) (evalIneqU g 6))
      (rest.1 : Int) - (rest.2 : Int) := by
    unfold sumFin7
    have hu_eq : ∀ u : Fin 7,
        sumFin (fun v => sumFin (fun x1 => sumFin (fun x2 => sumFin (fun y1 => sumFin (fun y2 => sumFin (fun z =>
          if isInj7 u v x1 x2 y1 y2 z then
            (if adjOfG7 g u v then
               let f_r : Int := 10000 * (if adjOfG7 g y1 y2 && !((adjOfG7 g u y1 && adjOfG7 g v y2) || (adjOfG7 g u y2 && adjOfG7 g v y1)) then 1 else 0) - 2088
               (W_R1_nat : Int) * f_r + (W_R1e_nat : Int) * (if adjOfG7 g u z then 1 else 0) * f_r + (W_R1r_nat : Int) * (if adjOfG7 g x1 x2 then 1 else 0) * f_r
             else
               let inU (w : Fin 7) : Int := if adjOfG7 g u w || adjOfG7 g v w then 1 else 0
               let ux1 := inU x1; let ux2 := inU x2
               let axy := if adjOfG7 g y1 y2 then (1 : Int) else 0; let uy := axy * inU y1 * inU y2
               let a1z : Int := if adjOfG7 g u z && !adjOfG7 g v z then 1 else 0
               let mz  : Int := if adjOfG7 g u z && adjOfG7 g v z then 1 else 0
               (W_nea_nat : Int) * a1z * (400000 * uy + (1210000 - 4400000 * ux1 + 4000000 * ux1 * ux2) * axy + (-252648 + 918720 * ux1 - 918720 * ux1 * ux2))
               + (W_nem_nat : Int) * mz * (14000000 * uy + (32490000 - 114000000 * ux1 + 100000000 * ux1 * ux2) * axy + (-6783912 + 23803200 * ux1 - 23803200 * ux1 * ux2)))
          else 0)))))) =
        ((evalIneqU g u.val).1 : Int) - ((evalIneqU g u.val).2 : Int) := by
      intro u
      rw [sumFin_congr _ _ (sumInj7_ineqK7_uv g h01 u)]
      simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, evalIneqU, addPN]
      omega
    rw [sumFin_congr _ _ hu_eq]
    simp only [sumFin, finRange7_eq, List.foldl_cons, List.foldl_nil, addPN]
    omega
  rw [hrho1, hpart2]
  unfold evalIneqG addPN
  dsimp only
  omega

/-- **Complete Certificate-to-Kernel Bridge:**
    For any 0-1 `Graph7` `g`, `sumInj7 (K7 (adjOfG7 g)) = 2 * ((evalCertG g).1 - (evalCertG g).2)`! -/
theorem sumInj7_K7_eq_two_evalCertG (g : Graph7) (h01 : is01G7 g) :
    sumInj7 (K7 (adjOfG7 g)) =
    2 * (((evalCertG g).1 : Int) - ((evalCertG g).2 : Int)) := by
  have hK : sumInj7 (K7 (adjOfG7 g)) =
      2 * sumInj7 (ineqK7 (adjOfG7 g)) + sumInj7 (sosBlk0K7 (adjOfG7 g)) + sumInj7 (sosBlk123K7 (adjOfG7 g)) := by
    unfold sumInj7 K7 sosK7
    rw [← sumFin7_mul_left, ← sumFin7_add, ← sumFin7_add]
    apply sumFin7_congr; intro v0 v1 v2 v3 v4 v5 v6
    cases isInj7 v0 v1 v2 v3 v4 v5 v6 <;> simp <;> omega
  rw [hK, sumInj7_ineqK7_eq g h01, sumInj7_sosBlk0_eq g h01, sumInj7_sosBlk123_eq g h01]
  unfold evalCertG addPN
  omega

/-- Every induced 7-vertex subgraph of any triangle-free simple graph has `sumInj7 (K7 H) ≤ -2 * CERT_MARGIN_NAT`! -/
theorem sumInj7_K7_le_neg_margin (H : Fin 7 → Fin 7 → Bool)
    (h_irrefl : ∀ x, H x x = false)
    (h_symm : ∀ x y, H x y = H y x)
    (h_tf : ∀ u v w, H u v = true → H v w = true → H u w = false) :
    sumInj7 (K7 H) ≤ -2 * (CERT_MARGIN_NAT : Int) := by
  obtain ⟨idx, π, hpinj, hpsurj, hadj⟩ := exists_iso_canon7 H h_irrefl h_symm h_tf
  have hiso : ∀ i j : Fin 7, H (π i) (π j) = adjOfG7 (canonG7 idx.val) i j := fun i j => by
    rw [hadj i j, canonG7_adj_eq idx i j]
  rw [sumInj7_K7_iso_invar H (adjOfG7 (canonG7 idx.val)) π hpinj hpsurj hiso]
  rw [sumInj7_K7_eq_two_evalCertG (canonG7 idx.val) (canonG7_01 idx)]
  have hcert := checkCert_all idx
  unfold checkCertOne at hcert
  have hle : (evalCertG (canonG7 idx.val)).1 + CERT_MARGIN_NAT ≤ (evalCertG (canonG7 idx.val)).2 :=
    of_decide_eq_true hcert
  omega

/-- **MAIN THEOREM (Erdős Problem #128 — Unconditional Upper Bound `261 / 10000 = 0.0261`):**
    Complete zero-dependency proof via blow-up Flag Algebras (`N = 7`, 107 graphs, 18 exact rational squares)
    and pure-integer concavity rounding! -/
theorem erdos_128_sparse_half_261_10000_proof
    (n : Nat)
    (adj : Fin n → Fin n → Bool)
    (h_irrefl : ∀ v : Fin n, adj v v = false)
    (h_symm : ∀ u v : Fin n, adj u v = adj v u)
    (h_tf : ∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) :
    ∃ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 ∧
      10000 * ordEdgesSub adj S ≤ 522 * n * n := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨fun _ => false, by decide, by unfold ordEdgesSub; simp⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  apply Classical.byContradiction
  intro hno_ex
  have hno : ∀ S : Fin n → Bool,
      (List.finRange n).countP (fun v => S v) = n / 2 →
      2 * 261 * n * n < 10000 * ordEdgesSub adj S := by
    intro S hS
    apply Classical.byContradiction
    intro hle
    exact hno_ex ⟨S, hS, by grind⟩
  -- Choose blow-up factor m = 10^10 so M = m * n makes the O(M^6) collision error strictly smaller than the O(M^7) margin!
  let m : Nat := 10000000000
  have hm : 0 < m := by decide
  let M : Nat := m * n
  have hM_ge : m ≤ M := Nat.le_mul_of_pos_right m hn
  let adjM := blowupAdj hm adj
  -- 1. Blow-up positivity: 0 ≤ sumFin7 (K7 adjM) = sumInj7 (K7 adjM) + sumNonInj7 (K7 adjM)
  have hpos : 0 ≤ sumFin7 (K7 adjM) := sumFin7_K7_blowup_nonneg hm adj h_irrefl h_symm h_tf hn hno
  rw [sumFin7_split] at hpos
  -- 2. Upper bound on non-injective collisions: sumNonInj7 (K7 adjM) ≤ 21 * B_MAX * M^6
  let M6 : Int := (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int)
  have hnoninj_le : sumNonInj7 (K7 adjM) ≤ 21 * B_MAX * M6 := by
    have h1 : sumNonInj7 (K7 adjM) ≤ B_MAX * sumNonInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) := by
      unfold sumNonInj7
      rw [← sumFin7_mul_left]
      apply sumFin7_le; intro v0 v1 v2 v3 v4 v5 v6
      cases isInj7 v0 v1 v2 v3 v4 v5 v6
      · simp only [Bool.not_false, ↓reduceIte, Int.mul_one]
        exact K7_le_bound adjM v0 v1 v2 v3 v4 v5 v6
      · simp
    have h2 := sumNonInj7_ones_le M
    have hB : 0 ≤ B_MAX := by unfold B_MAX; omega
    have h3 : B_MAX * sumNonInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) ≤ B_MAX * (21 * M6) :=
      Int.mul_le_mul_of_nonneg_left h2 hB
    have h4 : B_MAX * (21 * M6) = 21 * B_MAX * M6 := by grind
    omega
  -- 3. Upper bound on injective sum via permutation averaging + 107-graph certificate!
  have hinj_le : 5040 * sumInj7 (K7 adjM) ≤ (-2 * (CERT_MARGIN_NAT : Int)) * sumInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) := by
    rw [sumInj7_perm_avg adjM]
    unfold sumInj7
    rw [← sumFin7_mul_left]
    apply sumFin7_le; intro v0 v1 v2 v3 v4 v5 v6
    cases isInj7 v0 v1 v2 v3 v4 v5 v6
    · simp
    · simp only [↓reduceIte, Int.mul_one]
      exact sumInj7_K7_le_neg_margin (induced7 adjM v0 v1 v2 v3 v4 v5 v6)
        (fun x => h_irrefl _)
        (fun x y => h_symm _ _)
        (fun u v w h1 h2 => h_tf _ _ _ h1 h2)
  -- 4. Lower bound on count of injective 7-tuples: M^7 - 21 * M^6 ≤ sumInj7 1
  have hcnt_ge : ((M : Int) - 21) * M6 ≤ sumInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) := by
    have hsp := sumFin7_split (M := M) (fun _ _ _ _ _ _ _ => (1 : Int))
    rw [sumFin7_const] at hsp
    have hni := sumNonInj7_ones_le M
    have heq : (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * (M : Int) * 1 = (M : Int) * M6 := by
      dsimp only [M6]; grind
    rw [heq] at hsp
    have : ((M : Int) - 21) * M6 = (M : Int) * M6 - 21 * M6 := by grind
    omega
  -- 5. Combine: 2 * CERT_MARGIN_NAT * (M - 21) * M6 ≤ 5040 * 21 * B_MAX * M6 -> Contradiction!
  have hcert_bound : 2 * (CERT_MARGIN_NAT : Int) * (((M : Int) - 21) * M6) ≤ 5040 * (21 * B_MAX * M6) := by
    have hmc : 0 ≤ 2 * (CERT_MARGIN_NAT : Int) := by unfold CERT_MARGIN_NAT; omega
    have hmul := Int.mul_le_mul_of_nonneg_left hcnt_ge hmc
    have hcomb : -5040 * (21 * B_MAX * M6) ≤ 5040 * sumInj7 (K7 adjM) := by omega
    have hneg : (-2 * (CERT_MARGIN_NAT : Int)) * sumInj7 (M := M) (fun _ _ _ _ _ _ _ => 1) =
        -(2 * (CERT_MARGIN_NAT : Int) * sumInj7 (M := M) (fun _ _ _ _ _ _ _ => 1)) := by grind
    rw [hneg] at hinj_le
    omega
  have hM6_pos : 0 < M6 := by
    have hMp : (0 : Int) < (M : Int) := by omega
    dsimp only [M6]
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hMp hMp) hMp) hMp) hMp) hMp
  have hgap_pos : 0 < 2 * (CERT_MARGIN_NAT : Int) * ((M : Int) - 21) - 5040 * 21 * B_MAX := by
    unfold CERT_MARGIN_NAT B_MAX
    dsimp only [m] at hM_ge
    have hM_int : (10000000000 : Int) ≤ (M : Int) := Int.ofNat_le.mpr hM_ge
    omega
  have hstrict : 0 < (2 * (CERT_MARGIN_NAT : Int) * ((M : Int) - 21) - 5040 * 21 * B_MAX) * M6 :=
    Int.mul_pos hgap_pos hM6_pos
  have halg : (2 * (CERT_MARGIN_NAT : Int) * ((M : Int) - 21) - 5040 * 21 * B_MAX) * M6 =
      2 * (CERT_MARGIN_NAT : Int) * (((M : Int) - 21) * M6) - 5040 * (21 * B_MAX * M6) := by grind
  omega

end Erdos128
