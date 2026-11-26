module

@[expose] public section

namespace Erdos128

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc x => acc + f x) 0

/-- Finite sum of a `Nat`-valued function over `Fin n`. -/
def sumFinNat {n : Nat} (f : Fin n → Nat) : Nat :=
  (List.finRange n).foldl (fun acc x => acc + f x) 0

/-- Ordered edge count inside a boolean subset `S : Fin n → Bool` (matches `Challenge.lean`). -/
def ordEdgesSub {n : Nat} (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc u =>
    if S u then
      acc + (List.finRange n).countP (fun v => S v && adj u v)
    else acc) 0

/-- Helper lemma: `foldl (acc + f x) init l = init + foldl (acc + f x) 0 l` for `Int`. -/
theorem foldl_add_int {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem foldl_add_nat {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

theorem foldl_sum_add_int {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun x => f x + g x) (f a + g a)]
    rw [foldl_add_int t f (f a), foldl_add_int t g (g a), ih]
    omega

theorem foldl_sum_sub_int {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x - g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 - l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun x => f x - g x) (f a - g a)]
    rw [foldl_add_int t f (f a), foldl_add_int t g (g a), ih]
    omega

theorem foldl_sum_mul_left_int {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun x => c * f x) (c * f a)]
    rw [foldl_add_int t f (f a), ih, Int.mul_add]

theorem foldl_sum_mul_right_int {α : Type} (l : List α) (f : α → Int) (c : Int) :
    l.foldl (fun acc x => acc + f x * c) 0 = l.foldl (fun acc x => acc + f x) 0 * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun x => f x * c) (f a * c)]
    rw [foldl_add_int t f (f a), ih, Int.add_mul]

theorem foldl_sum_const_int {α : Type} (l : List α) (c : Int) :
    l.foldl (fun acc (_ : α) => acc + c) 0 = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.length_cons, Int.zero_add]
    rw [foldl_add_int t (fun _ => c) c, ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
    omega

theorem foldl_sum_le_int {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    l.foldl (fun acc x => acc + f x) 0 ≤ l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t f (f a), foldl_add_int t g (g a)]
    have ha := h a (List.Mem.head t)
    have ht := ih (fun x hx => h x (List.Mem.tail a hx))
    omega

theorem foldl_sum_nonneg_int {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  have h0 : l.foldl (fun acc (_ : α) => acc + (0 : Int)) 0 = 0 := by
    rw [foldl_sum_const_int]; simp
  exact Int.le_trans (Int.le_of_eq h0.symm) (foldl_sum_le_int l (fun _ => 0) f h)

theorem foldl_sum_congr_int {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t f (f a), foldl_add_int t g (g a)]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem foldl_sum_swap_int {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    la.foldl (fun acc a => acc + lb.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
    lb.foldl (fun acc b => acc + la.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction la with
  | nil =>
    simp only [List.foldl_nil]
    have : lb.foldl (fun acc (_ : β) => acc + (0 : Int)) 0 = 0 := by
      rw [foldl_sum_const_int]; simp
    exact this.symm
  | cons a t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int t (fun a' => lb.foldl (fun acc2 b => acc2 + f a' b) 0)]
    rw [ih, ← foldl_sum_add_int lb]
    apply foldl_sum_congr_int lb
    intro b _
    exact (foldl_add_int t (fun a' => f a' b) (f a b)).symm

theorem foldl_sum_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat t (fun x => f x + g x) (f a + g a)]
    rw [foldl_add_nat t f (f a), foldl_add_nat t g (g a), ih]
    omega

theorem foldl_sum_mul_left_nat {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat t (fun x => c * f x) (c * f a)]
    rw [foldl_add_nat t f (f a), ih, Nat.mul_add]

theorem foldl_sum_congr_nat {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) 0 = l.foldl (fun acc x => acc + g x) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat t f (f a), foldl_add_nat t g (g a)]
    rw [h a (List.Mem.head t), ih (fun x hx => h x (List.Mem.tail a hx))]

theorem foldl_nat_to_int {α : Type} (l : List α) (f : α → Nat) :
    ((l.foldl (fun acc x => acc + f x) 0 : Nat) : Int) =
    l.foldl (fun acc x => acc + (f x : Int)) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Nat.zero_add, Int.zero_add]
    rw [foldl_add_nat t f (f a), foldl_add_int t (fun x => (f x : Int)) (f a : Int)]
    rw [Int.natCast_add, ih]

theorem countP_eq_foldl_nat {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = l.foldl (fun acc x => acc + if p x then 1 else 0) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.foldl_cons, Nat.zero_add]
    rw [foldl_add_nat t (fun x => if p x then 1 else 0) (if p a then 1 else 0), ← ih]
    cases p a <;> simp <;> omega

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun x => f x + g x) = sumFin f + sumFin g :=
  foldl_sum_add_int (List.finRange n) f g

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun x => f x - g x) = sumFin f - sumFin g :=
  foldl_sum_sub_int (List.finRange n) f g

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun x => c * f x) = c * sumFin f :=
  foldl_sum_mul_left_int (List.finRange n) c f

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun x => f x * c) = sumFin f * c :=
  foldl_sum_mul_right_int (List.finRange n) f c

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin (fun (_ : Fin n) => c) = (n : Int) * c := by
  unfold sumFin
  rw [foldl_sum_const_int, List.length_finRange]

theorem sumFin_le {n : Nat} (f g : Fin n → Int) (h : ∀ x : Fin n, f x ≤ g x) :
    sumFin f ≤ sumFin g :=
  foldl_sum_le_int (List.finRange n) f g (fun x _ => h x)

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ x : Fin n, 0 ≤ f x) :
    0 ≤ sumFin f :=
  foldl_sum_nonneg_int (List.finRange n) f (fun x _ => h x)

theorem sumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ x : Fin n, f x = g x) :
    sumFin f = sumFin g :=
  foldl_sum_congr_int (List.finRange n) f g (fun x _ => h x)

theorem sumFin_swap {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) :=
  foldl_sum_swap_int (List.finRange n) (List.finRange m) f

theorem sumFin_natCast {n : Nat} (f : Fin n → Nat) :
    (sumFinNat f : Int) = sumFin (fun x => (f x : Int)) :=
  foldl_nat_to_int (List.finRange n) f

/-- Single-point delta sum over `List.finRange n`. -/
theorem foldl_ite_eq_int {α : Type} [DecidableEq α] (l : List α) (a : α) (c : Int)
    (hnd : l.Nodup) :
    l.foldl (fun acc x => acc + if x = a then c else 0) 0 = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int tl (fun x => if x = a then c else 0) (if hd = a then c else 0)]
    have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
    have hnot : hd ∉ tl := (List.nodup_cons.mp hnd).1
    rw [ih hnd_tl]
    by_cases hha : hd = a
    · subst hha
      have : hd ∉ tl := hnot
      simp [this]
    · have hne : a ≠ hd := fun h => hha h.symm
      simp [hha, hne]

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    sumFin (fun x : Fin n => if x = a then c else 0) = c := by
  unfold sumFin
  rw [foldl_ite_eq_int (List.finRange n) a c (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem sumFin_ite_eq_right {n : Nat} (a : Fin n) (c : Int) :
    sumFin (fun x : Fin n => if a = x then c else 0) = c := by
  have h : sumFin (fun x : Fin n => if a = x then c else 0) =
      sumFin (fun x : Fin n => if x = a then c else 0) := by
    apply sumFin_congr
    intro x
    by_cases hax : a = x
    · subst hax; simp
    · have hxa : x ≠ a := fun h => hax h.symm
      simp [hax, hxa]
  rw [h, sumFin_ite_eq]

/-- Relating `ordEdgesSub` to a double `sumFinNat`. -/
theorem ordEdgesSub_eq_sumFinNat {n : Nat} (adj : Fin n → Fin n → Bool) (S : Fin n → Bool) :
    ordEdgesSub adj S =
    sumFinNat (fun u => sumFinNat (fun v => if S u && S v && adj u v then 1 else 0)) := by
  unfold ordEdgesSub sumFinNat
  have h : ∀ l : List (Fin n),
      l.foldl (fun acc u => if S u then acc + (List.finRange n).countP (fun v => S v && adj u v) else acc) 0 =
      l.foldl (fun acc u => acc + (List.finRange n).foldl (fun acc2 v => acc2 + if S u && S v && adj u v then 1 else 0) 0) 0 := by
    intro l
    have hstep : ∀ (u : Fin n),
        (if S u then (List.finRange n).countP (fun v => S v && adj u v) else 0) =
        (List.finRange n).foldl (fun acc2 v => acc2 + if S u && S v && adj u v then 1 else 0) 0 := by
      intro u
      cases hSu : S u
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h0 : ∀ (l2 : List (Fin n)) (init : Nat), l2.foldl (fun acc2 (_ : Fin n) => acc2 + 0) init = init := by
          intro l2
          induction l2 with
          | nil => intro init; rfl
          | cons _ t ih => intro init; simp only [List.foldl_cons, Nat.add_zero]; exact ih init
        exact (h0 (List.finRange n) 0).symm
      · simp only [Bool.true_and, ↓reduceIte]
        exact countP_eq_foldl_nat (List.finRange n) (fun v => S v && adj u v)
    have h1 : ∀ (l : List (Fin n)) (init : Nat),
        l.foldl (fun acc u => if S u then acc + (List.finRange n).countP (fun v => S v && adj u v) else acc) init =
        l.foldl (fun acc u => acc + if S u then (List.finRange n).countP (fun v => S v && adj u v) else 0) init := by
      intro l init
      induction l generalizing init with
      | nil => rfl
      | cons a t ih =>
        simp only [List.foldl_cons]
        cases S a <;> simp [ih]
    rw [h1 l 0]
    exact foldl_sum_congr_nat l _ _ (fun u _ => hstep u)
  exact h (List.finRange n)

/-- Bijection invariance of `sumFin`: any bijection `f : Fin n → Fin n` preserves `sumFin`. -/
theorem foldl_perm_int {α : Type} {l1 l2 : List α} (hperm : l1.Perm l2) (g : α → Int) :
    l1.foldl (fun acc x => acc + g x) 0 = l2.foldl (fun acc x => acc + g x) 0 := by
  induction hperm with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int _ g (g a), foldl_add_int _ g (g a), ih]
  | swap x y l =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_int l g (g y + g x), foldl_add_int l g (g x + g y)]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    have : x = a := hinj x a hfx
    subst this
    exact hnd.1 hx

theorem sumFin_perm {n : Nat} (π : Fin n → Fin n)
    (hinj : ∀ x y, π x = π y → x = y) (hsurj : ∀ y, ∃ x, π x = y) (g : Fin n → Int) :
    sumFin (fun x => g (π x)) = sumFin g := by
  unfold sumFin
  have hmap : (List.finRange n).foldl (fun acc x => acc + g (π x)) 0 =
      ((List.finRange n).map π).foldl (fun acc y => acc + g y) 0 := by
    have hgen : ∀ (l : List (Fin n)) (init : Int),
        l.foldl (fun acc x => acc + g (π x)) init =
        (l.map π).foldl (fun acc y => acc + g y) init := by
      intro l init
      induction l generalizing init with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
    exact hgen (List.finRange n) 0
  rw [hmap]
  apply foldl_perm_int _ g
  have hnd1 : ((List.finRange n).map π).Nodup :=
    nodup_map_of_inj hinj (List.nodup_finRange n)
  have hnd2 : (List.finRange n).Nodup := List.nodup_finRange n
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro y
  constructor
  · intro _; exact List.mem_finRange y
  · intro _
    obtain ⟨x, hx⟩ := hsurj y
    exact List.mem_map.mpr ⟨x, List.mem_finRange x, hx⟩

end Erdos128
