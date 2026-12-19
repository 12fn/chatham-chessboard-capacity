/-
  ChathamCert/Main.lean -- kernel-checked upper bounds for the full capacity of m × 3 and m × 4 boards
  (Chatham, Recreational Math. Mag. 13(22) (2026) 21–30, Open problem 1).

  Main results:
    `ChathamCert.upper_bound_width3 : Legal a → count a ≤ f m 3`   for every m and every a : Board m 3
    `ChathamCert.upper_bound_width4 : Legal a → count a ≤ f m 4`   for every m and every a : Board m 4
  The board model (`Piece`, `attacks`, `Board`, `Legal`, `count`) is the paper's coordinate definition, with all
  seven piece types (K, Q, R, B, N, white pawn W, black pawn P), attacks colour-blind and without blocking.
  The finite facts `check3`, `check3_empty`, `check4` are proved by `decide +kernel` in `ChathamCert/Comp.lean`.
-/
import Mathlib
import ChathamCert.Comp

namespace ChathamCert

open Finset

/-! ## 1. The board model -/

inductive Piece | K | Q | R | B | N | W | P
  deriving DecidableEq, Repr

/-- Chatham's coordinate rules (Section 1 of the paper).  `attacks p i j u v`: a piece `p` on square `(i, j)` (row `i`
counted from the top, column `j` from the left) attacks a piece on square `(u, v)`.  The paper prints the knight's last
square as `(i+2, j+2)`; the preceding sentence (opposite corner of a 2×3 or 3×2 rectangle) gives `(i+2, j+1)`, which
is what is used here.  `Legal` below only ever applies `attacks` to two different squares. -/
def attacks : Piece → ℤ → ℤ → ℤ → ℤ → Prop
  | .K, i, j, u, v => |u - i| ≤ 1 ∧ |v - j| ≤ 1
  | .R, i, j, u, v => u = i ∨ v = j
  | .B, i, j, u, v => i + j = u + v ∨ i - j = u - v
  | .Q, i, j, u, v => (u = i ∨ v = j) ∨ (i + j = u + v ∨ i - j = u - v)
  | .N, i, j, u, v => (|u - i| = 1 ∧ |v - j| = 2) ∨ (|u - i| = 2 ∧ |v - j| = 1)
  | .W, i, j, u, v => u = i - 1 ∧ (v = j - 1 ∨ v = j + 1)
  | .P, i, j, u, v => u = i + 1 ∧ (v = j - 1 ∨ v = j + 1)

/-- an arrangement of pieces on the `m × n` board (`none` = empty square) -/
abbrev Board (m n : ℕ) := Fin m → Fin n → Option Piece

/-- no piece attacks another piece -/
def Legal {m n : ℕ} (a : Board m n) : Prop :=
  ∀ (i u : Fin m) (j v : Fin n) (p q : Piece), a i j = some p → a u v = some q → (i, j) ≠ (u, v) →
    ¬ attacks p (i : ℕ) (j : ℕ) (u : ℕ) (v : ℕ)

/-- the number of pieces -/
def count {m n : ℕ} (a : Board m n) : ℕ :=
  (univ.filter fun s : Fin m × Fin n => (a s.1 s.2).isSome).card

/-- The claimed full capacity: for `m, n ≥ 3`,
`f m n = ⌈2m/3⌉ n + [n odd] (m = 3 ? 1 : 2 - m mod 3) + [3 ∣ m, n ≡ 2 (mod 4), n ≥ 6] + [m = 3, n ≡ 3 (mod 4)]`;
for `m ≤ 2` it is `m n`. -/
def f (m n : ℕ) : ℕ :=
  if m ≤ 2 then m * n else
    (2 * m + 2) / 3 * n
      + (if n % 2 = 0 then 0 else if m = 3 then 1 else 2 - m % 3)
      + (if m % 3 = 0 ∧ n % 4 = 2 ∧ 6 ≤ n then 1 else 0)
      + (if m = 3 ∧ n % 4 = 3 then 1 else 0)

/-! ## 2. Generic facts about the row model of `Comp.lean` -/

theorem mem_allLists : ∀ (n : ℕ) (r : List ℕ), r.length = n → (∀ c ∈ r, c < 5) → r ∈ allLists n
  | 0, [], _, _ => by simp [allLists]
  | n + 1, c :: r, hl, hc => by
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨c, hc c (by simp), r, mem_allLists n r (by simpa using hl) (fun x hx => hc x (by simp [hx])), rfl⟩

theorem mem_allD : ∀ (n : ℕ) (D : List Bool), D.length = n → D ∈ allD n
  | 0, [], _ => by simp [allD]
  | n + 1, b :: D, hl => by
    simp only [allD, List.mem_flatMap, List.mem_map]
    exact ⟨b, by cases b <;> simp, D, mem_allD n D (by simpa using hl), rfl⟩

theorem tripleOK_spec {w : ℕ} {P : List Bool → List ℕ → List ℕ → List ℕ → Bool} (h : tripleOK w P = true)
    {D : List Bool} {A B C : List ℕ} (hD : D ∈ allD w) (hA : A ∈ rowsOf w D) (hB : B ∈ rowsOf w D)
    (hC : C ∈ rowsOf w D) (h1 : compat w A B 1 = true) (h2 : compat w B C 1 = true)
    (h3 : compat w A C 2 = true) : P D A B C = true := by
  unfold tripleOK at h
  rw [List.all_eq_true] at h
  have h' := h D hD
  rw [List.all_eq_true] at h'
  have h'' := h' B hB
  unfold checkB at h''
  rw [List.all_eq_true] at h''
  have h''' := h'' A (List.mem_filter.2 ⟨hA, h1⟩)
  rw [List.all_eq_true] at h'''
  have := h''' C (List.mem_filter.2 ⟨hC, h2⟩)
  simpa [h3] using this

theorem cnt_le_length : ∀ r : List ℕ, cnt r ≤ r.length
  | [] => by simp [cnt]
  | c :: r => by
    have := cnt_le_length r
    simp only [cnt, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    split <;> omega

/-! ## 3. From a board to a sequence of model rows -/

/-- the model value of a square: K, Q, B, W ↦ 1 (they attack at least what a white pawn attacks), P ↦ 2, N ↦ 3,
R ↦ 4 -/
def absCell : Option Piece → ℕ
  | none => 0
  | some .K => 1
  | some .Q => 1
  | some .B => 1
  | some .W => 1
  | some .P => 2
  | some .N => 3
  | some .R => 4

theorem absCell_le (x : Option Piece) : absCell x ≤ 4 := by
  rcases x with _ | p
  · simp [absCell]
  · cases p <;> simp [absCell]

theorem absCell_eq_zero (x : Option Piece) : absCell x = 0 ↔ x = none := by
  rcases x with _ | p
  · simp [absCell]
  · cases p <;> simp [absCell]

/-- Lemma 2 in the form needed: whatever a model piece attacks, the real piece attacks too. -/
theorem matt_sound (p : Piece) (i j u v : ℤ) (h : matt (absCell (some p)) (u - i) (v - j) = true) :
    attacks p i j u v := by
  cases p <;> simp only [absCell, matt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h <;>
    simp only [attacks]
  · -- K
    rcases h with ⟨h1, h2 | h2⟩ <;> constructor <;> rw [abs_le] <;> constructor <;> omega
  · -- Q
    rcases h with ⟨h1, h2 | h2⟩ <;> right <;> omega
  · -- R: the model rook-row piece attacks nothing
    simp at h
  · -- B
    rcases h with ⟨h1, h2 | h2⟩ <;> omega
  · -- N
    have e1 : ∀ x : ℤ, x.natAbs = 1 → |x| = 1 := fun x hx => by
      rw [Int.abs_eq_natAbs, hx]; rfl
    have e2 : ∀ x : ℤ, x.natAbs = 2 → |x| = 2 := fun x hx => by
      rw [Int.abs_eq_natAbs, hx]; rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e1 _ h1, e2 _ h2⟩
    · exact Or.inr ⟨e2 _ h1, e1 _ h2⟩
  · -- W
    rcases h with ⟨h1, h2 | h2⟩ <;> constructor <;> omega
  · -- P
    rcases h with ⟨h1, h2 | h2⟩ <;> constructor <;> omega

variable {m w : ℕ}

/-- the model row of row `i` -/
def absRow (a : Board m w) (i : Fin m) : List ℕ := List.ofFn fun j => absCell (a i j)

/-- the rook columns -/
def Dof (a : Board m w) : List Bool := List.ofFn fun j : Fin w => decide (∃ i, a i j = some .R)

theorem getD_absRow (a : Board m w) (i : Fin m) {x : ℕ} (hx : x < w) :
    (absRow a i).getD x 0 = absCell (a i ⟨x, hx⟩) := by
  simp [absRow, List.getD_eq_getElem?_getD, hx]

theorem getD_Dof (a : Board m w) {x : ℕ} (hx : x < w) :
    (Dof a).getD x false = decide (∃ i, a i ⟨x, hx⟩ = some .R) := by
  simp [Dof, List.getD_eq_getElem?_getD, hx]

theorem rook_row {a : Board m w} (h : Legal a) {i : Fin m} {j0 j : Fin w} (hR : a i j0 = some .R)
    (hj : j ≠ j0) : a i j = none := by
  rcases hq : a i j with _ | q
  · rfl
  · exact absurd (Or.inl rfl) (h i i j0 j .R q hR hq (by simp [Ne.symm hj]))

theorem rook_col {a : Board m w} (h : Legal a) {i i' : Fin m} {j : Fin w} (hR : a i' j = some .R)
    (hi : i ≠ i') : a i j = none := by
  rcases hq : a i j with _ | q
  · rfl
  · exact absurd (Or.inr rfl) (h i' i j j .R q hR hq (by simp [Ne.symm hi]))

/-- Lemma 3 (rook relaxation): every row of a legal board is a valid model row for its rook columns. -/
theorem valid_absRow {a : Board m w} (h : Legal a) (i : Fin m) : validRow w (Dof a) (absRow a i) = true := by
  simp only [validRow, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true]
  refine ⟨by simp [absRow], ?_⟩
  by_cases hr : ∃ j0, a i j0 = some .R
  · obtain ⟨j0, hj0⟩ := hr
    right
    simp only [isRookRow, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
    refine ⟨j0, j0.2, ?_, ?_⟩
    · rw [getD_Dof a j0.2]; simpa using ⟨i, hj0⟩
    · intro x hx
      rw [getD_absRow a i hx]
      by_cases hxj : x = j0
      · subst hxj; simp [hj0, absCell]
      · have : a i ⟨x, hx⟩ = none := rook_row h hj0 (fun e => hxj (by simp [← e]))
        simp [this, absCell, hxj]
  · left
    simp only [isOrdinary, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    intro x hx
    rw [getD_absRow a i hx, getD_Dof a hx]
    simp only [not_exists] at hr
    constructor
    · have h4 := absCell_le (a i ⟨x, hx⟩)
      rcases hc : a i ⟨x, hx⟩ with _ | p
      · simp [absCell]
      · cases p <;> simp [absCell]
        exact hr _ hc
    · by_cases hD : ∃ i', a i' ⟨x, hx⟩ = some .R
      · right
        obtain ⟨i', hi'⟩ := hD
        have hne : i ≠ i' := fun e => hr ⟨x, hx⟩ (e ▸ hi')
        simp [rook_col h hi' hne, absCell]
      · left; simpa using hD

/-- Model attacks between different rows of a legal board do not occur. -/
theorem compat_absRow {a : Board m w} (h : Legal a) (i u : Fin m) (d : ℕ) (hd : 1 ≤ d)
    (hu : (u : ℕ) = i + d) : compat w (absRow a i) (absRow a u) d = true := by
  simp only [compat, List.all_eq_true, List.mem_range]
  intro x hx y hy
  rw [getD_absRow a i hx, getD_absRow a u hy]
  rcases hp : a i ⟨x, hx⟩ with _ | p
  · simp [absCell]
  rcases hq : a u ⟨y, hy⟩ with _ | q
  · simp [absCell]
  have hne1 : (i, (⟨x, hx⟩ : Fin w)) ≠ (u, ⟨y, hy⟩) := by
    intro e; have := congrArg (fun z => (z.1 : ℕ)) e; simp at this; omega
  have hne2 : (u, (⟨y, hy⟩ : Fin w)) ≠ (i, ⟨x, hx⟩) := fun e => hne1 e.symm
  have m1 : matt (absCell (some p)) (d : ℤ) ((y : ℤ) - x) = false := by
    by_contra hc
    have := matt_sound p (i : ℕ) x (u : ℕ) y (by
      have e : ((u : ℕ) : ℤ) - ((i : ℕ) : ℤ) = d := by rw [hu]; push_cast; ring
      rw [e]; simpa using hc)
    exact h i u ⟨x, hx⟩ ⟨y, hy⟩ p q hp hq hne1 this
  have m2 : matt (absCell (some q)) (-(d : ℤ)) ((x : ℤ) - y) = false := by
    by_contra hc
    have := matt_sound q (u : ℕ) y (i : ℕ) x (by
      have e : ((i : ℕ) : ℤ) - ((u : ℕ) : ℤ) = -d := by rw [hu]; push_cast; ring
      rw [e]; simpa using hc)
    exact h u i ⟨y, hy⟩ ⟨x, hx⟩ q p hq hp hne2 this
  simp [m1, m2]

/-- The model rows of the board, preceded by two empty rows and followed by empty rows. -/
def seq (a : Board m w) (k : ℕ) : List ℕ :=
  if hk : 2 ≤ k ∧ k - 2 < m then absRow a ⟨k - 2, hk.2⟩ else List.replicate w 0

theorem compat_empty_left (w : ℕ) (y : List ℕ) (d : ℕ) : compat w (List.replicate w 0) y d = true := by
  simp only [compat, List.all_eq_true, List.mem_range]
  intro x hx _ _
  simp [List.getD_eq_getElem?_getD, hx]

theorem compat_empty_right (w : ℕ) (x : List ℕ) (d : ℕ) : compat w x (List.replicate w 0) d = true := by
  simp only [compat, List.all_eq_true, List.mem_range]
  intro _ _ y hy
  simp [List.getD_eq_getElem?_getD, hy]

theorem seq_mem {a : Board m w} (h : Legal a) (k : ℕ) : seq a k ∈ rowsOf w (Dof a) := by
  unfold seq rowsOf
  rw [List.mem_filter]
  split
  · refine ⟨mem_allLists w _ (by simp [absRow]) ?_, valid_absRow h _⟩
    intro c hc
    simp only [absRow, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    exact Nat.lt_succ_of_le (absCell_le _)
  · refine ⟨mem_allLists w _ (by simp) (by simp), ?_⟩
    simp only [validRow, isOrdinary, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true,
      List.mem_range]
    refine ⟨by simp, Or.inl fun x hx => ?_⟩
    simp [List.getD_eq_getElem?_getD, hx]

theorem seq_compat {a : Board m w} (h : Legal a) (k d : ℕ) (hd : 1 ≤ d) :
    compat w (seq a k) (seq a (k + d)) d = true := by
  unfold seq
  split
  · split
    · rename_i h1 h2
      exact compat_absRow h _ _ d hd (by simp; omega)
    · exact compat_empty_right _ _ _
  · exact compat_empty_left _ _ _

theorem cnt_absRow (a : Board m w) (i : Fin m) :
    cnt (absRow a i) = ∑ j : Fin w, if (a i j).isSome then 1 else 0 := by
  simp only [cnt, absRow, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases a i j with _ | p
  · simp [absCell]
  · cases p <;> simp [absCell]

theorem count_eq_sum (a : Board m w) : count a = ∑ i ∈ range m, cnt (seq a (i + 2)) := by
  have h1 : count a = ∑ i : Fin m, ∑ j : Fin w, if (a i j).isSome then 1 else 0 := by
    rw [count, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have h2 : ∀ i : Fin m, cnt (seq a ((i : ℕ) + 2)) = ∑ j : Fin w, if (a i j).isSome then 1 else 0 := by
    intro i
    have : seq a ((i : ℕ) + 2) = absRow a i := by
      unfold seq; rw [dif_pos (by omega)]; rfl
    rw [this, cnt_absRow]
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => cnt (seq a (i + 2)))]
  exact Finset.sum_congr rfl fun i _ => (h2 i).symm

theorem count_le (a : Board m w) : count a ≤ m * w := by
  unfold count
  calc _ ≤ (univ : Finset (Fin m × Fin w)).card := Finset.card_filter_le _ _
    _ = m * w := by simp

theorem seq_zero (a : Board m w) : seq a 0 = List.replicate w 0 := by simp [seq]
theorem seq_one (a : Board m w) : seq a 1 = List.replicate w 0 := by simp [seq]

/-! ## 4. Width 3 -/

theorem f_three (m : ℕ) : f m 3 = if m ≤ 2 then 3 * m else 2 * m + 2 := by
  rcases Nat.lt_or_ge m 3 with h | h
  · simp [f, show m ≤ 2 by omega, mul_comm]
  · rcases Nat.eq_or_lt_of_le h with h | h
    · subst h; decide
    · have h1 : ¬ m ≤ 2 := by omega
      have h2 : m ≠ 3 := by omega
      simp [f, h1, h2]
      omega

theorem upper_bound_width3 {m : ℕ} (a : Board m 3) (h : Legal a) : count a ≤ f m 3 := by
  set D := Dof a
  have hD : D ∈ allD 3 := mem_allD 3 D (by simp [D, Dof])
  have step : ∀ k, t3 D (seq a k) (seq a (k + 1)) + cnt (seq a (k + 2)) ≤ t3 D (seq a (k + 1)) (seq a (k + 2)) + 2
      ∧ t3 D (seq a k) (seq a (k + 1)) ≤ 5 := by
    intro k
    have := tripleOK_spec check3 hD (seq_mem h k) (seq_mem h (k + 1)) (seq_mem h (k + 2))
      (seq_compat h k 1 le_rfl) (seq_compat h (k + 1) 1 le_rfl) (seq_compat h k 2 (by norm_num))
    simpa [P3] using this
  have base : t3 D (seq a 0) (seq a 1) = 3 := by
    have := check3_empty
    rw [List.all_eq_true] at this
    simpa [seq_zero, seq_one] using this D hD
  have chain : ∀ k, (∑ i ∈ range k, cnt (seq a (i + 2))) + 3 ≤ t3 D (seq a k) (seq a (k + 1)) + 2 * k := by
    intro k
    induction k with
    | zero => simp [base]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := (step k).1
      have e : k + 1 + 1 = k + 2 := rfl
      rw [e]
      omega
  have h1 := chain m
  have h2 := (step m).2
  have h3 := count_le a
  rw [count_eq_sum, f_three]
  rw [count_eq_sum] at h3
  split_ifs <;> omega

/-! ## 5. Width 4 -/

theorem f_four (m : ℕ) : f m 4 = 8 * (m / 3) + 4 * (m % 3) := by
  rcases Nat.lt_or_ge m 3 with h | h
  · simp [f, show m ≤ 2 by omega]; omega
  · have h1 : ¬ m ≤ 2 := by omega
    simp [f, h1]
    omega

theorem upper_bound_width4 {m : ℕ} (a : Board m 4) (h : Legal a) : count a ≤ f m 4 := by
  set D := Dof a
  have hD : D ∈ allD 4 := mem_allD 4 D (by simp [D, Dof])
  have block : ∀ k, cnt (seq a k) + cnt (seq a (k + 1)) + cnt (seq a (k + 2)) ≤ 8 := by
    intro k
    have := tripleOK_spec check4 hD (seq_mem h k) (seq_mem h (k + 1)) (seq_mem h (k + 2))
      (seq_compat h k 1 le_rfl) (seq_compat h (k + 1) 1 le_rfl) (seq_compat h k 2 (by norm_num))
    simpa [P4] using this
  have row : ∀ k, cnt (seq a k) ≤ 4 := by
    intro k
    have hm := seq_mem h k
    simp only [rowsOf, List.mem_filter, validRow, Bool.and_eq_true, beq_iff_eq] at hm
    have := cnt_le_length (seq a k)
    omega
  have blocks : ∀ q, ∑ i ∈ range (3 * q), cnt (seq a (i + 2)) ≤ 8 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 3 * (q + 1) = 3 * q + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have := block (3 * q + 2)
      have h1 : seq a (3 * q + 1 + 2) = seq a (3 * q + 2 + 1) := congrArg _ (by omega)
      have h2 : seq a (3 * q + 1 + 1 + 2) = seq a (3 * q + 2 + 2) := congrArg _ (by omega)
      rw [h1, h2]
      omega
  rw [count_eq_sum, f_four]
  have key : ∀ n, n ≤ 2 → ∑ i ∈ range (3 * (m / 3) + n), cnt (seq a (i + 2)) ≤ 8 * (m / 3) + 4 * n := by
    intro n hn
    have hb := blocks (m / 3)
    interval_cases n
    · simpa using hb
    · rw [Finset.sum_range_succ]; have := row (3 * (m / 3) + 2); omega
    · rw [show 3 * (m / 3) + 2 = 3 * (m / 3) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      have := row (3 * (m / 3) + 2); have := row (3 * (m / 3) + 1 + 2); omega
  have := key (m % 3) (by omega)
  rwa [Nat.div_add_mod] at this

end ChathamCert
