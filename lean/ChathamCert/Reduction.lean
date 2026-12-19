/-
  ChathamCert/Reduction.lean -- Lemma 1 (column blocks) and the reduction of all widths n ≥ 3 to widths 3..7.

  `ChathamCert.upper_bound_of_widths567`: if the upper bound `count a ≤ f m w` holds for every legal board of width
  5, 6 and 7 (all m), then it holds for every legal board of every width n ≥ 3 (all m).  Widths 3 and 4 are
  supplied by `upper_bound_width3` / `upper_bound_width4` (Main.lean); widths 5, 6, 7 are the hypotheses, which the
  note discharges by the certificate computation (checked outside Lean by `check_cert.c`).
-/
import ChathamCert.Main

namespace ChathamCert

open Finset

variable {m n : ℕ}

/-- attacks depend only on coordinate differences (here: a shift of the columns) -/
theorem attacks_shift (p : Piece) (i j u v c : ℤ) : attacks p i j u v ↔ attacks p i (j + c) u (v + c) := by
  have e : v + c - (j + c) = v - j := by ring
  cases p <;> simp only [attacks, e] <;> constructor <;> intro h <;> omega

/-- the sub-board of the columns `c, c+1, …, c+w-1` -/
def sub (a : Board m n) (c w : ℕ) (h : c + w ≤ n) : Board m w := fun i j => a i ⟨c + j, by omega⟩

/-- Lemma 1: a sub-board of a legal board is legal -/
theorem legal_sub {a : Board m n} (ha : Legal a) (c w : ℕ) (h : c + w ≤ n) : Legal (sub a c w h) := by
  intro i u j v p q hp hq hne hatt
  refine ha i u ⟨c + j, by omega⟩ ⟨c + v, by omega⟩ p q hp hq ?_ ?_
  · intro e
    apply hne
    simp only [Prod.mk.injEq, Fin.ext_iff] at e ⊢
    omega
  · have := (attacks_shift p (i : ℕ) (j : ℕ) (u : ℕ) (v : ℕ) c).1 hatt
    simpa [add_comm] using this

/-- the number of pieces in row `i`, as a sum over `range n` -/
theorem rowsum (a : Board m n) (i : Fin m) :
    (∑ j : Fin n, if (a i j).isSome then 1 else 0) =
      ∑ j ∈ range n, (if h : j < n then (if (a i ⟨j, h⟩).isSome then 1 else 0) else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then (if (a i ⟨j, h⟩).isSome then 1 else 0) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [j.2]

theorem count_eq_rows (a : Board m n) : count a = ∑ i : Fin m, ∑ j : Fin n, if (a i j).isSome then 1 else 0 := by
  rw [count, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- Lemma 1: the pieces of a board are those of its first `c` columns plus those of the remaining columns -/
theorem count_split (a : Board m n) (c : ℕ) (hc : c ≤ n) :
    count a = count (sub a 0 c (by omega)) + count (sub a c (n - c) (by omega)) := by
  rw [count_eq_rows, count_eq_rows, count_eq_rows, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowsum, rowsum, rowsum]
  have hs := Finset.sum_range_add
    (fun j => if h : j < n then (if (a i ⟨j, h⟩).isSome then 1 else 0) else 0) c (n - c)
  rw [show c + (n - c) = n by omega] at hs
  rw [hs]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < c := Finset.mem_range.1 hj
    simp [hj', show j < n by omega, sub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n - c := Finset.mem_range.1 hj
    rw [dif_pos (by omega), dif_pos hj']
    rfl

/-- the block identity: `f m n = f m 4 + f m (n - 4)` for `n ≥ 8` -/
theorem f_split (m n : ℕ) (hn : 8 ≤ n) : f m n = f m 4 + f m (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 : (k + 4) % 2 = k % 2 := by omega
  have h4 : (k + 4) % 4 = k % 4 := by omega
  unfold f
  rw [h2, h4]
  by_cases hm : m ≤ 2
  · simp only [hm, if_true]; ring
  · simp only [hm, if_false]
    rw [Nat.mul_add]
    generalize (2 * m + 2) / 3 * k = X
    generalize (2 * m + 2) / 3 = T
    split_ifs <;> (try simp_all) <;> omega

/-- Reduction: the bound for widths 5, 6, 7 implies the bound for every width `n ≥ 3`. -/
theorem upper_bound_of_widths567
    (H5 : ∀ (m : ℕ) (a : Board m 5), Legal a → count a ≤ f m 5)
    (H6 : ∀ (m : ℕ) (a : Board m 6), Legal a → count a ≤ f m 6)
    (H7 : ∀ (m : ℕ) (a : Board m 7), Legal a → count a ≤ f m 7) :
    ∀ (m n : ℕ) (a : Board m n), 3 ≤ n → Legal a → count a ≤ f m n := by
  intro m n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hn ha
    rcases (show n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with h | h | h | h | h | h
    · subst h; exact upper_bound_width3 a ha
    · subst h; exact upper_bound_width4 a ha
    · subst h; exact H5 m a ha
    · subst h; exact H6 m a ha
    · subst h; exact H7 m a ha
    · rw [count_split a 4 (by omega), f_split m n h]
      have h1 := upper_bound_width4 _ (legal_sub ha 0 4 (by omega))
      have h2 := ih (n - 4) (by omega) (sub a 4 (n - 4) (by omega)) (by omega) (legal_sub ha 4 (n - 4) (by omega))
      omega

end ChathamCert
