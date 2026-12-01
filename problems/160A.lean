import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Basic

/-
https://codeforces.com/problemset/problem/160/A
Goal: The minimum winning size is the first winning prefix of the coins in descending order.
-/

-- Preserve coin occurrences while allowing reordering.
def winningSelection (coins selected : List ℕ) : Prop := selected.Subperm coins ∧ coins.sum - selected.sum < selected.sum

def optimalCount (coins : List ℕ) (k : ℕ) : Prop := (∃ selected, winningSelection coins selected ∧ selected.length = k) ∧ ∀ selected, winningSelection coins selected → k ≤ selected.length

private theorem selected_sum_le {coins selected : List ℕ} (h : selected.Subperm coins) : selected.sum ≤ coins.sum := by
    obtain ⟨ordered, hp, hsub⟩ := h
    have hsum : ordered.sum ≤ coins.sum := hsub.sum_le_sum (fun _ _ => Nat.zero_le _)
    simpa only [hp.sum_eq] using hsum

-- Rewrite the comparison with the remaining sum.
private theorem winning_iff_double {coins selected : List ℕ} (h : selected.Subperm coins) : winningSelection coins selected ↔ coins.sum < 2 * selected.sum := by
    have hsum := selected_sum_le h
    constructor
    ·
        intro hw
        have hdouble : coins.sum < selected.sum + selected.sum := (Nat.sub_lt_iff_lt_add hsum).mp hw.2
        simpa only [Nat.two_mul] using hdouble
    ·
        intro hw
        refine ⟨h, ?_⟩
        apply (Nat.sub_lt_iff_lt_add hsum).mpr
        simpa only [Nat.two_mul] using hw

-- Compare each selected coin with its position in the largest prefix.
private theorem sublist_sum_le_take {xs selected : List ℕ} (hs : xs.Pairwise (· ≥ ·)) (h : selected.Sublist xs) : selected.sum ≤ (xs.take selected.length).sum := by
    induction xs generalizing selected with
    | nil =>
        have hnil : selected = [] := List.sublist_nil.mp h
        simp [hnil]
    | cons x xs ih =>
        cases selected with
        | nil => simp
        | cons a rest =>
            have ha : a ≤ x := by
                have hm := h.subset (by simp : a ∈ a :: rest)
                rcases List.mem_cons.mp hm with rfl | hm
                · exact Nat.le_refl _
                · exact (List.pairwise_cons.mp hs).1 a hm
            have ht : rest.Sublist xs := h.tail
            simpa only [List.length_cons, List.take_succ_cons, List.sum_cons] using Nat.add_le_add ha (ih (List.pairwise_cons.mp hs).2 ht)

theorem largest_prefix_dominates {coins selected : List ℕ} (hs : coins.Pairwise (· ≥ ·)) (h : selected.Subperm coins) : selected.sum ≤ (coins.take selected.length).sum := by
    obtain ⟨ordered, hp, hsub⟩ := h
    simpa only [hp.sum_eq, hp.length_eq] using sublist_sum_le_take hs hsub

theorem optimalCount_iff {coins : List ℕ} (hs : coins.Pairwise (· ≥ ·)) {k : ℕ} (hk : k ≤ coins.length) : optimalCount coins k ↔ coins.sum < 2 * (coins.take k).sum ∧ ∀ n < k, 2 * (coins.take n).sum ≤ coins.sum := by
    constructor
    ·
        rintro ⟨⟨selected, hsel, hlen⟩, hmin⟩
        constructor
        · -- The largest k coins also win.
            have hd := largest_prefix_dominates hs hsel.1
            rw [hlen] at hd
            have hw := (winning_iff_double hsel.1).mp hsel
            exact lt_of_lt_of_le hw (Nat.mul_le_mul_left 2 hd)
        · -- A shorter winning prefix would contradict minimality.
            intro n hn
            by_contra h
            have hdouble : coins.sum < 2 * (coins.take n).sum := lt_of_not_ge h
            have hsub : (coins.take n).Subperm coins := (List.take_sublist _ _).subperm
            have hw : winningSelection coins (coins.take n) := (winning_iff_double hsub).mpr hdouble
            have hm := hmin _ hw
            have hnlen : n ≤ coins.length := le_trans (Nat.le_of_lt hn) hk
            have hlength : (coins.take n).length = n := by rw [List.length_take, Nat.min_eq_left hnlen]
            rw [hlength] at hm
            exact (not_lt_of_ge hm) hn
    ·
        rintro ⟨hw, hshort⟩
        have hsub : (coins.take k).Subperm coins := (List.take_sublist _ _).subperm
        have hwin : winningSelection coins (coins.take k) := (winning_iff_double hsub).mpr hw
        have hlen : (coins.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
        refine ⟨⟨coins.take k, hwin, hlen⟩, ?_⟩
        -- Every shorter selection is bounded by a losing prefix.
        intro selected hsel
        by_contra h
        have hsmall : selected.length < k := lt_of_not_ge h
        have hp := hshort selected.length hsmall
        have hd := largest_prefix_dominates hs hsel.1
        have hwin' := (winning_iff_double hsel.1).mp hsel
        have hbound : 2 * selected.sum ≤ coins.sum := le_trans (Nat.mul_le_mul_left 2 hd) hp
        exact (not_lt_of_ge hbound) hwin'
