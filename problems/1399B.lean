import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Basic

/-
https://codeforces.com/problemset/problem/1399/B
Goal: Equalizing all gifts takes the sum of their maximum deficits from the coordinate minima.
-/

-- Count moves removing candies, oranges, or both.
def moves (a b n : ℕ) : Prop := ∃ onlyA onlyB both : ℕ, onlyA + both = a ∧ onlyB + both = b ∧ onlyA + onlyB + both = n

theorem minimum_moves (a b : ℕ) : moves a b (max a b) ∧ ∀ n : ℕ, moves a b n → max a b ≤ n := by
    -- Construct a plan, then prove minimality.
    constructor
    · -- Choose the joint moves by comparing a and b.
        rcases le_total a b with hab | hba
        · -- a ≤ b: remove both a times.
            refine ⟨0, b - a, a, ?_, ?_, ?_⟩
            · exact Nat.zero_add a
            · exact Nat.sub_add_cancel hab
            · rw [Nat.zero_add, Nat.sub_add_cancel hab, max_eq_right hab]

        · -- b ≤ a: remove both b times.
            refine ⟨a - b, 0, b, ?_, ?_, ?_⟩
            · exact Nat.sub_add_cancel hba
            · exact Nat.zero_add b
            · rw [Nat.add_zero, Nat.sub_add_cancel hba, max_eq_left hba]

    · -- Bound any valid plan.
        intro n h
        rcases h with ⟨onlyA, onlyB, both, ha, hb, hn⟩

        -- Bound each amount.
        have ha_le : a ≤ n := by
            calc
                a = onlyA + both := ha.symm
                _ ≤ onlyA + onlyB + both := Nat.add_le_add_right (Nat.le_add_right onlyA onlyB) both
                _ = n := hn

        have hb_le : b ≤ n := by
            calc
                b = onlyB + both := hb.symm
                _ ≤ onlyA + onlyB + both := Nat.add_le_add_right (Nat.le_add_left onlyB onlyA) both
                _ = n := hn

        -- Combine the bounds.
        exact max_le ha_le hb_le

-- Each gift records candies and oranges.
abbrev Gift := ℕ × ℕ

-- Every gift reaches the same target with its own move count.
def solution (gifts : List Gift) (target : Gift) (costs : List ℕ) : Prop := List.Forall₂ (fun g n => target.1 ≤ g.1 ∧ target.2 ≤ g.2 ∧ moves (g.1 - target.1) (g.2 - target.2) n) gifts costs

private theorem solution_bounds {gs : List Gift} {t : Gift} {cs : List ℕ} (h : solution gs t cs) : ∀ g ∈ gs, t.1 ≤ g.1 ∧ t.2 ≤ g.2 := by
    induction h with
    | nil => simp
    | @cons g c gs cs hg _ ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hg.1, hg.2.1⟩
        · exact ih x hx

-- A lower common target cannot reduce the cost.
private theorem solution_lower_bound {gs : List Gift} {t : Gift} {cs : List ℕ} (ma mb : ℕ) (ha : t.1 ≤ ma) (hb : t.2 ≤ mb) (h : solution gs t cs) : (gs.map fun g => max (g.1 - ma) (g.2 - mb)).sum ≤ cs.sum := by
    induction h with
    | nil => simp
    | @cons g c gs cs hg _ ih =>
        have hc : max (g.1 - t.1) (g.2 - t.2) ≤ c := (minimum_moves _ _).2 c hg.2.2
        have hma : g.1 - ma ≤ max (g.1 - t.1) (g.2 - t.2) := le_trans (Nat.sub_le_sub_left ha g.1) (le_max_left _ _)
        have hmb : g.2 - mb ≤ max (g.1 - t.1) (g.2 - t.2) := le_trans (Nat.sub_le_sub_left hb g.2) (le_max_right _ _)
        have hm : max (g.1 - ma) (g.2 - mb) ≤ c := by
            calc
                max (g.1 - ma) (g.2 - mb) ≤ max (g.1 - t.1) (g.2 - t.2) := max_le hma hmb
                _ ≤ c := hc
        exact Nat.add_le_add hm ih

-- Combine the individual plans at the minima.
private theorem solution_at_minima (gs : List Gift) (ma mb : ℕ) (hmin : ∀ g ∈ gs, ma ≤ g.1 ∧ mb ≤ g.2) : solution gs (ma, mb) (gs.map fun g => max (g.1 - ma) (g.2 - mb)) := by
    induction gs with
    | nil => exact .nil
    | cons g gs ih =>
        have hg := hmin g (by simp)
        exact .cons ⟨hg.1, hg.2, (minimum_moves _ _).1⟩ (ih (fun x hx => hmin x (by simp [hx])))

-- The minima attain the bound; every common target costs at least as much.
theorem minimum_total_moves {gifts : List Gift} {ma mb : ℕ} (hmin : ∀ g ∈ gifts, ma ≤ g.1 ∧ mb ≤ g.2) (ha : ∃ g ∈ gifts, g.1 = ma) (hb : ∃ g ∈ gifts, g.2 = mb) : let minimum := (gifts.map fun g => max (g.1 - ma) (g.2 - mb)).sum; (∃ costs, solution gifts (ma, mb) costs ∧ costs.sum = minimum) ∧ ∀ target costs, solution gifts target costs → minimum ≤ costs.sum := by
    constructor
    · exact ⟨gifts.map _, solution_at_minima gifts ma mb hmin, rfl⟩
    ·
        intro target costs h
        have bounds := solution_bounds h
        obtain ⟨ga, hga, hea⟩ := ha
        obtain ⟨gb, hgb, heb⟩ := hb
        have hta : target.1 ≤ ma := by simpa [hea] using (bounds ga hga).1
        have htb : target.2 ≤ mb := by simpa [heb] using (bounds gb hgb).2
        exact solution_lower_bound ma mb hta htb h
