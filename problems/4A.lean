import Mathlib.Data.Nat.Basic

/-
https://codeforces.com/problemset/problem/4/A
Goal: A positive even split exists iff w is even and at least 4.
-/

def feasible (w : ℕ) : Prop := ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a % 2 = 0 ∧ b % 2 = 0 ∧ a + b = w

theorem characterization (w : ℕ) : feasible w ↔ (4 ≤ w ∧ w % 2 = 0) := by
    -- Prove both directions.
    constructor
    · -- Forward direction.
        intro h
        rcases h with ⟨a, b, ha, hb, haEven, hbEven, hsum⟩

        -- Lower bound and parity.
        constructor
        · -- Positive multiples of 2 are at least 2.
            have haDiv : 2 ∣ a := Nat.dvd_of_mod_eq_zero haEven
            have hbDiv : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbEven
            have haMin : 2 ≤ a := Nat.le_of_dvd ha haDiv
            have hbMin : 2 ≤ b := Nat.le_of_dvd hb hbDiv

            calc
                4 = 2 + 2 := rfl
                _ ≤ a + b := Nat.add_le_add haMin hbMin
                _ = w := hsum

        · -- Rewrite the sum modulo 2.
            rw [← hsum]
            rw [Nat.add_mod]
            rw [haEven, hbEven]

    · -- Reverse direction.
        intro h
        rcases h with ⟨hw, heven⟩

        -- Bound w and the remaining part.
        have htwo : 2 ≤ w := le_trans (Nat.le_add_right 2 2) hw
        have hrest : 2 ≤ w - 2 := Nat.le_sub_of_add_le hw

        -- Choose 2 and w - 2.
        refine ⟨2, w - 2, ?_, ?_, ?_, ?_, ?_⟩
        · exact Nat.succ_pos 1
        · exact lt_of_lt_of_le (Nat.succ_pos 1) hrest
        · rfl
        · -- Subtracting 2 preserves the remainder.
            rw [← Nat.mod_eq_sub_mod htwo]
            exact heven
        · exact Nat.add_sub_of_le htwo
