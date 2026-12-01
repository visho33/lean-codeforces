import Mathlib.Data.List.Chain
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Basic

/-
https://codeforces.com/problemset/problem/1399/A
Goal: Reduction to one element is possible iff the input is nonempty and has no gaps.
-/

-- Select any two occurrences and remove the smaller one.
inductive Removal : Multiset ℕ → Multiset ℕ → Prop
    | remove {a b : ℕ} {rest : Multiset ℕ} (hab : a ≤ b) (hba : b ≤ a + 1) : Removal (a ::ₘ b ::ₘ rest) (b ::ₘ rest)

-- A finite sequence of legal removals.
inductive Reduces : Multiset ℕ → Multiset ℕ → Prop
    | refl (s) : Reduces s s
    | step {s t u} : Removal s t → Reduces t u → Reduces s u

def reachable (input : Multiset ℕ) : Prop := ∃ survivor, Reduces input {survivor}

def Gapless (s : Multiset ℕ) : Prop := ∀ a ∈ s, ∀ b ∈ s, ∀ k : ℕ, a ≤ k → k ≤ b → k ∈ s

private theorem gapless_singleton (v : ℕ) : Gapless {v} := by
    intro a ha b hb k hak hkb
    simp only [Multiset.mem_singleton] at ha hb ⊢
    rw [ha] at hak
    rw [hb] at hkb
    exact le_antisymm hkb hak

-- Reversing one removal cannot create a gap.
private theorem gapless_cons {s : Multiset ℕ} {a b : ℕ} (h : Gapless s) (hb : b ∈ s) (hab : a ≤ b) (hba : b ≤ a + 1) : Gapless (a ::ₘ s) := by
    intro x hx y hy k hxk hky
    rcases Multiset.mem_cons.mp hx with hxa | hx
    ·
        rw [hxa] at hxk
        rcases Multiset.mem_cons.mp hy with hya | hy
        ·
            rw [hya] at hky
            have hka : k = a := le_antisymm hky hxk
            exact Multiset.mem_cons.mpr (.inl hka)
        ·
            by_cases hka : k = a
            · exact Multiset.mem_cons.mpr (.inl hka)
            ·
                have hak : a < k := lt_of_le_of_ne hxk (Ne.symm hka)
                have hbk : b ≤ k := le_trans hba (Nat.succ_le_of_lt hak)
                exact Multiset.mem_cons.mpr (.inr (h b hb y hy k hbk hky))
    ·
        rcases Multiset.mem_cons.mp hy with hya | hy
        ·
            rw [hya] at hky
            have hkb : k ≤ b := le_trans hky hab
            exact Multiset.mem_cons.mpr (.inr (h x hx b hb k hxk hkb))
        · exact Multiset.mem_cons.mpr (.inr (h x hx y hy k hxk hky))

private theorem reduces_gapless {s t : Multiset ℕ} (hr : Reduces s t) (ht : Gapless t) : Gapless s := by
    induction hr with
    | refl => exact ht
    | step hm _ ih =>
        cases hm with
        | remove hab hba => exact gapless_cons (ih ht) (by simp) hab hba

private theorem reduces_nonempty {s t : Multiset ℕ} (hr : Reduces s t) (ht : t ≠ 0) : s ≠ 0 := by
    cases hr with
    | refl => exact ht
    | step hm _ =>
        cases hm
        simp

private theorem head_le {a : ℕ} {xs : List ℕ} (hs : (a :: xs).Pairwise (· ≤ ·)) {x : ℕ} (hx : x ∈ a :: xs) : a ≤ x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hs).1 x hx

-- Removing a minimum occurrence preserves the remaining interval.
private theorem gapless_tail {a : ℕ} {s : Multiset ℕ} (h : Gapless (a ::ₘ s)) (hmin : ∀ x ∈ s, a ≤ x) : Gapless s := by
    intro x hx y hy k hxk hky
    have hk := h x (by simp [hx]) y (by simp [hy]) k hxk hky
    rcases Multiset.mem_cons.mp hk with hka | hk
    ·
        have hkx : k ≤ x := by
            calc
                k = a := hka
                _ ≤ x := hmin x hx
        have heq : k = x := le_antisymm hkx hxk
        simpa only [heq] using hx
    · exact hk

-- In sorted order, adjacent values differ by at most one.
private theorem gapless_chain (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) (h : Gapless (xs : Multiset ℕ)) : xs.IsChain (fun a b => b ≤ a + 1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
        have ht : Gapless (xs : Multiset ℕ) := gapless_tail h (fun x hx => (List.pairwise_cons.mp hs).1 x hx)
        have hst := (List.pairwise_cons.mp hs).2
        have hc := ih hst ht
        cases xs with
        | nil => simp
        | cons b bs =>
            have hba : b ≤ a + 1 := by
                by_contra hn
                have hlt : a + 1 < b := lt_of_not_ge hn
                have hk := h a (by simp) b (by simp) (a + 1) (Nat.le_succ a) (le_of_lt hlt)
                have hm : a + 1 ∈ b :: bs := by
                    simp only [Multiset.mem_coe] at hk
                    rcases List.mem_cons.mp hk with he | hm
                    · exact False.elim ((ne_of_gt (Nat.lt_succ_self a)) he)
                    · exact hm
                have hmin := head_le hst hm
                exact (not_lt_of_ge hmin) hlt
            exact List.isChain_cons_cons.mpr ⟨hba, hc⟩

-- Build a legal reduction along the sorted list.
private theorem sorted_reachable (xs : List ℕ) : xs ≠ [] → xs.Pairwise (· ≤ ·) → xs.IsChain (fun a b => b ≤ a + 1) → ∃ v, Reduces (xs : Multiset ℕ) {v} := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
        intro _ hs hc
        cases xs with
        | nil => exact ⟨a, .refl _⟩
        | cons b bs =>
            obtain ⟨v, hv⟩ := ih (by simp) (List.pairwise_cons.mp hs).2 (List.isChain_cons_cons.mp hc).2
            simp only [← Multiset.cons_coe] at hv ⊢
            exact ⟨v, .step (.remove (head_le hs (by simp)) (List.isChain_cons_cons.mp hc).1) hv⟩

theorem reachable_iff (input : Multiset ℕ) : reachable input ↔ input ≠ 0 ∧ Gapless input := by
    constructor
    · -- Recover the invariant from the final singleton.
        rintro ⟨v, hv⟩
        exact ⟨reduces_nonempty hv (by simp), reduces_gapless hv (gapless_singleton v)⟩
    · -- Sort the input and construct a reduction.
        rintro ⟨hne, hg⟩
        have hs := Multiset.pairwise_sort input (· ≤ ·)
        have he := Multiset.sort_eq input (· ≤ ·)
        have hsorted_ne : input.sort (· ≤ ·) ≠ [] := by
            intro hz
            apply hne
            simpa [hz] using he.symm
        have hgap : Gapless (input.sort (· ≤ ·) : Multiset ℕ) := by rwa [he]
        obtain ⟨v, hv⟩ := sorted_reachable _ hsorted_ne hs (gapless_chain _ hs hgap)
        exact ⟨v, by rwa [he] at hv⟩
