import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Find

/-
https://codeforces.com/problemset/problem/489/B
Goal: Compatible minima can belong to a maximum matching; incompatible minima can be discarded.
-/

def compatible (boy girl : ℕ) : Prop := boy ≤ girl + 1 ∧ girl ≤ boy + 1

-- Track participant occurrences, including repeated skills.
structure Pairing (boys girls : List ℕ) (pairs : List (ℕ × ℕ)) : Prop where
    boys : (pairs.map Prod.fst).Subperm boys
    girls : (pairs.map Prod.snd).Subperm girls
    edge_ok : ∀ p ∈ pairs, compatible p.1 p.2

private theorem Pairing.reorder {bs gs : List ℕ} {ps qs : List (ℕ × ℕ)} (h : Pairing bs gs ps) (hp : ps.Perm qs) : Pairing bs gs qs where
    boys := (hp.map Prod.fst).symm.subperm.trans h.boys
    girls := (hp.map Prod.snd).symm.subperm.trans h.girls
    edge_ok p hm := h.edge_ok p (hp.mem_iff.mpr hm)

private theorem Pairing.tail {bs gs : List ℕ} {p : (ℕ × ℕ)} {ps : List (ℕ × ℕ)} (h : Pairing bs gs (p :: ps)) : Pairing bs gs ps where
    boys := (List.subperm_cons_self : (ps.map Prod.fst).Subperm
        (p.1 :: ps.map Prod.fst)).trans h.boys
    girls := (List.subperm_cons_self : (ps.map Prod.snd).Subperm
        (p.2 :: ps.map Prod.snd)).trans h.girls
    edge_ok q hq := h.edge_ok q (by simp [hq])

private theorem Pairing.consume {b g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (h : Pairing (b :: bs) (g :: gs) ((b, g) :: ps)) : Pairing bs gs ps where
    boys := (List.subperm_cons b).mp h.boys
    girls := (List.subperm_cons g).mp h.girls
    edge_ok p hp := h.edge_ok p (by simp [hp])

private theorem Pairing.add {b g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (h : Pairing bs gs ps) (hc : compatible b g) : Pairing (b :: bs) (g :: gs) ((b, g) :: ps) where
    boys := (List.subperm_cons b).mpr h.boys
    girls := (List.subperm_cons g).mpr h.girls
    edge_ok p hp := by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hc
        · exact h.edge_ok p hp

-- Remove an unused occurrence.
private theorem subperm_remove_unused {xs : List ℕ} {a : ℕ} {ys : List ℕ} (h : xs.Subperm (a :: ys)) (ha : a ∉ xs) : xs.Subperm ys := by
    simpa [List.erase_of_not_mem ha] using List.Subperm.erase a h

private theorem Pairing.remove_boy {b : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (h : Pairing (b :: bs) gs ps) (hb : b ∉ ps.map Prod.fst) : Pairing bs gs ps where
    boys := subperm_remove_unused h.boys hb
    girls := h.girls
    edge_ok := h.edge_ok

private theorem Pairing.remove_girl {g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (h : Pairing bs (g :: gs) ps) (hg : g ∉ ps.map Prod.snd) : Pairing bs gs ps where
    boys := h.boys
    girls := subperm_remove_unused h.girls hg
    edge_ok := h.edge_ok

private theorem head_le {x : ℕ} {xs : List ℕ} (hs : (x :: xs).Pairwise (fun a b => a ≤ b)) {y : ℕ} (hy : y ∈ x :: xs) : x ≤ y := by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    · exact (List.pairwise_cons.mp hs).1 y hy

-- Remove both minima, losing at most one pair.
private theorem exchange_heads {b g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (hb : (b :: bs).Pairwise (fun a c => a ≤ c)) (hg : (g :: gs).Pairwise (fun a c => a ≤ c)) (hm : Pairing (b :: bs) (g :: gs) ps) : ∃ qs, Pairing bs gs qs ∧ ps.length ≤ qs.length + 1 := by
    by_cases hbm : b ∈ ps.map Prod.fst
    ·
        obtain ⟨⟨u, v⟩, hp, hu⟩ := List.mem_map.mp hbm
        simp only at hu
        subst u
        let rest := ps.erase (b, v)
        have hperm : ps.Perm ((b, v) :: rest) := List.perm_cons_erase hp
        have hn := hm.reorder hperm
        have hlen := hperm.length_eq
        by_cases hvg : v = g
        ·
            subst v
            exact ⟨rest, hn.consume, by simpa using Nat.le_of_eq hlen⟩
        ·
            by_cases hgm : g ∈ rest.map Prod.snd
            ·
                obtain ⟨⟨u, v'⟩, hp', hv'⟩ := List.mem_map.mp hgm
                simp only at hv'
                subst v'
                let tail := rest.erase (u, g)
                have hrperm : rest.Perm ((u, g) :: tail) := List.perm_cons_erase hp'
                have ht := hn.reorder (hrperm.cons (b, v))
                have hbs : (u :: tail.map Prod.fst).Subperm bs :=
                    (List.subperm_cons b).mp ht.boys
                have hgs : (v :: tail.map Prod.snd).Subperm gs := by
                    apply (List.subperm_cons g).mp
                    exact (List.Perm.swap v g (tail.map Prod.snd)).subperm.trans ht.girls
                have hbu : b ≤ u := head_le hb
                    (List.mem_cons.mpr (.inr (hbs.subset (by simp))))
                have hgv : g ≤ v := head_le hg
                    (ht.girls.subset (by simp))
                have hcv := ht.edge_ok (b, v) (by simp)
                have hcu := ht.edge_ok (u, g) (by simp)
                have huv : compatible u v := by
                    constructor
                    · exact le_trans hcu.1 (Nat.add_le_add_right hgv 1)
                    · exact le_trans hcv.2 (Nat.add_le_add_right hbu 1)
                refine ⟨(u, v) :: tail, ⟨hbs, hgs, ?_⟩, ?_⟩
                ·
                    intro p hp
                    rcases List.mem_cons.mp hp with rfl | hp
                    · exact huv
                    · exact ht.edge_ok p (by simp [hp])
                ·
                    have hrlen := hrperm.length_eq
                    simp only [List.length_cons] at hlen hrlen ⊢
                    exact Nat.le_of_eq (hlen.trans (congrArg (fun n => n + 1) hrlen))
            ·
                have hbrest : (rest.map Prod.fst).Subperm bs :=
                    (List.subperm_cons b).mp hn.boys
                have hrest : Pairing bs (g :: gs) rest :=
                    ⟨hbrest, hn.tail.girls, hn.tail.edge_ok⟩
                exact ⟨rest, hrest.remove_girl hgm, by simpa using Nat.le_of_eq hlen⟩
    ·
        have hrest := hm.remove_boy hbm
        by_cases hgm : g ∈ ps.map Prod.snd
        ·
            obtain ⟨⟨u, v⟩, hp, hv⟩ := List.mem_map.mp hgm
            simp only at hv
            subst v
            let rest := ps.erase (u, g)
            have hperm : ps.Perm ((u, g) :: rest) := List.perm_cons_erase hp
            have hn := hrest.reorder hperm
            have hgs : (rest.map Prod.snd).Subperm gs :=
                (List.subperm_cons g).mp hn.girls
            exact ⟨rest, ⟨hn.tail.boys, hgs, hn.tail.edge_ok⟩,
                by simpa using Nat.le_of_eq hperm.length_eq⟩
        · exact ⟨ps, hrest.remove_girl hgm, Nat.le_succ _⟩

-- An incompatible minimum has no partner.
theorem discard_boy {b g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (hg : (g :: gs).Pairwise (fun a c => a ≤ c)) (hsmall : b + 1 < g) (hm : Pairing (b :: bs) (g :: gs) ps) : Pairing bs (g :: gs) ps := by
    apply hm.remove_boy
    intro hmem
    obtain ⟨⟨u, v⟩, hp, hu⟩ := List.mem_map.mp hmem
    simp only at hu
    subst u
    have hgv := head_le hg (hm.girls.subset (List.mem_map.mpr ⟨(b, v), hp, rfl⟩))
    have hcomp := (hm.edge_ok (b, v) hp).2
    dsimp only at hcomp hgv
    exact (not_lt_of_ge (le_trans hgv hcomp)) hsmall

theorem discard_girl {b g : ℕ} {bs gs : List ℕ} {ps : List (ℕ × ℕ)} (hb : (b :: bs).Pairwise (fun a c => a ≤ c)) (hsmall : g + 1 < b) (hm : Pairing (b :: bs) (g :: gs) ps) : Pairing (b :: bs) gs ps := by
    apply hm.remove_girl
    intro hmem
    obtain ⟨⟨u, v⟩, hp, hv⟩ := List.mem_map.mp hmem
    simp only at hv
    subst v
    have hbu := head_le hb (hm.boys.subset (List.mem_map.mpr ⟨(u, g), hp, rfl⟩))
    have hcomp := (hm.edge_ok (u, g) hp).1
    dsimp only at hcomp hbu
    exact (not_lt_of_ge (le_trans hbu hcomp)) hsmall

-- Compare against every valid matching.
def maximumMatching (boys girls : List ℕ) (pairs : List (ℕ × ℕ)) : Prop := Pairing boys girls pairs ∧ ∀ qs, Pairing boys girls qs → qs.length ≤ pairs.length

-- Pair counts are bounded by the number of boys.
private theorem exists_maximum (boys girls : List ℕ) : ∃ pairs, maximumMatching boys girls pairs := by
    classical
    let P (n : ℕ) := ∃ pairs, Pairing boys girls pairs ∧ pairs.length = n
    have hz : P 0 := ⟨[], ⟨List.nil_subperm, List.nil_subperm, by simp⟩, rfl⟩
    obtain ⟨pairs, hp, hlen⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le boys.length) hz
    refine ⟨pairs, hp, ?_⟩
    intro qs hq
    rw [hlen]
    exact Nat.le_findGreatest (by simpa using hq.boys.length_le) ⟨qs, hq, rfl⟩

-- Exchange partners inside a maximum matching.
theorem exists_maximum_with_smallest_pair {b g : ℕ} {bs gs : List ℕ} (hb : (b :: bs).Pairwise (· ≤ ·)) (hg : (g :: gs).Pairwise (· ≤ ·)) (hc : compatible b g) : ∃ qs, maximumMatching (b :: bs) (g :: gs) ((b, g) :: qs) := by
    obtain ⟨pairs, hp, hmax⟩ := exists_maximum (b :: bs) (g :: gs)
    obtain ⟨qs, hq, hlen⟩ := exchange_heads hb hg hp
    refine ⟨qs, hq.add hc, ?_⟩
    intro rs hr
    have hbound := hmax rs hr
    exact le_trans hbound hlen
