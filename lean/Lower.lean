import Board

/-! Placement of a peak and two arms in the inner board.
Each arm also supplies a cover of the required cells beyond the peak.
-/

namespace Cross282
open Finset

/-- A segment in row r, with fixed middle column and nested widths. -/
private def segment (W r t : ℕ) : Finset Point :=
  {r} ×ˢ Ico ((W+2)/2 - t/2) ((W+2)/2 + (t+1)/2)

private theorem segment_mem {W r t : ℕ} {p : Point} :
    p ∈ segment W r t ↔
      p.1 = r ∧ (W+2)/2 - t/2 ≤ p.2 ∧ p.2 < (W+2)/2 + (t+1)/2 := by
  simp only [segment, mem_product, mem_singleton, mem_Ico]

private theorem segment_card {W r t : ℕ} (h : t ≤ W+2) :
    (segment W r t).card = t := by
  rw [segment, card_product, card_singleton, one_mul, Nat.card_Ico]
  omega

private theorem segment_mono {W r t s : ℕ} (h : t ≤ s) :
    segment W r t ⊆ segment W r s := by
  intro p hp
  rw [segment_mem] at hp ⊢
  omega

private theorem segment_inside {W H r t : ℕ} (h : t ≤ W) (hl : 1 ≤ r) (hr : r ≤ H) :
    segment W r t ⊆ inside H W := by
  intro p hp
  rw [segment_mem] at hp
  simp only [inside, mem_product, mem_Icc]
  omega

private theorem segment_halo {W r t : ℕ} (h : t ≤ W) {p : Point}
    (hp : p ∈ halo (segment W r t)) :
    p ∈ segment W r (t+2) ∨ p ∈ segment W (r-1) t ∨ p ∈ segment W (r+1) t := by
  obtain ⟨⟨i,j⟩, hq, hcross⟩ := mem_biUnion.mp hp
  simp only [segment_mem] at hq
  simp only [cross, mem_insert, mem_singleton] at hcross
  rcases hcross with rfl | rfl | rfl | rfl | rfl
  · left; rw [segment_mem]; omega
  · right; left; rw [segment_mem]; omega
  · right; right; rw [segment_mem]; omega
  · left; rw [segment_mem]; omega
  · left; rw [segment_mem]; omega

private theorem halo_join (S T : Finset Point) :
    halo (S ∪ T) = halo S ∪ halo T := by
  exact union_biUnion

/-- Advance by one row toward the chosen end. -/
private def advance (down : Bool) (r : ℕ) := if down then r+1 else r-1

private theorem step_halo {W r t : ℕ} {down : Bool} (h : t ≤ W) (hl : 1 ≤ r)
    {p : Point} (hp : p ∈ halo (segment W (advance down r) t)) :
    p ∈ segment W (advance down r) (t+2) ∨ p ∈ segment W r t ∨
      p ∈ segment W (advance down (advance down r)) t := by
  have ht := segment_halo h hp
  cases down
  · simp only [advance, Bool.false_eq_true, if_false, Nat.sub_add_cancel hl] at ht ⊢
    exact ht.imp_right Or.symm
  · simpa [advance] using ht

/-- The arm omits its starting row r. Its cover includes the vertical projection
of that starting segment into the next row, even if no centers remain. -/
private theorem place_arm {H W : ℕ} (down : Bool) (u : List ℕ) (r w : ℕ)
    (hw : w ∈ Icc 1 W) (hu : u.sum < w) (hl : 1 ≤ r) (hr : r ≤ H)
    (hf : if down then r + u.length ≤ H else u.length < r) :
    ∃ A T : Finset Point, A ⊆ inside H W ∧
      (∀ p ∈ A, if down then r < p.1 else p.1 < r) ∧
      A.card = cells w u ∧ T.card ≤ covered w u ∧
      segment W (advance down r) w ⊆ T ∧ halo A ⊆ segment W r w ∪ T := by
  rw [mem_Icc] at hw
  induction u generalizing r w with
  | nil =>
    refine ⟨∅, segment W (advance down r) w, empty_subset _, by simp, by simp [cells],
      ?_, Subset.rfl, ?_⟩
    · rw [segment_card (by omega), covered]
    · simp [halo]
  | cons a u ih =>
    rw [List.sum_cons] at hu
    rw [List.length_cons] at hf
    let s := advance down r
    have hs : 1 ≤ s ∧ s ≤ H ∧ (if down then r < s else s < r) ∧
        (if down then s + u.length ≤ H else u.length < s) := by
      cases down <;> simp only [s, advance, Bool.false_eq_true, if_false, if_true] at hf ⊢ <;>
        omega
    obtain ⟨A, T, hi, ha, hc, ht, hv, hj⟩ :=
      ih s (w-a) (by omega) (by omega) hs.1 hs.2.1 hs.2.2.2
    let z := max (w-a+2) w
    have hz : w-a+2 ≤ z ∧ w ≤ z ∧ z ≤ W+2 := by unfold z; omega
    have hd : Disjoint (segment W s (w-a)) A := by
      apply disjoint_left.mpr
      intro p hp hpa
      have eq := (segment_mem.mp hp).1
      have hpa' := ha p hpa
      cases down <;> simp [eq] at hpa'
    refine ⟨segment W s (w-a) ∪ A, segment W s z ∪ T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact union_subset (segment_inside (by omega) hs.1 hs.2.1) hi
    · intro p hp
      have rlt := hs.2.2.1
      rcases mem_union.mp hp with h | h
      · have eq := (segment_mem.mp h).1
        rw [eq]
        exact rlt
      · have h' := ha p h
        cases down <;> simp only [Bool.false_eq_true, if_false, if_true] at rlt h' ⊢ <;> omega
    · rw [card_union_of_disjoint hd, segment_card (by omega), hc, cells]
    · apply (card_union_le _ _).trans
      rw [segment_card hz.2.2, covered]
      exact Nat.add_le_add_left ht z
    · exact fun _ hp ↦ mem_union_left _ (segment_mono hz.2.1 hp)
    · rw [halo_join]
      intro p hp
      rcases mem_union.mp hp with h | h
      · rcases step_halo (down := down) (r := r) (show w-a ≤ W by omega) hl h with h₁ | h₂ | h₃
        · exact mem_union_right _ (mem_union_left _ (segment_mono hz.1 h₁))
        · exact mem_union_left _ (segment_mono (Nat.sub_le _ _) h₂)
        · exact mem_union_right _ (mem_union_right _ (hv h₃))
      · apply mem_union_right
        rcases mem_union.mp (hj h) with h₁ | h₂
        · exact mem_union_left _ (segment_mono (by omega : w-a ≤ z) h₁)
        · exact mem_union_right _ h₂

/-- A profile with legal drops is realized by centers in the inner board whose
five-cell neighborhoods together use at most the predicted number of cells. -/
theorem geometric_lower {H W w : ℕ} {u v : List ℕ}
    (hw : 0 < w) (hwW : w ≤ W) (hu : u.sum < w) (hv : v.sum < w)
    (hr : rows u v ≤ H) :
    ∃ A : Finset Point, A ⊆ inside H W ∧ A.card = centers w u v ∧
      (halo A).card ≤ unionCount w u v := by
  unfold rows at hr
  let r := 1 + u.length
  have hl : 1 ≤ r := by unfold r; omega
  have hh : r ≤ H := by unfold r; omega
  obtain ⟨U, S, hiU, hU, hcU, hcS, hS, huS⟩ :=
    place_arm (H := H) false u r w (mem_Icc.mpr ⟨hw, hwW⟩) hu hl hh
      (by change u.length < r; unfold r; omega)
  obtain ⟨V, T, hiV, hV, hcV, hcT, hT, hvT⟩ :=
    place_arm (H := H) true v r w (mem_Icc.mpr ⟨hw, hwW⟩) hv hl hh hr
  change ∀ p ∈ U, p.1 < r at hU
  change ∀ p ∈ V, r < p.1 at hV
  have du : Disjoint (segment W r w) U := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (hU p hp').ne (segment_mem.mp hp).1
  have dv : Disjoint (segment W r w ∪ U) V := by
    apply disjoint_left.mpr
    intro p hp hp'
    have lt := hV p hp'
    rcases mem_union.mp hp with h | h
    · exact lt.ne' (segment_mem.mp h).1
    · exact lt.not_ge (hU p h).le
  refine ⟨segment W r w ∪ U ∪ V, ?_, ?_, ?_⟩
  · exact union_subset (union_subset (segment_inside hwW hl hh) hiU) hiV
  · rw [card_union_of_disjoint dv, card_union_of_disjoint du,
      segment_card (by omega), hcU, hcV, centers]
  · have sub : halo (segment W r w ∪ U ∪ V) ⊆ segment W r (w+2) ∪ S ∪ T := by
      rw [halo_join, halo_join]
      intro p hp
      have hwide : segment W r w ⊆ segment W r (w+2) := segment_mono (by omega)
      rcases mem_union.mp hp with h | h
      · rcases mem_union.mp h with h₁ | h₁
        · rcases segment_halo hwW h₁ with h₂ | h₂ | h₂
          · exact mem_union_left _ (mem_union_left _ h₂)
          · exact mem_union_left _ (mem_union_right _ (hS h₂))
          · exact mem_union_right _ (hT h₂)
        · rcases mem_union.mp (huS h₁) with h₂ | h₂
          · exact mem_union_left _ (mem_union_left _ (hwide h₂))
          · exact mem_union_left _ (mem_union_right _ h₂)
      · rcases mem_union.mp (hvT h) with h₂ | h₂
        · exact mem_union_left _ (mem_union_left _ (hwide h₂))
        · exact mem_union_right _ h₂
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ hcT
    apply (card_union_le _ _).trans
    rw [segment_card (by omega)]
    exact Nat.add_le_add_left hcS _

end Cross282
