import Board
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A one-sided compression estimate for arbitrary sets of centres

Moving away from a widest row, delete empty rows and replace every remaining width by
the maximum from there to the end.  The side estimate tracks the increase in external
boundary when the preceding row has itself been widened.
-/

namespace Cross282
open Finset

private def sliceSum (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range (n+1), f (i+1)

private lemma sliceSum_step (f : ℕ → ℕ) (n : ℕ) :
    sliceSum f (n+1) = sliceSum (fun i ↦ f (i+1)) n + f 1 := by
  unfold sliceSum
  rw [sum_range_succ']

/-- The boundary surcharge is at most q minus *any* old width, including the old
preceding width. Thus a new preceding width equal to their maximum incurs no surcharge. -/
private theorem upperSide (n : ℕ) (f z : ℕ → ℕ) (q : ℕ) (hq : 0 < q)
    (hcap : ∀ i ≤ n, f i ≤ q)
    (hend : f (n+1) = 0)
    (hprev : ∀ i ≤ n, f i ≤ z (i+1))
    (hself : ∀ i ≤ n, 0 < f (i+1) → f (i+1) + 2 ≤ z (i+1)) :
    ∃ u : List ℕ, u.length ≤ n ∧ u.sum < q ∧ sliceSum f n ≤ cells q u ∧
      ∀ i ≤ n, sliceSum f n + covered q u + f i ≤ sliceSum z n + cells q u + q := by
  induction n generalizing f z q with
  | zero =>
    refine ⟨[], le_rfl, by simpa, ?_, ?_⟩
    · simp [sliceSum, cells, show f 1 = 0 from hend]
    · intro i hi
      have h : f 0 ≤ z 1 := hprev 0 le_rfl
      have : i = 0 := by omega
      subst i
      simp only [sliceSum, sum_range_one, cells, covered, Nat.zero_add, hend]
      omega
  | succ n ih =>
    let F : ℕ → ℕ := fun i ↦ f (i+1)
    let Z : ℕ → ℕ := fun i ↦ z (i+1)
    obtain ⟨j, hj, hm⟩ := exists_max_image (range (n+1)) F (by simp)
    have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
    have hm' : ∀ i ≤ n, F i ≤ F j :=
      fun i hi ↦ hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
    have hJ : F j ≤ q := hcap (j+1) (by omega)
    have hx : f 1 ≤ F j := hm' 0 (by omega)
    have hall : ∀ i ≤ n+1, f i ≤ max (f 0) (F j) := by
      rintro (_ | i) hi
      · exact le_max_left _ _
      · exact (hm' i (by omega)).trans (le_max_right _ _)
    have recSide := fun (v : ℕ) (hv : 0 < v) (hc : ∀ i ≤ n, F i ≤ v) ↦
      ih F Z v hv hc hend (fun i hi ↦ hprev (i+1) (by omega))
        (fun i hi ↦ hself (i+1) (by omega))
    have hp : f 0 ≤ z 1 := hprev 0 (by omega)
    have hpq : f 0 ≤ q := hcap 0 (by omega)
    rw [sliceSum_step, sliceSum_step z]
    change ∃ u : List ℕ, u.length ≤ n+1 ∧ u.sum < q ∧ sliceSum F n + f 1 ≤ cells q u ∧
      ∀ i ≤ n+1, sliceSum F n + f 1 + covered q u + f i ≤ sliceSum Z n + z 1 + cells q u + q
    by_cases he : f 1 = 0
    · obtain ⟨u, hl, hs, ha, hb⟩ := recSide q hq (fun i hi ↦ (hm' i hi).trans hJ)
      refine ⟨u, by omega, hs, by omega, ?_⟩
      intro i hi
      have h := hb j hj'
      have hh := hall i hi
      omega
    · obtain ⟨u, hl, hs, ha, hb⟩ := recSide (F j) (by omega) hm'
      refine ⟨(q-F j) :: u, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [List.sum_cons]; omega
      · rw [cells, show q - (q - F j) = F j by omega]; omega
      · intro i hi
        have h := hb j hj'
        have hh := hall i hi
        have hz : f 1 + 2 ≤ z 1 := hself 0 (by omega) (show 0 < f 1 by omega)
        rw [cells, covered, show q - (q - F j) = F j by omega]
        omega


private def lineAt (A : Finset Point) (i : ℕ) := A.filter (fun p ↦ p.1 = i)

private def lineSize (A : Finset Point) (i : ℕ) := (lineAt A i).card

private lemma onLine {A : Finset Point} {i : ℕ} {p : Point} :
    p ∈ lineAt A i ↔ p ∈ A ∧ p.1 = i := mem_filter

private lemma inFrame {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    {p : Point} (hp : p ∈ A) : (1 ≤ p.1 ∧ p.1 ≤ H) ∧ (1 ≤ p.2 ∧ p.2 ≤ W) := by
  simpa [inside] using hA hp

private lemma lineBounds {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    {i : ℕ} (hp : 0 < lineSize A i) : 1 ≤ i ∧ i ≤ H := by
  obtain ⟨p, h⟩ := card_pos.mp hp
  obtain ⟨ha, rfl⟩ := onLine.mp h
  exact (inFrame hA ha).1

private lemma lineWidth {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    (i : ℕ) : lineSize A i ≤ W := by
  suffices (lineAt A i).card ≤ (Icc 1 W).card by simpa [Nat.card_Icc, lineSize] using this
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    exact mem_Icc.mpr (inFrame hA (onLine.mp hp).1).2
  · intro p hp q hq he
    exact Prod.ext ((onLine.mp hp).2.trans (onLine.mp hq).2.symm) he

private lemma haloSubset (A : Finset Point) : A ⊆ halo A := by
  intro p hp
  exact mem_biUnion.mpr ⟨p, hp, by simp [cross]⟩

private lemma lineExpand {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    (i : ℕ) (hi : 0 < lineSize A i) : lineSize A i + 2 ≤ lineSize (halo A) i := by
  obtain ⟨p, hp, hmin⟩ := exists_min_image (lineAt A i) Prod.snd (card_pos.mp hi)
  obtain ⟨q, hq, hmax⟩ := exists_max_image (lineAt A i) Prod.snd (card_pos.mp hi)
  obtain ⟨ha, hpi⟩ := onLine.mp hp
  obtain ⟨hb, hqi⟩ := onLine.mp hq
  have hp1 := (inFrame hA ha).2.1
  let a : Point := (i, p.2 - 1)
  let b : Point := (i, q.2 + 1)
  have hna : a ∉ lineAt A i := by
    intro h
    have : p.2 ≤ p.2 - 1 := hmin a h
    omega
  have hnb : b ∉ insert a (lineAt A i) := by
    intro h
    rcases mem_insert.mp h with e | h'
    · have hle := hmin q hq
      have : q.2 + 1 = p.2 - 1 := congrArg Prod.snd e
      omega
    · have : q.2 + 1 ≤ q.2 := hmax b h'
      omega
  have hs : insert b (insert a (lineAt A i)) ⊆ lineAt (halo A) i := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact onLine.mpr ⟨mem_biUnion.mpr ⟨q, hb, by simp [cross, b, hqi]⟩, rfl⟩
    rcases mem_insert.mp hr with rfl | hr
    · exact onLine.mpr ⟨mem_biUnion.mpr ⟨p, ha, by simp [cross, a, hpi]⟩, rfl⟩
    · exact onLine.mpr ⟨haloSubset A (onLine.mp hr).1, (onLine.mp hr).2⟩
  have h := card_le_card hs
  rw [card_insert_of_notMem hnb, card_insert_of_notMem hna] at h
  exact h

private lemma lineNeighbor (A : Finset Point) {i j : ℕ}
    (h : j = i-1 ∨ j = i+1) : lineSize A i ≤ lineSize (halo A) j := by
  apply card_le_card_of_injOn (fun p : Point ↦ (j,p.2))
  · intro p hp
    obtain ⟨ha, hi⟩ := onLine.mp hp
    refine onLine.mpr ⟨mem_biUnion.mpr ⟨p, ha, ?_⟩, rfl⟩
    rcases h with rfl | rfl <;> simp [cross, hi]
  · intro p hp q hq he
    exact Prod.ext ((onLine.mp hp).2.trans (onLine.mp hq).2.symm) (Prod.mk.inj he).2

private lemma haloHeight {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    {p : Point} (hp : p ∈ halo A) : p.1 < H+2 := by
  obtain ⟨q, hq, he⟩ := mem_biUnion.mp hp
  have h := (inFrame hA hq).1.2
  simp only [cross, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> omega


private lemma lineSplit (A : Finset Point) {P H : ℕ} (hP : 1 ≤ P) (hPH : P ≤ H)
    (hA : ∀ p ∈ A, p.1 < H+2) :
    A.card = lineSize A P + sliceSum (fun i ↦ lineSize A (P-i)) (P-1) +
      sliceSum (fun i ↦ lineSize A (P+i)) (H-P) := by
  have hmap : Set.MapsTo Prod.fst (↑A : Set Point) (↑(range (H+2)) : Set ℕ) :=
    fun p hp ↦ mem_range.mpr (hA p hp)
  have ht : A.card = ∑ i ∈ range (H+2), lineSize A i := card_eq_sum_card_fiberwise hmap
  have left : sliceSum (fun i ↦ lineSize A (P-i)) (P-1) =
      ∑ i ∈ range P, lineSize A i := by
    unfold sliceSum
    rw [Nat.sub_add_cancel hP, ← sum_range_reflect (lineSize A) P]
    apply sum_congr rfl
    intro i _
    exact congrArg (lineSize A) (show P-(i+1) = P-1-i by omega)
  rw [ht, left, show H+2 = (P+1)+(H-P+1) by omega,
    sum_range_add, sum_range_succ (lineSize A) P]
  unfold sliceSum
  rw [Nat.add_comm (∑ i ∈ range P, lineSize A i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show P+1+i = P+(i+1) by omega]


private lemma upperRay {A : Finset Point} {H W : ℕ} (hA : A ⊆ inside H W)
    {P : ℕ} (hP : 0 < lineSize A P) (hm : ∀ i, lineSize A i ≤ lineSize A P)
    (n : ℕ) (r : ℕ → ℕ) (hr : r 0 = P)
    (hstep : ∀ i, r (i+1) = r i - 1 ∨ r (i+1) = r i + 1)
    (hout : r (n+1) = 0 ∨ H < r (n+1)) :
    ∃ u : List ℕ, u.length ≤ n ∧ u.sum < lineSize A P ∧
      sliceSum (fun i ↦ lineSize A (r i)) n ≤ cells (lineSize A P) u ∧
      sliceSum (fun i ↦ lineSize A (r i)) n + covered (lineSize A P) u ≤
        sliceSum (fun i ↦ lineSize (halo A) (r i)) n + cells (lineSize A P) u := by
  have hend : lineSize A (r (n+1)) = 0 := by
    by_contra ht
    have hb := lineBounds hA (show 0 < lineSize A (r (n+1)) by omega)
    omega
  obtain ⟨u, hl, hs, ha, hb⟩ := upperSide n (fun i ↦ lineSize A (r i))
    (fun i ↦ lineSize (halo A) (r i)) (lineSize A P) hP
    (fun i _ ↦ hm (r i)) hend (fun i _ ↦ lineNeighbor A (hstep i))
    (fun i _ ↦ lineExpand hA (r (i+1)))
  refine ⟨u, hl, hs, ha, ?_⟩
  have h := hb 0 (Nat.zero_le n)
  rw [hr] at h
  exact Nat.le_of_add_le_add_right h

/-- Every family of legal centres has a row witness for its exact five-cell union budget. -/
theorem geometric_upper {H W : ℕ} (A : Finset Point) (hA : A ⊆ inside H W) :
    rowFeasible H W (halo A).card A.card := by
  by_cases hempty : A.card = 0
  · exact Or.inl hempty
  obtain ⟨p, hp, hmax⟩ := exists_max_image A (fun p ↦ lineSize A p.1)
    (card_pos.mp (by omega))
  let P := p.1
  have hpeak : 0 < lineSize A P := card_pos.mpr ⟨p, onLine.mpr ⟨hp, rfl⟩⟩
  obtain ⟨hP, hPH⟩ := lineBounds hA hpeak
  have hm : ∀ i, lineSize A i ≤ lineSize A P := by
    intro i
    by_cases h : lineSize A i = 0
    · omega
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (lineAt A i).card from Nat.pos_of_ne_zero h)
    obtain ⟨hqA, hqi⟩ := onLine.mp hq
    rw [← hqi]
    exact hmax q hqA
  obtain ⟨u, hul, hus, hua, hub⟩ := upperRay hA hpeak hm (P-1) (fun i ↦ P-i)
    rfl (fun i ↦ Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨v, hvl, hvs, hva, hvb⟩ := upperRay hA hpeak hm (H-P) (fun i ↦ P+i)
    rfl (fun i ↦ Or.inr (by omega)) (Or.inr (by omega))
  have hc := lineSplit A hP hPH (fun _ h ↦ haloHeight hA (haloSubset A h))
  have hz := lineSplit (halo A) hP hPH (fun _ h ↦ haloHeight hA h)
  have he := lineExpand hA P hpeak
  refine Or.inr ⟨card_le_card (haloSubset A), lineSize A P, u, v, hpeak,
    lineWidth hA P, hus, hvs, ?_, ?_, ?_⟩
  · unfold rows
    omega
  · unfold centers
    omega
  · unfold centers unionCount
    omega

end Cross282
