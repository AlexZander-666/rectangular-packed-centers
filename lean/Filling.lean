import Board
import Mathlib.Data.Finset.Max

namespace Cross282
open Finset

theorem halo_in_board {n r : ℕ} {A : Finset Point}
    (hA : A ⊆ inside (n-2) (r-2)) : halo A ⊆ box n r := by
  intro q hq
  obtain ⟨⟨i,j⟩, hp, hc⟩ := mem_biUnion.mp hq
  have hi := hA hp
  simp only [inside, mem_product, mem_Icc] at hi
  simp only [cross, mem_insert, mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl <;>
    simp only [box, mem_product, mem_range] <;> constructor <;> omega

theorem private_cell {H W : ℕ} {A : Finset Point} (hA : A ⊆ inside H W)
    (hne : 0 < A.card) : ∃ p ∈ A, halo (A.erase p) ⊂ halo A := by
  obtain ⟨⟨i,j⟩, hp, hmin⟩ := exists_min_image A Prod.fst (card_pos.mp hne)
  have hi := hA hp
  simp only [inside, mem_product, mem_Icc] at hi
  refine ⟨(i,j), hp, ?_⟩
  have hsub : halo (A.erase (i,j)) ⊆ halo A := by
    intro q hq
    obtain ⟨p, ha, hc⟩ := mem_biUnion.mp hq
    exact mem_biUnion.mpr ⟨p, (mem_erase.mp ha).2, hc⟩
  refine (ssubset_iff_of_subset hsub).mpr ⟨(i-1,j),
    mem_biUnion.mpr ⟨(i,j), hp, by simp [cross]⟩, ?_⟩
  intro h
  obtain ⟨⟨x,y⟩, hxy, he⟩ := mem_biUnion.mp h
  obtain ⟨hne', hin⟩ := mem_erase.mp hxy
  have hx : i ≤ x := hmin _ hin
  simp only [cross, mem_insert, mem_singleton, Prod.mk.injEq] at he
  apply hne'
  exact Prod.ext (show x = i by omega) (show y = j by omega)

theorem prune {H W k : ℕ} (A : Finset Point) (ha : A ⊆ inside H W) (hk : k ≤ A.card) :
    ∃ S ⊆ A, S.card = k ∧ (halo S).card + A.card ≤ (halo A).card + k := by
  by_cases he : k = A.card
  · exact ⟨A, Subset.rfl, he.symm, by omega⟩
  obtain ⟨p,hp,hlt⟩ := private_cell ha (by omega)
  have hcard := card_erase_of_mem hp
  have hsub := erase_subset p A
  obtain ⟨S, hs, hc, hb⟩ := prune (A.erase p) (Subset.trans hsub ha) (by omega : k ≤ _)
  have := card_lt_card hlt
  exact ⟨S, Subset.trans hs hsub, hc, by omega⟩
termination_by A.card
decreasing_by omega

def realized (n r m k : ℕ) : Prop :=
  ∃ B ⊆ box n r, B.card = m ∧ k ≤ (full n r B).card

theorem fill {n r m : ℕ} (hm : m ≤ n*r) (S : Finset Point)
    (hs : S ⊆ inside (n-2) (r-2)) (hb : (halo S).card ≤ m) :
    realized n r m S.card := by
  obtain ⟨B, hsb, hbox, hc⟩ := exists_subsuperset_card_eq (halo_in_board hs) hb
    (by simpa [box] using hm)
  refine ⟨B, hbox, hc, card_le_card ?_⟩
  intro p hp
  exact mem_filter.mpr ⟨hs hp, fun q hq => hsb (mem_biUnion.mpr ⟨p,hp,hq⟩)⟩

theorem zero_realized {n r m : ℕ} (hm : m ≤ n*r) : realized n r m 0 := by
  simpa using fill hm ∅ (empty_subset _) (by simp [halo])

theorem full_halo {n r : ℕ} (B : Finset Point) : halo (full n r B) ⊆ B := by
  intro p hp
  obtain ⟨q,hq,hp'⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp hq).2 hp'

theorem rows_more {H W m m' k : ℕ} (h : rowFeasible H W m k) (hle : m ≤ m') :
    rowFeasible H W m' k := by
  rcases h with hz | ⟨hkm,w,u,v,a,b,c,d,e,f,g⟩
  · exact Or.inl hz
  exact Or.inr ⟨by omega,w,u,v,a,b,c,d,e,f,by omega⟩

def optimum (n r m : ℕ) := if n < 3 ∨ r < 3 then 0 else selectCount (n-2) (r-2) m

def isMaximum (n r m k : ℕ) : Prop :=
  (∃ B ⊆ box n r, B.card = m ∧ (full n r B).card = k) ∧
  ∀ B ⊆ box n r, B.card = m → (full n r B).card ≤ k

theorem thin {n r m : ℕ} (hm : m ≤ n*r) (ht : n < 3 ∨ r < 3) :
    isMaximum n r m 0 := by
  have he : inside (n-2) (r-2) = ∅ := by
    ext p
    simp only [inside, mem_product, mem_Icc, notMem_empty, iff_false]
    omega
  obtain ⟨B,hb,hc,_⟩ := zero_realized hm
  exact ⟨⟨B,hb,hc,by simp [full,he]⟩,fun _ _ _ => by simp [full,he]⟩

end Cross282
