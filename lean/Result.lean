import Filling
import Upper
import Lower

namespace Cross282
open Finset

theorem realize_rows {n r m k : ℕ} (hm : m ≤ n*r)
    (h : rowFeasible (n-2) (r-2) m k) : realized n r m k := by
  rcases h with hz | ⟨_,w,u,v,a,b,c,d,e,f,g⟩
  · subst k
    exact zero_realized hm
  obtain ⟨A, hA, hc, hv⟩ := geometric_lower a b c d e
  obtain ⟨S, hs, he, hb⟩ := prune A hA (show k ≤ A.card by omega)
  have hf := fill hm S (Subset.trans hs hA) (by omega)
  rwa [he] at hf

theorem bound_board {n r m : ℕ} (B : Finset Point) (hc : B.card = m) :
    rowFeasible (n-2) (r-2) m (full n r B).card := by
  have h := geometric_upper (full n r B) (filter_subset _ (inside (n-2) (r-2)))
  exact rows_more h (by rw [← hc]; exact card_le_card (full_halo B))

def BoardClaim : Prop := ∀ n r m : ℕ, 0 < n → 0 < r → m ≤ n*r →
  isMaximum n r m (optimum n r m)

theorem board_maximum : BoardClaim := by
  intro n r m _ _ hm
  unfold optimum
  split
  · exact thin hm (by assumption)
  · obtain ⟨hl,hr⟩ := select_rows (show 0 < n-2 by omega) (show 0 < r-2 by omega) m
    obtain ⟨B,hb,hc,hk⟩ := realize_rows hm hl
    exact ⟨⟨B,hb,hc, Nat.le_antisymm (hr _ (bound_board B hc)) hk⟩,
      fun T _ hT => hr _ (bound_board T hT)⟩

end Cross282
