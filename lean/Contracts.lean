import Result
import Cost

namespace Cross282
open Cost

/-- The arithmetic run produces the exact extremum and satisfies the stated cost bounds. -/
def MainClaim : Prop := ∀ n r m : ℕ, 0 < n → 0 < r → m ≤ n*r →
  let z := run n r m
  isMaximum n r m z.answer ∧ z.answer = optimum n r m ∧
  bits z.answer ≤ B n r ∧ z.rounds ≤ B n r ∧
  (∀ f ∈ z.trace, ∀ i ∈ f, i.width ≤ 8 * B n r) ∧
  time z.trace ≤ 1048576 * (B n r)^3 ∧ space z.trace ≤ 8192 * B n r

theorem main_result : MainClaim := by
  intro n r m hn hr hm
  obtain ⟨hv,hb⟩ := bit_bound hn hr hm
  have eq : (run n r m).answer = optimum n r m := by
    simp only [hv, optimum, min_lt_iff]
  exact ⟨eq.symm ▸ board_maximum n r m hn hr hm, eq, hb⟩

end Cross282

namespace Cross282

def CapacityClaim : Prop := ∀ H W b : ℕ, 0 < H → 0 < W →
  (∃ A ⊆ inside H W, (halo A).card ≤ A.card + b ∧ A.card = capacity H W b) ∧
  ∀ A ⊆ inside H W, (halo A).card ≤ A.card + b → A.card ≤ capacity H W b

theorem capacity_exact : CapacityClaim := by
  intro H W b hH hW
  constructor
  · by_cases hb : b < 4
    · exact ⟨∅, Finset.empty_subset _, by simp [halo], by simp [capacity,hb]⟩
    obtain ⟨w,u,v,⟨hw,hwW,hu,hv,hr,hd⟩,he⟩ := profile_attains hH hW (le_of_not_gt hb)
    obtain ⟨A,ha,hc,hh⟩ := geometric_lower hw hwW hu hv hr
    have := union_formula w u v hu hv
    exact ⟨A,ha,by omega,hc.trans ((center_mass w u v hu hv).trans he)⟩
  · intro A ha h
    have h₁ := rows_more (geometric_upper A ha) h
    have h₂ := ((numeric_iff_rows hH hW _ _).mpr h₁).2
    simpa using h₂

end Cross282
