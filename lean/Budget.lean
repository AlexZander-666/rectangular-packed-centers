import Init

/-!
# External boundary budget of a compressed cross profile

Widths fall outwards from a peak. The list on each side stores the successive drops.
All counts are natural numbers. This file concerns profiles, not the compression map.
-/
namespace Cross282

/-- Loss from a single side that saves d boundary cells. -/
def g (d : Nat) := ((d + 1) / 2) * ((d + 2) / 2)

theorem g_square (d : Nat) : g d = (d + 1) * (d + 1) / 4 := by
  let t := (d + 1) / 2
  have ht : (d + 1) / 2 = t := rfl
  unfold g
  rw [ht]
  have hp : d + 1 = 2*t ∨ d + 1 = 2*t + 1 := by omega
  rcases hp with he | ho
  · rw [show (d + 2)/2 = t by omega, he,
      show 2*t*(2*t) = 4*(t*t) by grind]
    omega
  · rw [show (d + 2)/2 = t+1 by omega, ho,
      show (2*t+1)*(2*t+1) = 4*(t*(t+1))+1 by grind]
    omega

theorem g_step (d : Nat) : g (d + 1) = g d + (d + 2)/2 := by
  unfold g
  rw [show (d+1+2)/2 = (d+1)/2+1 by omega, show d+1+1 = d+2 by omega,
    Nat.mul_add_one, Nat.mul_comm ((d+2)/2) ((d+1)/2)]

theorem g_pair (d : Nat) : g (d+2) = g d + d + 2 := by
  rw [g_step (d+1), g_step d]
  omega

/-- Boundary saving of a side, compared with constant width. -/
def saving : List Nat → Nat
  | [] => 0
  | a :: t => min a 2 + saving t

/-- Missing area. A drop affects its own row and all further rows. -/
def missing : List Nat → Nat
  | [] => 0
  | a :: t => (t.length + 1) * a + missing t

theorem saving_bounds (u : List Nat) :
    saving u ≤ 2 * u.length ∧ saving u ≤ u.sum := by
  induction u with
  | nil => simp [saving]
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons, saving]
    omega

theorem side_lower (u : List Nat) : g (saving u) ≤ missing u := by
  induction u with
  | nil => decide
  | cons a t ih =>
    have ht := (saving_bounds t).1
    simp only [saving, missing]
    match a with
    | 0 => simp [ih]
    | 1 =>
      rw [show min 1 2 + saving t = saving t + 1 by omega, g_step, Nat.mul_one]
      omega
    | n+2 =>
      rw [show min (n+2) 2 + saving t = saving t + 2 by omega, g_pair]
      have hm := Nat.mul_le_mul_left (t.length+1) (show 2 ≤ n+2 by omega)
      omega

/-- Fill drops from the far end. The result has at most one step of size one. -/
def steep : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, d => (d - 2*n) :: steep n (min d (2*n))

theorem side_exact (n d : Nat) (hd : d ≤ 2*n) :
    (steep n d).length = n ∧ (steep n d).sum = d ∧
    saving (steep n d) = d ∧ missing (steep n d) = g d := by
  induction n generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    decide
  | succ n ih =>
    obtain ⟨l, s, r, a⟩ := ih (min d (2*n)) (by omega)
    rw [steep, List.length_cons, List.sum_cons, saving, missing, l, s, r, a]
    refine ⟨rfl, by omega, by omega, ?_⟩
    by_cases h : d ≤ 2*n
    · rw [show min d (2*n) = d by omega, show d - 2*n = 0 by omega]
      simp
    rw [show min d (2*n) = 2*n by omega]
    have hcases : d = 2*n+1 ∨ d = 2*n+2 := by omega
    rcases hcases with rfl | rfl
    · rw [g_step (2*n), show 2*n+1-2*n = 1 by omega, Nat.mul_one]
      omega
    · rw [g_pair (2*n), show 2*n+2-2*n = 2 by omega]
      omega

end Cross282

namespace Cross282

/-- Loss for two balanced arms. -/
def G (d : Nat) := g (d/2) + g ((d+1)/2)

theorem G_step (d : Nat) : G (d+1) = G d + (d/2+2)/2 := by
  unfold G
  rw [show (d+1+1)/2 = d/2+1 by omega, g_step]
  omega

theorem G_mono {x y : Nat} (h : x ≤ y) : G x ≤ G y := by
  obtain ⟨n, rfl⟩ := Nat.le.dest h
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [show x+n.succ = (x+n)+1 by omega, G_step]
    omega

private theorem balance_ordered (a b : Nat) (hab : a ≤ b) : G (a+b) ≤ g a + g b := by
  by_cases h : b ≤ a+1
  · unfold G
    rw [show (a+b)/2 = a by omega, show (a+b+1)/2 = b by omega]
    exact Nat.le_refl _
  have step := balance_ordered (a+1) (b-1) (by omega)
  rw [show a+1+(b-1) = a+b by omega, g_step a] at step
  have hb := g_step (b-1)
  rw [show b-1+1=b by omega] at hb
  omega
termination_by b

theorem balance (a b : Nat) : G (a+b) ≤ g a + g b := by
  by_cases h : a ≤ b
  · exact balance_ordered a b h
  rw [Nat.add_comm a b, Nat.add_comm (g a)]
  exact balance_ordered b a (by omega)

theorem two_steps (d h : Nat) (hs : d + 2 ≤ 2*h) : G d ≤ G (d-2) + h := by
  match d with
  | 0 => change G 0 ≤ G 0 + h; omega
  | 1 =>
    have ht := G_step 0
    change G 1 = G 0 + 1 at ht
    change G 1 ≤ G 0 + h
    omega
  | m+2 =>
    rw [G_step (m+1), G_step m, show m+2-2 = m by omega]
    omega

/-- Area bound for given spans. Natural subtraction truncates at zero. -/
def area (h w b : Nat) := h*w - G (2*(h+w)-b)

theorem area_symm (h w b : Nat) : area h w b = area w h b := by
  unfold area
  rw [Nat.mul_comm h w, Nat.add_comm h w]

theorem area_step (h w b : Nat) (hh : 0 < h) (hw : 2*(w+1)+2 ≤ b) :
    area h w b ≤ area h (w+1) b := by
  have ht := two_steps (2*(h+(w+1))-b) h (by omega)
  rw [show 2*(h+(w+1))-b-2 = 2*(h+w)-b by omega] at ht
  unfold area
  rw [Nat.mul_add_one h w]
  omega

theorem width_mono {h w W b : Nat} (hh : 0 < h) (hle : w ≤ W) (hW : 2*W+2 ≤ b) :
    area h w b ≤ area h W b := by
  obtain ⟨n, rfl⟩ := Nat.le.dest hle
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    apply Nat.le_trans (ih (by omega) (by omega))
    exact area_step h (w+n) b hh (by omega)

theorem area_mono {h w H W b : Nat} (hh : 0 < h) (hw : 0 < w)
    (hr : h ≤ H) (hc : w ≤ W) (hH : 2*H+2 ≤ b) (hW : 2*W+2 ≤ b) :
    area h w b ≤ area H W b := by
  apply Nat.le_trans (width_mono hh hc hW)
  rw [area_symm h W b, area_symm H W b]
  exact width_mono (by omega) hr hH

end Cross282

namespace Cross282

/-- A common width and two drops that fit the same h rows and attain the area bound.
In the even square obstruction we may use one less than the allowed width. -/
theorem split_witness (h w b : Nat) (hh : 0 < h) (hw : 0 < w)
    (bh : 2*h + 2 ≤ b) (bw : 2*w + 2 ≤ b) :
    ∃ v x y : Nat, 0 < v ∧ v ≤ w ∧ x < v ∧ y < v ∧
      (x+1)/2 + (y+1)/2 < h ∧ 2*(h+v) ≤ b+x+y ∧
      h*v - (g x + g y) = area h w b := by
  let d := 2*(h+w)-b
  let x := d/2
  let y := (d+1)/2
  have eq : area h w b = h*w - (g x + g y) := rfl
  rw [eq]
  have dh : d+2 ≤ 2*h := by unfold d; omega
  have dw : d+2 ≤ 2*w := by unfold d; omega
  have ds : x+y = d := by unfold x y; omega
  have bx : x ≤ y ∧ y ≤ x+1 := by unfold x y; omega
  have bd : 2*(h+w) ≤ b+d := by unfold d; omega
  by_cases fit : (x+1)/2 + (y+1)/2 < h
  · exact ⟨w, x, y, hw, Nat.le_refl _, by omega, by omega, fit, by omega, rfl⟩
  have he : x = h-1 ∧ y = h-1 ∧ 2 ≤ h ∧ h%2 = 0 ∧ h ≤ w := by omega
  have e₁ := g_step (h-2)
  rw [show h-2+1 = h-1 by omega, show h-2+2 = h by omega] at e₁
  have e₂ := g_step (h-1)
  rw [show h-1+1 = h by omega, show (h-1+2)/2 = h/2 by omega] at e₂
  rw [he.1, he.2.1]
  by_cases more : h < w
  · exact ⟨w, h-2, h, hw, Nat.le_refl _, by omega, more, by omega, by omega, by omega⟩
  have weq : w = h := by omega
  rw [weq]
  refine ⟨h-1, h-2, h-2, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [Nat.mul_sub, Nat.mul_one]
  omega

end Cross282

namespace Cross282

/-- Number of nonempty rows and the profile's number of centers. -/
def rows (u v : List Nat) := 1 + u.length + v.length

def mass (w : Nat) (u v : List Nat) :=
  rows u v * w - (missing u + missing v)

/-- Legal peak width and drops, with the external boundary inequality in additive form. -/
def Fits (H W b w : Nat) (u v : List Nat) : Prop :=
  0 < w ∧ w ≤ W ∧ u.sum < w ∧ v.sum < w ∧ rows u v ≤ H ∧
    2*(rows u v + w) ≤ b + saving u + saving v

/-- The numerical capacity. -/
def capacity (H W b : Nat) :=
  if b < 4 then 0 else area (min H ((b-2)/2)) (min W ((b-2)/2)) b

theorem fit_bounds {H W b w : Nat} {u v : List Nat} (fit : Fits H W b w u v) :
    2*rows u v+2 ≤ b ∧ 2*w+2 ≤ b ∧ 4 ≤ b := by
  obtain ⟨hw, _, hu, hv, _, hb⟩ := fit
  have h₁ := saving_bounds u
  have h₂ := saving_bounds v
  unfold rows at *
  omega

theorem profile_upper {H W b w : Nat} {u v : List Nat} (fit : Fits H W b w u v) :
    mass w u v ≤ capacity H W b := by
  obtain ⟨hr, hc, hb⟩ := fit_bounds fit
  obtain ⟨hw, hwW, _, _, hhH, hβ⟩ := fit
  have hh : 0 < rows u v := by unfold rows; omega
  have hG := G_mono (show 2*(rows u v+w)-b ≤ saving u + saving v by omega)
  have hbalance := balance (saving u) (saving v)
  have hu := side_lower u
  have hv := side_lower v
  have hupp : mass w u v ≤ area (rows u v) w b := by
    unfold mass area
    omega
  unfold capacity
  rw [if_neg (by omega)]
  apply Nat.le_trans hupp
  exact area_mono hh hw (by omega) (by omega) (by omega) (by omega)

theorem profile_attains {H W b : Nat} (hH : 0 < H) (hW : 0 < W) (hb : 4 ≤ b) :
    ∃ w u v, Fits H W b w u v ∧ mass w u v = capacity H W b := by
  let h := min H ((b-2)/2)
  let w := min W ((b-2)/2)
  have hr : 0 < h ∧ h ≤ H ∧ 2*h+2 ≤ b := by unfold h; omega
  have hc : 0 < w ∧ w ≤ W ∧ 2*w+2 ≤ b := by unfold w; omega
  obtain ⟨p, x, y, hp, hpw, hx, hy, hl, ht, he⟩ :=
    split_witness h w b hr.1 hc.1 hr.2.2 hc.2.2
  let a := (x+1)/2
  let c := h-1-a
  have ha : x ≤ 2*a := by unfold a; omega
  have hd : y ≤ 2*c := by unfold c a; omega
  obtain ⟨l₁, s₁, r₁, m₁⟩ := side_exact a x ha
  obtain ⟨l₂, s₂, r₂, m₂⟩ := side_exact c y hd
  have hrow : rows (steep a x) (steep c y) = h := by
    unfold rows
    rw [l₁, l₂]
    unfold c a
    omega
  refine ⟨p, steep a x, steep c y, ?_, ?_⟩
  · unfold Fits
    rw [hrow, s₁, s₂, r₁, r₂]
    exact ⟨hp, by omega, hx, hy, hr.2.1, ht⟩
  · unfold mass capacity
    rw [hrow, m₁, m₂, if_neg (by omega)]
    exact he

/-- Exact threshold criterion for nonempty compressed profiles. -/
theorem profile_iff {H W b k : Nat} (hH : 0 < H) (hW : 0 < W) (hk : 0 < k) :
    (∃ w u v, Fits H W b w u v ∧ k ≤ mass w u v) ↔ k ≤ capacity H W b := by
  constructor
  · rintro ⟨_, _, _, hf, hm⟩
    exact Nat.le_trans hm (profile_upper hf)
  · intro hcap
    have hb : 4 ≤ b := by
      by_cases hu : b < 4
      · rw [capacity, if_pos hu] at hcap
        omega
      omega
    obtain ⟨w, u, v, hf, hm⟩ := profile_attains hH hW hb
    exact ⟨w, u, v, hf, by rw [hm]; exact hcap⟩

end Cross282

namespace Cross282

/-- The greatest feasible argument of a decreasing Boolean test on an interval. -/
def bisect (P : Nat → Prop) [DecidablePred P] : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | steps+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi+1)/2
      if P mid then bisect P steps mid hi else bisect P steps lo (mid-1)
    else lo

theorem bisect_spec (P : Nat → Prop) [DecidablePred P]
    (down : ∀ i j, i ≤ j → P j → P i)
    (steps lo hi : Nat) (hl : P lo) (hr : lo ≤ hi) (hs : hi-lo < 2^steps) :
    P (bisect P steps lo hi) ∧ bisect P steps lo hi ≤ hi ∧
      ∀ k, k ≤ hi → P k → k ≤ bisect P steps lo hi := by
  induction steps generalizing lo hi with
  | zero =>
    rw [bisect]
    rw [Nat.pow_zero] at hs
    exact ⟨hl, hr, fun _ _ _ ↦ by omega⟩
  | succ t ih =>
    rw [bisect]
    rw [Nat.pow_succ] at hs
    by_cases test : lo < hi
    · rw [if_pos test]
      let mid := (lo+hi+1)/2
      have hmid : lo < mid ∧ mid ≤ hi := by unfold mid; omega
      have hlower : mid-1-lo < 2^t := by unfold mid; omega
      have hupper : hi-mid < 2^t := by unfold mid; omega
      by_cases hm : P mid
      · simp only [mid] at hm
        simp only [if_pos hm]
        exact ih mid hi hm hmid.2 hupper
      · have hfalse : ¬P ((lo+hi+1)/2) := hm
        simp only [if_neg hfalse]
        obtain ⟨l, u, z⟩ := ih lo (mid-1) hl (by omega) hlower
        refine ⟨l, Nat.le_trans u (by omega), ?_⟩
        intro k _ hk
        apply z k _ hk
        have hlt : ¬mid ≤ k := fun a ↦ hm (down mid k a hk)
        omega
    · rw [if_neg test]
      exact ⟨hl, hr, fun _ _ _ ↦ by omega⟩

/-- The numerical predicate used after reserving k cells for the centers. -/
abbrev can (H W m k : Nat) : Prop := k ≤ m ∧ k ≤ capacity H W (m-k)

theorem can_down {H W : Nat} (hH : 0 < H) (hW : 0 < W) (m : Nat) :
    ∀ i j, i ≤ j → can H W m j → can H W m i := by
  intro i j hij hj
  obtain ⟨hjm, hc⟩ := hj
  refine ⟨by omega, ?_⟩
  by_cases hi : 0 < i
  · obtain ⟨w, u, v, hfit, hmass⟩ := (profile_iff hH hW (by omega : 0 < j)).mpr hc
    apply (profile_iff hH hW hi).mp
    refine ⟨w, u, v, ?_, Nat.le_trans hij hmass⟩
    obtain ⟨a, c, d, e, f, g⟩ := hfit
    exact ⟨a, c, d, e, f, by omega⟩
  · omega

/-- Numerical search, with steps bounded by the bit length of the search interval. -/
def selectCount (H W m : Nat) :=
  let z := min (H*W) m
  bisect (can H W m) (z.log2 + 1) 0 z

theorem select_spec {H W : Nat} (hH : 0 < H) (hW : 0 < W) (m : Nat) :
    can H W m (selectCount H W m) ∧ selectCount H W m ≤ min (H*W) m ∧
      ∀ k, k ≤ min (H*W) m → can H W m k → k ≤ selectCount H W m := by
  let z := min (H*W) m
  apply bisect_spec (can H W m) (can_down hH hW m) (z.log2+1) 0 z
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · exact Nat.zero_le _
  · rw [Nat.sub_zero]
    exact Nat.lt_log2_self

end Cross282

namespace Cross282

/-- Sum of widths of the rows strictly on one side of the peak. -/
def cells : Nat → List Nat → Nat
  | _, [] => 0
  | w, a :: t => (w-a) + cells (w-a) t

/-- Sum of the row unions strictly on one side, including the first empty row. -/
def covered : Nat → List Nat → Nat
  | w, [] => w
  | w, a :: t => max (w-a+2) w + covered (w-a) t

theorem cells_identity (w : Nat) (u : List Nat) (hu : u.sum < w) :
    cells w u + missing u = u.length*w := by
  induction u generalizing w with
  | nil => simp [cells, missing]
  | cons a u ih =>
    rw [List.sum_cons] at hu
    have h := ih (w-a) (by omega)
    have add : u.length*(w-a) + u.length*a = u.length*w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    rw [cells, missing, List.length_cons, Nat.succ_mul u.length w]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem covered_identity (w : Nat) (u : List Nat) (hu : u.sum < w) :
    covered w u + saving u = cells w u + 2*u.length + w := by
  induction u generalizing w with
  | nil => simp [covered, cells, saving]
  | cons a u ih =>
    rw [List.sum_cons] at hu
    have h := ih (w-a) (by omega)
    rw [covered, saving, cells, List.length_cons]
    omega

def centers (w : Nat) (u v : List Nat) := w + cells w u + cells w v

def unionCount (w : Nat) (u v : List Nat) := w + 2 + covered w u + covered w v

theorem center_mass (w : Nat) (u v : List Nat) (hu : u.sum < w) (hv : v.sum < w) :
    centers w u v = mass w u v := by
  have h := cells_identity w u hu
  have k := cells_identity w v hv
  unfold centers mass rows
  rw [Nat.add_mul, Nat.add_mul 1, Nat.one_mul]
  omega

theorem union_formula (w : Nat) (u v : List Nat) (hu : u.sum < w) (hv : v.sum < w) :
    unionCount w u v + saving u + saving v = centers w u v + 2*(rows u v + w) := by
  have h := covered_identity w u hu
  have k := covered_identity w v hv
  unfold centers unionCount rows
  omega

/-- A row description with at least k centers and room to prune to k under budget m. -/
def rowFeasible (H W m k : Nat) : Prop :=
  k = 0 ∨ (k ≤ m ∧ ∃ (w : Nat) (u v : List Nat),
    0 < w ∧ w ≤ W ∧ u.sum < w ∧ v.sum < w ∧ rows u v ≤ H ∧
    k ≤ centers w u v ∧ k + unionCount w u v ≤ m + centers w u v)

theorem numeric_iff_rows {H W : Nat} (hH : 0 < H) (hW : 0 < W) (m k : Nat) :
    can H W m k ↔ rowFeasible H W m k := by
  by_cases hk : k = 0
  · subst k
    simp [can, rowFeasible]
  have kp : 0 < k := by omega
  constructor
  · rintro ⟨km, kc⟩
    obtain ⟨w, u, v, ⟨hw, hwW, hu, hv, hr, hp⟩, hm⟩ :=
      (profile_iff hH hW kp).mpr kc
    have eq := union_formula w u v hu hv
    rw [← center_mass w u v hu hv] at hm
    exact Or.inr ⟨km, w, u, v, hw, hwW, hu, hv, hr, hm, by omega⟩
  · rintro (hzero | ⟨km, w, u, v, hw, hwW, hu, hv, hr, hm, hp⟩)
    · exact False.elim (hk hzero)
    have eq := union_formula w u v hu hv
    rw [center_mass w u v hu hv] at hm
    exact ⟨km, (profile_iff hH hW kp).mp
      ⟨w, u, v, ⟨hw, hwW, hu, hv, hr, by omega⟩, hm⟩⟩

/-- The solver returns the greatest feasible count in the row model, with no span loop. -/
theorem select_rows {H W : Nat} (hH : 0 < H) (hW : 0 < W) (m : Nat) :
    rowFeasible H W m (selectCount H W m) ∧
      ∀ k, rowFeasible H W m k → k ≤ selectCount H W m := by
  obtain ⟨hs, _, hu⟩ := select_spec hH hW m
  refine ⟨(numeric_iff_rows hH hW m _).mp hs, ?_⟩
  intro k hk
  apply hu k _ ((numeric_iff_rows hH hW m k).mpr hk)
  rcases hk with h | ⟨km, w, u, v, _, hwW, hu, hv, hr, hm, _⟩
  · omega
  rw [center_mass w u v hu hv] at hm
  have hvol := Nat.mul_le_mul hr hwW
  unfold mass at hm
  omega

end Cross282
