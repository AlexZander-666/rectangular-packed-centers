import Budget

/-!
A binary arithmetic cost model for the numerical algorithm. The trace is proof
data. A block is straight-line code, and execution reuses the same storage on
each tail jump. No history, proof object, or board is stored by the algorithm.
-/
namespace Cross282.Cost

def bits (x : Nat) := x.log2 + 1
def B (n r : Nat) := bits (n*r + 1)

theorem bits_le {x k : Nat} (hk : 0 < k) (hx : x < 2^k) : bits x ≤ k := by
  by_cases h : x = 0
  · subst x
    exact hk
  · exact (Nat.log2_lt h).mpr hx

/-- Exact characterization of ceil(log₂(2 + n*r)), including powers of two. -/
theorem B_le_iff (n r k : Nat) : B n r ≤ k ↔ 2 + n*r ≤ 2^k := by
  unfold B bits
  have hz : n*r + 1 ≠ 0 := by omega
  have e := Nat.log2_lt (k := k) hz
  omega

inductive Op where
  | copy | add | sub | mul | half | quarter | minimum | lg | lt | le

structure Instr where
  op : Op
  x : Nat
  y : Nat

def Instr.val (i : Instr) : Nat :=
  match i.op with
  | .copy => i.x
  | .add => i.x + i.y
  | .sub => i.x - i.y
  | .mul => i.x * i.y
  | .half => i.x / 2
  | .quarter => i.x / 4
  | .minimum => min i.x i.y
  | .lg => i.x.log2
  | .lt => if i.x < i.y then 1 else 0
  | .le => if i.x ≤ i.y then 1 else 0

def Instr.width (i : Instr) := max (bits i.x) (max (bits i.y) (bits i.val))

/-- Charges in bit units. A copy includes binary I/O. A multiplication
allows w shifted additions on 2w bits, lg allows a scan with a binary
counter. The other operations are a fixed number of linear scans, including
branching and addressing a fixed register. This is an arithmetic cost model,
not an assertion about the running time of Lean's runtime or Python. -/
def Instr.time (i : Instr) :=
  match i.op with
  | .mul | .lg => 64 * i.width ^ 2
  | _ => 64 * i.width

/-- Reserve input, output and scratch slots, including a double-width
accumulator and shift register. Summing even non-overlapping reservations
within a block permits all temporaries to be retained until its tail jump. -/
def Instr.work (i : Instr) := 16 * i.width

abbrev Block := List Instr

def ticks : Block → Nat
  | [] => 0
  | i :: f => i.time + ticks f

def slots : Block → Nat
  | [] => 0
  | i :: f => i.work + slots f

def time : List Block → Nat
  | [] => 0
  | f :: fs => ticks f + time fs

def space : List Block → Nat
  | [] => 0
  | f :: fs => max (slots f) (space fs)

def limit (a : Nat) := (8*a)^2
def Fits (a : Nat) (i : Instr) :=
  i.x ≤ limit a ∧ i.y ≤ limit a ∧ i.val ≤ limit a
def Safe (a : Nat) (f : Block) := ∀ i ∈ f, Fits a i
def Small (a : Nat) (f : Block) := f.length ≤ 64 ∧ Safe a f

private theorem lim_le {a : Nat} (ha : 1 ≤ a) : 8*a ≤ limit a := by
  rw [limit, Nat.pow_two]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem width_le {a : Nat} (i : Instr) (h : Fits a i) : i.width ≤ 8 * bits a := by
  have hp : 0 < bits a := by unfold bits; omega
  have ht : a < 2 ^ bits a := Nat.lt_log2_self
  have ht' : 8*a < 2^(3+bits a) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 8)
  have hlim : limit a < 2^(8*bits a) := by
    have hs := Nat.pow_lt_pow_left ht' (by decide : 2 ≠ 0)
    rw [← Nat.pow_mul] at hs
    exact Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega))
  have aux : ∀ x, x ≤ limit a → bits x ≤ 8*bits a :=
    fun _ hx => bits_le (by omega) (Nat.lt_of_le_of_lt hx hlim)
  exact Nat.max_le.mpr ⟨aux _ h.1, Nat.max_le.mpr ⟨aux _ h.2.1, aux _ h.2.2⟩⟩

private theorem instr_time {a : Nat} (i : Instr) (h : Fits a i) :
    i.time ≤ 4096 * bits a ^ 2 := by
  have hw := width_le i h
  have hp : 1 ≤ bits a := by unfold bits; omega
  have hs := Nat.pow_le_pow_left hw 2
  rw [Nat.mul_pow] at hs
  have hu : bits a ≤ bits a ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ hp
  unfold Instr.time
  split <;> omega

private theorem block_cost {a : Nat} (f : Block) (h : Safe a f) :
    ticks f ≤ f.length * (4096 * bits a ^ 2) ∧
    slots f ≤ f.length * (128 * bits a) := by
  induction f with
  | nil => simp [ticks, slots]
  | cons i f ih =>
    obtain ⟨hi,hf⟩ := List.forall_mem_cons.mp h
    obtain ⟨ht,hs⟩ := ih hf
    have ht' := instr_time i hi
    have hs' := width_le i hi
    simp only [ticks, slots, Instr.work, List.length_cons, Nat.succ_mul f.length]
    omega

theorem trace_cost {a : Nat} (fs : List Block) (h : ∀ f ∈ fs, Small a f) :
    time fs ≤ fs.length * (262144 * bits a ^ 2) ∧ space fs ≤ 8192 * bits a := by
  induction fs with
  | nil => simp [time, space]
  | cons f fs ih =>
    obtain ⟨⟨hl,hf⟩,hr⟩ := List.forall_mem_cons.mp h
    obtain ⟨ht,hs⟩ := ih hr
    obtain ⟨ht',hs'⟩ := block_cost f hf
    have h₁ := Nat.le_trans ht' (Nat.mul_le_mul_right _ hl)
    have h₂ := Nat.le_trans hs' (Nat.mul_le_mul_right _ hl)
    simp only [time, space, List.length_cons, Nat.succ_mul fs.length, Nat.max_le]
    omega

/-- Straight-line computation returns the last value together with the
instructions used to compute it. Intermediate values are read by projection
from earlier instructions. The two subtractions match solve.py. -/
def lossCode (t : Nat) : Nat × Block :=
  let u := Instr.mk .add t 1
  let v := Instr.mk .mul u.val u.val
  let z := Instr.mk .quarter v.val 4
  (z.val, [u,v,z])

theorem loss_value (t : Nat) : (lossCode t).1 = g t := (g_square t).symm

private theorem loss_safe {t a : Nat} (ha : 1 ≤ a) (ht : t ≤ 4*a) :
    Safe a (lossCode t).2 ∧ (lossCode t).1 ≤ limit a := by
  have h := lim_le ha
  have hmul : (t+1)*(t+1) ≤ limit a := by
    rw [limit, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  simp [Safe, Fits, lossCode, Instr.val]
  omega

def areaCode (h w b : Nat) : Nat × Block :=
  let s := Instr.mk .add h w
  let t := Instr.mk .mul 2 s.val
  let d := Instr.mk .sub t.val b
  let p := Instr.mk .mul h w
  let l := Instr.mk .half d.val 2
  let u := Instr.mk .add d.val 1
  let r := Instr.mk .half u.val 2
  let x := lossCode l.val
  let y := lossCode r.val
  let v := Instr.mk .sub p.val x.1
  let z := Instr.mk .sub v.val y.1
  (z.val, [s,t,d,p,l,u,r] ++ x.2 ++ y.2 ++ [v,z])

theorem area_value (h w b : Nat) : (areaCode h w b).1 = area h w b := by
  simp only [areaCode, Instr.val, loss_value, Nat.sub_sub]
  rfl

private theorem area_safe {a h w b : Nat} (ha : 1 ≤ a) (hh : h ≤ a) (hw : w ≤ a)
    (hb : b ≤ a) : Safe a (areaCode h w b).2 ∧ (areaCode h w b).1 ≤ limit a := by
  have ht := lim_le ha
  have hp : h*w ≤ limit a := by
    rw [limit, Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  let d := 2*(h+w)-b
  obtain ⟨hx,hx'⟩ := loss_safe (t := d/2) ha (by unfold d; omega)
  obtain ⟨hy,hy'⟩ := loss_safe (t := (d+1)/2) ha (by unfold d; omega)
  simp only [areaCode, Instr.val, Safe, List.forall_mem_append]
  refine ⟨⟨⟨⟨?_,hx⟩,hy⟩,?_⟩,?_⟩
  · simp [Fits, Instr.val]
    omega
  · simp [Fits, Instr.val]
    unfold d at hx' hy'
    omega
  · omega

def capCode (H W b : Nat) : Nat × Block :=
  let c := Instr.mk .lt b 4
  if c.val = 1 then (0,[c]) else
    let u := Instr.mk .sub b 2
    let l := Instr.mk .half u.val 2
    let h := Instr.mk .minimum H l.val
    let w := Instr.mk .minimum W l.val
    let z := areaCode h.val w.val b
    (z.1, [c,u,l,h,w] ++ z.2)

theorem cap_value (H W b : Nat) : (capCode H W b).1 = capacity H W b := by
  by_cases hb : b < 4 <;> simp [capCode, Instr.val, hb, capacity, area_value]

private theorem cap_safe {H W b a : Nat} (ha : 1 ≤ a) (hH : H ≤ a) (hW : W ≤ a)
    (hb : b ≤ a) : Safe a (capCode H W b).2 ∧
    (capCode H W b).1 ≤ limit a ∧ (capCode H W b).2.length ≤ 20 := by
  have ht := lim_le ha
  by_cases h : b < 4
  · simp [capCode, Safe, Fits, Instr.val, h]
    omega
  · obtain ⟨hs,hv⟩ := area_safe (h := min H ((b-2)/2)) (w := min W ((b-2)/2))
      ha (by omega) (by omega) hb
    simp only [capCode, Instr.val, if_neg h, Nat.zero_ne_one, if_false, Safe,
      List.forall_mem_append]
    refine ⟨⟨?_,hs⟩,hv,?_⟩
    · simp [Fits, Instr.val, h]
      omega
    · simp [areaCode, lossCode]

def testCode (H W m k : Nat) : Nat × Block :=
  let le := Instr.mk .le k m
  let b := Instr.mk .sub m k
  let c := capCode H W b.val
  let ok := Instr.mk .le k c.1
  let ans := Instr.mk .minimum le.val ok.val
  (ans.val, [le,b] ++ c.2 ++ [ok,ans])

theorem test_value (H W m k : Nat) : (testCode H W m k).1 = 1 ↔ can H W m k := by
  simp only [testCode, Instr.val, cap_value, can]
  split <;> split <;> omega

private theorem test_safe {H W m k a : Nat} (ha : 1 ≤ a) (hH : H ≤ a) (hW : W ≤ a)
    (hm : m ≤ a) (hk : k ≤ a) : Safe a (testCode H W m k).2 ∧
    (testCode H W m k).2.length ≤ 24 := by
  have ht := lim_le ha
  obtain ⟨hc,hv,hl⟩ := cap_safe (b := m-k) ha hH hW (by omega)
  simp only [testCode, Instr.val, Safe, List.forall_mem_append, List.length_append,
    List.length_cons, List.length_nil]
  refine ⟨⟨⟨?_,hc⟩,?_⟩, by omega⟩
  · simp [Fits, Instr.val]
    split <;> omega
  · simp [Fits, Instr.val]
    by_cases hx : k ≤ m <;> by_cases hy : k ≤ (capCode H W (m-k)).1 <;> simp [hx,hy] <;> omega

structure Next where
  lo : Nat
  hi : Nat
  code : Block

/-- For uniform charging we also form mid-1 on the successful branch. -/
def advance (H W m lo hi : Nat) : Next :=
  let s := Instr.mk .add lo hi
  let u := Instr.mk .add s.val 1
  let k := Instr.mk .half u.val 2
  let t := testCode H W m k.val
  let v := Instr.mk .sub k.val 1
  let f := [s,u,k] ++ t.2 ++ [v]
  if t.1 = 1 then ⟨k.val,hi,f⟩ else ⟨lo,v.val,f⟩

private theorem advance_spec {H W m lo hi a : Nat} (ha : 1 ≤ a)
    (hH : H ≤ a) (hW : W ≤ a) (hm : m ≤ a) (h : lo < hi) (hh : hi ≤ a) :
    let u := advance H W m lo hi
    u.lo ≤ u.hi ∧ u.hi ≤ hi ∧ u.hi-u.lo ≤ (hi-lo)/2 ∧ Safe a u.code ∧
    u.code.length ≤ 28 := by
  have ht := lim_le ha
  let k := (lo+hi+1)/2
  have hk : lo < k ∧ k ≤ hi := by unfold k; omega
  obtain ⟨hs,hl⟩ := test_safe (k := k) ha hH hW hm (by omega)
  unfold k at hs hl
  simp only [advance, Instr.val]
  by_cases htest : (testCode H W m ((lo+hi+1)/2)).1 = 1 <;> simp only [htest, if_true, if_false, Safe, List.forall_mem_append, List.length_append,
    List.length_cons, List.length_nil] <;>
    refine ⟨by omega, by omega, by omega, ⟨⟨?_,hs⟩,?_⟩, by omega⟩ <;>
    simp [Fits, Instr.val] <;> omega

/-- Each block includes a copy of every live loop register, the tests and
the fuel decrement. Surplus tests at termination only increase the charge. -/
def control (H W m t lo hi : Nat) : Block :=
  [⟨.copy,H,0⟩,⟨.copy,W,0⟩,⟨.copy,m,0⟩,⟨.copy,t,0⟩,⟨.copy,lo,0⟩,⟨.copy,hi,0⟩,
   ⟨.lt,t,1⟩,⟨.lt,lo,hi⟩,⟨.sub,t,1⟩]

private theorem control_safe {H W m t lo hi a : Nat} (ha : 1 ≤ a)
    (hH : H ≤ a) (hW : W ≤ a) (hm : m ≤ a) (ht : t ≤ a)
    (hl : lo ≤ hi) (hh : hi ≤ a) : Safe a (control H W m t lo hi) := by
  have hb := lim_le ha
  simp [control, Safe, Fits, Instr.val]
  split <;> split <;> omega

structure Run where
  answer : Nat
  rounds : Nat
  trace : List Block

def Run.push (z : Run) (f : Block) : Run := ⟨z.answer, z.rounds + 1, f :: z.trace⟩

def search (H W m : Nat) : Nat → Nat → Nat → Run
  | 0, lo, hi => ⟨lo, 0, [control H W m 0 lo hi]⟩
  | t+1, lo, hi =>
    let f := control H W m (t+1) lo hi
    if lo < hi then
      let u := advance H W m lo hi
      (search H W m t u.lo u.hi).push (f ++ u.code)
    else ⟨lo,0,[f]⟩

theorem search_value (H W m t lo hi : Nat) :
    (search H W m t lo hi).answer = bisect (can H W m) t lo hi := by
  induction t generalizing lo hi with
  | zero => rfl
  | succ t ih =>
    by_cases h : lo < hi
    · simp only [search, bisect, if_pos h, Run.push, ih, advance, Instr.val, test_value]
      split <;> rfl
    · simp [search, bisect, h]

private theorem search_safe {H W m t lo hi a : Nat} (ha : 1 ≤ a)
    (hH : H ≤ a) (hW : W ≤ a) (hm : m ≤ a) (ht : t ≤ a)
    (hl : lo ≤ hi) (hh : hi ≤ a) :
    let z := search H W m t lo hi
    z.answer ≤ hi ∧ z.rounds ≤ t ∧ z.trace.length = z.rounds+1 ∧
    (∀ f ∈ z.trace, Small a f) := by
  induction t generalizing lo hi with
  | zero =>
    have hc := control_safe ha hH hW hm ht hl hh
    simp only [search, List.length_cons, List.length_nil, List.forall_mem_cons]
    exact ⟨hl, Nat.le_refl _, True.intro, ⟨by simp [control], hc⟩, List.forall_mem_nil _⟩
  | succ t ih =>
    have hc := control_safe ha hH hW hm ht hl hh
    by_cases h : lo < hi
    · let u := advance H W m lo hi
      obtain ⟨hu,h',_,hs,hlen⟩ := advance_spec ha hH hW hm h hh
      obtain ⟨ha',hr,he,hf⟩ := ih (lo := u.lo) (hi := u.hi) (by omega) hu
        (Nat.le_trans h' hh)
      simp only [search, if_pos h, Run.push, List.length_cons, List.forall_mem_cons]
      refine ⟨Nat.le_trans ha' h', Nat.succ_le_succ hr, congrArg Nat.succ he, ⟨?_,?_⟩,hf⟩
      · rw [List.length_append]
        change 9 + _ ≤ 64
        omega
      · exact List.forall_mem_append.mpr ⟨hc,hs⟩
    · simp only [search, if_neg h, List.length_cons, List.length_nil, List.forall_mem_cons]
      exact ⟨hl,Nat.zero_le _,True.intro,⟨by simp [control],hc⟩,List.forall_mem_nil _⟩

structure Setup where
  height : Nat
  width : Nat
  upper : Nat
  fuel : Nat
  code : Block

def prepare (n r m : Nat) : Setup :=
  let h := Instr.mk .sub n 2
  let w := Instr.mk .sub r 2
  let p := Instr.mk .mul h.val w.val
  let z := Instr.mk .minimum p.val m
  let lg := Instr.mk .lg z.val 0
  let t := Instr.mk .add lg.val 1
  ⟨h.val,w.val,z.val,t.val,[h,w,p,z,lg,t]⟩

def input (n r m : Nat) : Block :=
  [⟨.copy,n,0⟩,⟨.copy,r,0⟩,⟨.copy,m,0⟩,⟨.mul,n,r⟩,⟨.le,m,n*r⟩,
   ⟨.lt,n,1⟩,⟨.lt,r,1⟩,⟨.minimum,n,r⟩,⟨.lt,min n r,3⟩]

def output (x : Nat) : Block := [⟨.copy,x,0⟩]

def run (n r m : Nat) : Run :=
  if min n r < 3 then ⟨0,0,[input n r m,output 0]⟩ else
    let s := prepare n r m
    let z := search s.height s.width m s.fuel 0 s.upper
    ⟨z.answer,z.rounds,(input n r m ++ s.code) :: (z.trace ++ [output z.answer])⟩

theorem run_value (n r m : Nat) : (run n r m).answer =
    if min n r < 3 then 0 else selectCount (n-2) (r-2) m := by
  by_cases h : min n r < 3 <;> simp [run, h, prepare, Instr.val, search_value, selectCount]

private theorem output_safe {x a : Nat} (ha : 1 ≤ a) (hx : x ≤ a) :
    Small a (output x) := by
  have hu := lim_le ha
  simp [Small, output, Safe, Fits, Instr.val]
  omega

private theorem input_safe {n r m : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m ≤ n*r) :
    Small (n*r+1) (input n r m) := by
  have hu := lim_le (by omega : 1 ≤ n*r+1)
  have hn' := Nat.le_mul_of_pos_right n hr
  have hr' := Nat.le_mul_of_pos_left r hn
  have hn0 : ¬n < 1 := by omega
  have hr0 : ¬r < 1 := by omega
  simp [Small, input, Safe, Fits, Instr.val, hn0, hr0, hm]
  split <;> omega

private theorem prepare_safe {n r m : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m ≤ n*r) :
    Safe (n*r+1) (prepare n r m).code := by
  have hu := lim_le (by omega : 1 ≤ n*r+1)
  have hn' := Nat.le_mul_of_pos_right n hr
  have hr' := Nat.le_mul_of_pos_left r hn
  have hp : (n-2)*(r-2) ≤ n*r := Nat.mul_le_mul (by omega) (by omega)
  have ht := Nat.log2_le_self (min ((n-2)*(r-2)) m)
  simp [prepare, Safe, Fits, Instr.val]
  omega

def upper (n r m : Nat) := min ((n-2)*(r-2)) m

/-- The loop does not enter when the initial interval is a singleton. -/
theorem no_rounds {n r m : Nat} (h : upper n r m = 0) : (run n r m).rounds = 0 := by
  unfold upper at h
  by_cases hs : min n r < 3 <;> simp [run, hs, prepare, Instr.val, h, search]

theorem run_safe {n r m : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m ≤ n*r) :
    let z := run n r m
    z.answer ≤ n*r ∧ z.rounds ≤ bits (upper n r m) ∧
    z.trace.length ≤ z.rounds + 3 ∧ (∀ f ∈ z.trace, Small (n*r+1) f) := by
  have ha : 1 ≤ n*r + 1 := by omega
  have hi := input_safe hn hr hm
  by_cases hs : min n r < 3
  · simp only [run, if_pos hs, List.length_cons, List.length_nil, List.forall_mem_cons]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by omega, hi, output_safe ha (Nat.zero_le _),
      List.forall_mem_nil _⟩
  · have hn' := Nat.le_mul_of_pos_right n hr
    have hr' := Nat.le_mul_of_pos_left r hn
    have hu : upper n r m ≤ n*r := by unfold upper; omega
    have ht : bits (upper n r m) ≤ n*r + 1 :=
      Nat.succ_le_succ (Nat.le_trans (Nat.log2_le_self _) hu)
    let s := prepare n r m
    obtain ⟨hv,hb,he,hf⟩ := search_safe (H := n-2) (W := r-2) (m := m) (lo := 0)
      (hi := upper n r m) ha (by omega) (by omega) (by omega) ht (Nat.zero_le _)
      (by omega)
    simp only [run, if_neg hs, List.length_cons, List.forall_mem_cons, List.length_append,
      List.length_nil, List.forall_mem_append]
    refine ⟨Nat.le_trans hv hu, hb, ?_, ⟨?_,?_⟩, hf, output_safe ha ?_,
      List.forall_mem_nil _⟩
    · rw [show (search s.height s.width m s.fuel 0 s.upper).trace.length =
          (search s.height s.width m s.fuel 0 s.upper).rounds + 1 from he]
      exact Nat.le_refl _
    · simp [input, prepare]
    · exact List.forall_mem_append.mpr ⟨hi.2,prepare_safe hn hr hm⟩
    · exact Nat.le_trans hv (by omega)

theorem bit_bound {n r m : Nat} (hn : 1 ≤ n) (hr : 1 ≤ r) (hm : m ≤ n*r) :
    let z := run n r m
    z.answer = (if min n r < 3 then 0 else selectCount (n-2) (r-2) m) ∧
    bits z.answer ≤ B n r ∧ z.rounds ≤ B n r ∧
    (∀ f ∈ z.trace, ∀ i ∈ f, i.width ≤ 8 * B n r) ∧
    time z.trace ≤ 1048576 * (B n r)^3 ∧ space z.trace ≤ 8192 * B n r := by
  obtain ⟨hv,hb,he,hf⟩ := run_safe hn hr hm
  have hB : 1 ≤ B n r := by unfold B bits; omega
  have hpow : n*r+1 < 2^B n r := Nat.lt_log2_self
  have hupper : upper n r m ≤ n*r := by unfold upper; omega
  have hrnd : (run n r m).rounds ≤ B n r := Nat.le_trans hb (bits_le hB (by omega))
  obtain ⟨ht,hs⟩ := trace_cost _ hf
  refine ⟨run_value n r m, bits_le hB (by omega),hrnd,
    fun f h i hi => width_le i ((hf f h).2 i hi), ?_,hs⟩
  have hl : (run n r m).trace.length ≤ 4 * B n r := by omega
  apply Nat.le_trans ht
  apply Nat.le_trans (Nat.mul_le_mul_right _ hl)
  change 4 * B n r * (262144 * B n r ^ 2) ≤ 1048576 * B n r ^ 3
  rw [Nat.pow_succ (B n r) 2, Nat.mul_comm (B n r ^ 2) (B n r),
    Nat.mul_mul_mul_comm 4 (B n r) 262144 (B n r ^ 2)]
  exact Nat.le_refl _

/-- Operational semantics of the unmetered while loop in §7. Its indices
are lo, hi, result and number of body evaluations. In particular only
equal endpoints allow stopping, and there is no fuel test or k ≤ m test. -/
inductive Loop (H W m : Nat) : Nat → Nat → Nat → Nat → Prop
  | done (lo : Nat) : Loop H W m lo lo lo 0
  | yes {lo hi x c : Nat} (h : lo < hi)
      (ok : (lo+hi+1)/2 ≤ capacity H W (m - (lo+hi+1)/2))
      (rest : Loop H W m ((lo+hi+1)/2) hi x c) : Loop H W m lo hi x (c+1)
  | no {lo hi x c : Nat} (h : lo < hi)
      (bad : ¬ (lo+hi+1)/2 ≤ capacity H W (m - (lo+hi+1)/2))
      (rest : Loop H W m lo ((lo+hi+1)/2-1) x c) : Loop H W m lo hi x (c+1)

theorem search_loop {H W m t lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ m)
    (hf : hi-lo < 2^t) :
    Loop H W m lo hi (search H W m t lo hi).answer (search H W m t lo hi).rounds := by
  induction t generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at hf
    obtain rfl : lo = hi := by omega
    exact .done _
  | succ t ih =>
    by_cases h : lo < hi
    · rw [Nat.pow_succ] at hf
      let k := (lo+hi+1)/2
      have hk : lo < k ∧ k ≤ hi := by unfold k; omega
      by_cases ht : k ≤ capacity H W (m-k)
      · have hc : can H W m ((lo+hi+1)/2) := ⟨Nat.le_trans hk.2 hh,ht⟩
        simp only [search, if_pos h, Run.push, advance, Instr.val, test_value, if_pos hc]
        exact .yes h ht (ih hk.2 hh (by omega))
      · have hc : ¬can H W m ((lo+hi+1)/2) := fun e => ht e.2
        simp only [search, if_pos h, Run.push, advance, Instr.val, test_value, if_neg hc]
        exact .no h ht (ih (by omega) (by omega) (by omega))
    · obtain rfl : lo = hi := by omega
      simp only [search, if_neg h]
      exact .done _

theorem run_loop {n r m : Nat} (h : 3 ≤ min n r) :
    Loop (n-2) (r-2) m 0 (upper n r m) (run n r m).answer (run n r m).rounds := by
  simp only [run, if_neg (Nat.not_lt.mpr h)]
  exact search_loop (t := bits (upper n r m)) (Nat.zero_le _) (by unfold upper; omega)
    (by rw [Nat.sub_zero]; exact Nat.lt_log2_self)

end Cross282.Cost
