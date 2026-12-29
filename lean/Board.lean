import Budget
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Union

namespace Cross282
open Finset
abbrev Point := ℕ × ℕ
def box (n r : ℕ) : Finset Point := range n ×ˢ range r
def inside (H W : ℕ) : Finset Point := Icc 1 H ×ˢ Icc 1 W
def cross (p : Point) : Finset Point :=
  {p, (p.1-1,p.2), (p.1+1,p.2), (p.1,p.2-1), (p.1,p.2+1)}
def halo (A : Finset Point) : Finset Point := A.biUnion cross
def full (n r : ℕ) (B : Finset Point) :=
  (inside (n-2) (r-2)).filter (fun p => cross p ⊆ B)
end Cross282
