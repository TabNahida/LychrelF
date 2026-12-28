import UniformPhase

/-! Removing a single exceptional phase still leaves too many points
unless the doubling factor a is four. -/
namespace Cadence.Uniform
set_option maxHeartbeats 4000000
variable {a g d l j t q : Nat} {m : Int} {F : Flow a g d m}

theorem Grid.rest {z : Nat → Int} (G : Grid m q q z) (two : 2<q) :
    ∃ i k, 0<i ∧ i<q ∧ 0<k ∧ k<q ∧ ((q:Int)-2)*m ≤ (q:Int)*(z i-z k) := by
  obtain ⟨i,k,hi,hk,e⟩ := range (fun i => Grid.index m q z (i+1))
    (show 0<q-1 by omega) (by
      intro u v hu hv h
      exact Nat.succ.inj (G.inject _ _ (by omega : u+1<q) (by omega : v+1<q) h))
  refine ⟨i+1,k+1,by omega,by omega,by omega,by omega,?_⟩
  rw [←G.values,Int.mul_comm _ m]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt G.modulus)
  rw [Int.natCast_sub (by omega),Int.natCast_one] at e
  omega

namespace Rail
variable (v : Rail F)

include v in
theorem onlyFour (s : Split F l j t q q) (good : F.Good j) (prior : v.Repeats j t) :
    a=4 := by
  have eq := (v.firstLayer s good prior).1
  have two := v.atLeast s
  have dep : j<d := by have := s.depth; have := s.active; omega
  obtain ⟨u,h⟩ := v.meet s good prior 0
  let r := 0+t*u
  have G := v.phases s prior r
  have zero : v.gamma j (r+t*0)=m := by
    rw [Nat.mul_zero,Nat.add_zero]; exact (v.edge dep h).1
  have ok (w : Nat) (hw : 0<w) (wq : w<q) : v.normal j (r+t*w) := by
    apply Classical.byContradiction
    intro bad
    exact G.apart _ _ hw wq (Cong.of_eq ((v.edge dep bad).1.trans zero.symm))
  obtain ⟨i,k,pi,iq,pk,kq,gap⟩ := G.rest two
  have h := v.inside dep good prior r i k (ok i pi iq) (ok k pk kq)
  by_cases small : a≤4
  · have := F.large; omega
  have pm := F.pos
  have even := v.even
  have hb := Int.mul_le_mul_of_nonneg_left h (show 0≤(q:Int) by omega)
  have ga := Int.mul_le_mul_of_nonneg_left gap (show 0≤2*(a:Int) by omega)
  have t1 := Int.mul_le_mul_of_nonneg_left
    (show (5:Int)≤a by omega) (Int.mul_nonneg
      (show 0≤(q:Int)-2 by omega) (Int.le_of_lt pm))
  have t2 := Int.mul_le_mul_of_nonneg_right (show (5:Int)≤q by omega) (Int.le_of_lt pm)
  exfalso
  grind

end Rail
end Cadence.Uniform
