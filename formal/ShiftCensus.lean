import ShiftCount

/-! Sharp length of a string of exact shifts and the number of
different starts at any width. -/
namespace Shift
open PowerCuts PowerCuts.Strip Ordinary
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
variable {b k r x n e : Nat}

theorem census (hb : 1 < b) (power : 2^(r+1)=b) (pos : 1 ≤ k) (small : e≤1) (n : Nat) :
    ∃ f : Fin (amount k n) → Nat, Function.Injective f ∧
      (∀ i, Coded.Lychrel hb (f i)) ∧
      (∀ x, (0<x ∧ width b x=7+k+2*n+e ∧ repeats b (r+2) x k) ↔ ∃ i, f i=x) := by
  obtain ⟨u,ok,inj,all⟩ := (counts k n).1
  let d := fun i => build k n e (u i)
  have valid (i) : (d i).Valid := doubleValid pos _ _
  refine ⟨fun i => (d i).seed b,?_,fun i => strict hb power (valid i),?_⟩
  · intro i j eq
    exact inj (doubleUnique ((seedInj hb (valid i) (valid j)).mp eq)).1
  · intro x
    constructor
    · rintro ⟨p,w,a⟩
      have covers : ∃ s : Strip, s.Valid ∧ above k s ∧ x=s.seed b := by
        cases k with
        | zero => omega
        | succ k => exact (Shift.exact hb power p).mp a
      obtain ⟨s,v,h,rfl⟩ := covers
      rw [(seedData hb s).2.1] at w
      obtain ⟨t,f,rfl⟩ := recover pos v h small (n:=n) (by omega)
      obtain ⟨i,rfl⟩ := all t f
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      have sz : cost k (u i) ≤ n := ok i
      have info := doubleShape k (2*(n-cost k (u i))+e) (u i)
      refine ⟨(seedData hb (d i)).1,?_,(many hb power (valid i)).mpr info.2.2.1⟩
      rw [(seedData hb (d i)).2.1]
      unfold d build
      rw [info.2.2.2]
      omega

theorem short (hb : 1 < b) (power : 2^(r+1)=b) (p : 0 < x)
    (pos : 1 ≤ k) (u : repeats b (r+2) x k) : 7+k≤width b x := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨s,v,h,rfl⟩ := (Shift.exact hb power p).mp u
    obtain ⟨t,m,rfl⟩ := wrap v h pos
    rw [(seedData hb _).2.1,(doubleShape _ _ _).2.2.2]
    omega

theorem sharp (hb : 1 < b) (power : 2^(r+1)=b) (pos : 1 ≤ k) :
    ∃ x, 0 < x ∧ width b x=7+k ∧ repeats b (r+2) x k ∧
      ¬repeats b (r+2) x (k+1) ∧
      ∀ y, 0 < y → width b y=7+k → repeats b (r+2) y k → y=x := by
  obtain ⟨f,_,_,h⟩ := census hb power pos (e:=0) (by decide) 0
  simp only [Nat.mul_zero,Nat.add_zero] at h
  let i : Fin (amount k 0) := ⟨0,Nat.zero_lt_one⟩
  obtain ⟨p,w,q⟩ := (h _).mpr ⟨i,rfl⟩
  refine ⟨f i,p,w,q,?_,?_⟩
  · intro bad
    have := short hb power p (by omega) bad
    omega
  intro y py wy ry
  obtain ⟨j,rfl⟩ := (h y).mp ⟨py,wy,ry⟩
  have a : j.val<1 := j.isLt
  rw [show j=i by apply Fin.ext; unfold i; simp; omega]

theorem atTwoHundred : amount 1 96 = 109461497917277584513 := by decide +kernel

theorem atOneThousand : amount 1 496 =
    43084145800119225366394156082832394047970534163030441662264951735074528057911796356729164088287223602250 := by
  decide +kernel

#print axioms census
#print axioms sharp
#print axioms atOneThousand
end Shift
