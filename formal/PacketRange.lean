import PacketFactor

/-! Each intermediate input of a shift has the original width. If the
initial digits are not all maximal, the all-maximal value cannot occur
later before the shift either. -/
namespace Packets
open PowerCuts PowerBases Ordinary Shift
set_option maxHeartbeats 2100000
variable {b x y r t d : Nat} {u : List Nat}

theorem spelling (hb : 1<b) (pos : 0<x) :
    ∃ v, Head b v ∧ v.length=width b x ∧ PowerBases.read b v=x := by
  let w := (Coded.digits hb x).reverse
  have h : 0 < Coded.lead w := (EndpointGrowth.standard_form hb x).2 pos
  refine ⟨w.map Fin.val,⟨?_,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact a.isLt
  · revert h
    generalize w=l
    cases l <;> simp [Coded.lead]
  · simp [w,width_eq hb]
  · have z : Coded.value w=x := by
      unfold w Coded.value
      rw [List.reverse_reverse]
      exact (EndpointGrowth.standard_form hb x).1
    have eq (l : Coded.Word b) : asWord hb (l.map Fin.val)=l := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [asWord,List.map_cons,Nat.mod_eq_of_lt a.isLt] at ih ⊢
        rw [ih]
    have valid : allowed b (w.map Fin.val) := by
      intro a ha
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
      exact a.isLt
    rw [← read_word hb valid,eq,z]

theorem sameSpace (hb : 1<b) (p : Head b u)
    (lo : PowerBases.read b u ≤ y) (hi : y < b^u.length) :
    ∃ v, Head b v ∧ v.length=u.length ∧ PowerBases.read b v=y := by
  obtain ⟨v,h,w,z⟩ := spelling hb (Nat.lt_of_lt_of_le (p.range hb).1 lo)
  refine ⟨v,h,?_,z⟩
  have a := width_mono hb lo
  have c := (canonical hb p.valid p.lead).2.1
  have e : width b y ≤ u.length := by
    rw [width_eq hb]
    exact Middle.length_limit hb hi
  omega

theorem spare (hb : 1<b) (p : Head b u) :
    root b u + 1 < b^(u.length+u.length) := by
  have h := (p.range hb).2
  have f := Nat.one_lt_pow (Nat.ne_of_gt p.nonempty) hb
  have x : (1:Int) < (b:Int)^u.length := by rw [← Int.natCast_pow]; omega
  have y : num b u+1 ≤ (b:Int)^u.length := by unfold num;rw [← Int.natCast_pow];omega
  have z := Int.mul_le_mul_of_nonneg_right y (show 0 ≤ (b:Int)^u.length-1 by omega)
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_add, Int.natCast_one, Int.natCast_pow, basic hb p, Int.pow_add]
  rw [Int.mul_sub ((b:Int)^u.length),Int.mul_one] at z
  omega

theorem full (hb : 1<b) (eq : y+1=b^d) (p : 0<d) : rev b y=y := by
  have lead : 0 < (RadixShift.run b d).head?.getD 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    simp [RadixShift.run,List.replicate_succ]
    omega
  have e := (canonical hb (validRun hb d) lead).2.2.2
  rw [RadixShift.symmRun,RadixShift.readRun hb,← eq,Nat.add_sub_cancel] at e
  exact e

theorem belowMax (hb : 1<b) (s : Schedule hb x r) (w : Middle.width hb x=d)
    (init : x+1<b^d) (lt : t≤r) : atTime b x t+1 < b^d := by
  have small (j) (le : j≤r) : atTime b x j < b^d := by
    have a := Middle.within hb (atTime b x j)
    rw [s.widths j le,w] at a
    exact a
  have a := small t lt
  by_cases top : atTime b x t+1=b^d
  · have pd : 0<d := by
      have := Shift.nonempty hb s.pos
      omega
    have step : atTime b x (t+1)=atTime b x t+atTime b x t := by
      change atTime b x t + rev b (atTime b x t)=_
      rw [full hb top pd]
    by_cases z : t=r
    · subst t
      have hit : atTime b x (r+1)=b*x := s.hit
      have div : b ∣ b^d := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pd)
        rw [Nat.pow_succ']
        exact Nat.dvd_mul_right _ _
      have twice := Nat.dvd_add div div
      rw [← top,show atTime b x r+1+(atTime b x r+1)=b*x+2 by omega] at twice
      have lim := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right (Nat.dvd_mul_right b x)).mp twice)
      rw [show b*x=2*x by rw [show b=2 by omega]] at hit
      omega
    have := small (t+1) (by omega)
    omega
  omega

#print axioms belowMax
end Packets
