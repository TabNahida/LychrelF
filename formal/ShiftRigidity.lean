import ShiftPrefix

/-! Rigidity of the base and the two delays. A third shift rules
out the unequal-delay alternative altogether. -/
namespace Shift
open Middle PowerRoots
set_option maxHeartbeats 2800000
variable {b x p q r : Nat} {hb : 1 < b}

theorem samePower (l : 2^p≤b) (u : b<2^(p+1)) (a : 2^q≤b) (d : b<2^(q+1)) :
    p=q := by
  have x := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt l d)
  have y := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt a u)
  omega

theorem another (s : Schedule hb x p) (t : Schedule hb (b*x) q)
    (zero : low hb x 0=0) : p=q ∧ 2^p=b := by
  have a := bounds s zero
  have d := bounds t (zeroLast hb s.pos)
  have e := samePower a.1 a.2 d.1 d.2
  subst q
  exact ⟨rfl,equalDelay s t⟩

theorem maxEnd (s : Schedule hb x p) (t : Schedule hb (b*x) q)
    (mx : low hb x 0=b-1) (head : high hb x 1=0) :
    p=0 ∧ b+1=2^(q+1) := by
  have a := (firstPair s).1
  rw [mx,show 1+(b-1)=b by omega] at a
  have p0 : p=0 := by
    by_cases h : p=0
    · exact h
    have g := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (show 0<p by omega)
    rw [Nat.pow_zero] at g
    have := Nat.mul_le_mul_right b g
    omega
  have lim := bounds t (zeroLast hb s.pos)
  have av := history t (j:=1) (by rw [widthTimes hb s.pos]; have := nonempty hb s.pos; omega)
    (Nat.le_refl q)
  rw [highMore hb s.pos,lowMore hb s.pos 0,head,mx,Nat.zero_add] at av
  have f := firstPair t
  rw [zeroLast hb s.pos,Nat.add_zero,Nat.mul_one] at f
  have v := av.top f.2.2.1 rfl lim.1
  have e := (shiftedCol s t).1
  rw [Nat.pow_succ]
  omega

theorem noOne (s : Schedule hb x p) (t : Schedule hb (b*x) q)
    (unit : low hb x 0=1) (head : high hb x 1=1) (endB : pair hb (atTime b x p) 1=b) :
    False := by
  have len := atLeastTwo s t
  have px := firstPair s
  rw [unit] at px
  have py := firstPair t
  rw [zeroLast hb s.pos,Nat.add_zero,Nat.mul_one] at py
  have lim := bounds t (zeroLast hb s.pos)
  have size : q=p+1 := by
    apply samePower lim.1 lim.2 <;> simp only [Nat.pow_succ] <;> omega
  have q2 : 2^q=2*(2^p) := by rw [size,Nat.pow_succ,Nat.mul_comm]
  have ny := history t (j:=1) (by rw [widthTimes hb s.pos]; omega) (Nat.le_refl q)
  rw [highMore hb s.pos,lowMore hb s.pos 0,head,unit] at ny
  have c := shiftedCol s t
  have f := ny.topTwo rfl c.1 py.2.2.1 lim.1 (by omega) py.1
  have u : code (up hb x 1) p=1 := by omega
  have v := history s len (Nat.le_refl p)
  have oc := v.one px.2.2.1 u endB
  have vl := v.bounds
  have vt := v.total
  rw [head,endB,u,oc,px.2.2.1,Nat.add_zero,Nat.mul_add (2^p),Nat.mul_one] at vt
  have g : 2<width hb (b*x) := by rw [widthTimes hb s.pos]; omega
  have k := lastColumn t g
  rw [lowMore hb t.pos 1,lowMore hb s.pos 0,unit,show up hb (b*x) 2 q=1 by omega,c.2.1] at k
  unfold Col at k
  have be : pair hb (atTime b (b*x) q) 2=b := by omega
  have w := history t g (Nat.le_refl q)
  have wc := w.one f.2.2 f.2.1 be
  have wl := w.bounds
  have wt := w.total
  rw [highMore hb s.pos,show high hb x 2=0 by omega,lowMore hb s.pos 1,
    Nat.zero_add,wc,be,f.2.1,f.2.2,Nat.add_zero,q2,Nat.mul_assoc] at wt
  omega

theorem rigidity (hb : 1 < b) (pos : 0 < x)
    (a : Ordinary.orbit b x (p+1)=b*x)
    (c : Ordinary.orbit b (b*x) (q+1)=b*(b*x)) :
    (p=q ∧ 2^p=b ∧ Coded.Lychrel hb x) ∨
    (p=0 ∧ b+1=2^(q+1)) := by
  have s := schedule hb pos a
  have t := schedule hb (Nat.mul_pos (by omega) pos) c
  rcases choices s t with h|⟨m,h⟩|⟨u,h,e⟩
  · obtain ⟨rfl,_⟩ := another s t h
    exact Or.inl ⟨rfl,detect hb pos a c⟩
  · exact Or.inr (maxEnd s t m h)
  · exact False.elim (noOne s t u h e)

theorem three (hb : 1 < b) (pos : 0 < x)
    (a : Ordinary.orbit b x (p+1)=b*x)
    (c : Ordinary.orbit b (b*x) (q+1)=b*(b*x))
    (d : Ordinary.orbit b (b*(b*x)) (r+1)=b*(b*(b*x))) :
    p=q ∧ q=r ∧ 2^p=b ∧ Coded.Lychrel hb x := by
  have h := Nat.mul_pos (show 0<b by omega) pos
  obtain ⟨eq,t⟩ := another (schedule hb h c) (schedule hb (Nat.mul_pos (by omega) h) d)
    (zeroLast hb pos)
  rcases rigidity hb pos a c with ⟨l,m,e⟩|⟨_,u⟩
  · exact ⟨l,eq,m,e⟩
  · rw [Nat.pow_succ,t] at u; omega

#print axioms rigidity
#print axioms three
end Shift
