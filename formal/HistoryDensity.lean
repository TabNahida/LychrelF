import HistoryMass

/-! Allow every split of the fixed pair sums in the 134-digit word,
independently of the two arbitrary gaps. -/
namespace HistoryDensity
open Coded RunCertificate Ordinary History CenterParents CenterTransfer HistoryFree HistoryMass
set_option maxHeartbeats 580000
variable {a b m w z x y r u v d : Nat}

theorem formula (cap : w+m+w ≤ 2^d) (ha : a<10^w) (hb : b<10^w) (hz : z<10^m) :
    key 10 d (w+m+w) (fill 10 w a b m z) =
    (a+fixedReverse 10 d w b)*10^(w+m)+key 10 d m z*10^w+(b+fixedReverse 10 d w a) := by
  have h : 1<10 := by decide
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width h w a ha
  obtain ⟨B,lB,vB⟩ := EndpointGrowth.fixed_width h w b hb
  obtain ⟨U,lU,vU⟩ := EndpointGrowth.fixed_width h m z hz
  let p : Pair 10 := ⟨A,B⟩
  have len : p.l.length=p.r.length := lA.trans lB.symm
  have val : value (p.wrap U) = fill 10 w a b m z := by
    rw [val_wrap _ _ len]
    simp only [p,fill,vA,lA,vB,vU,lU]
  have eq : (p.wrap U).length=w+m+w := by simp [Pair.wrap,p,lA,lB,lU,Nat.add_assoc]
  have k : key 10 d (w+m+w) (value (p.wrap U)) = mirrorSum (p.wrap U) := by
    rw [key,fixed_correct h cap _ eq,mirrorSum]
  rw [← val,k,sum_wrap _ _ len,key,← vA,← vB,← vU,
    fixed_correct h (show w ≤ 2^d by omega) A lA,
    fixed_correct h (show w ≤ 2^d by omega) B lB,
    fixed_correct h (show m ≤ 2^d by omega) U lU]
  simp only [p,lA,lU,mirrorSum,Nat.pow_add,Nat.mul_assoc,Nat.add_assoc]

def left (x : Nat) := x/10^112
def right (x : Nat) := x%10^22
def mid (x : Nat) := center 22 90 x
def stretch (r x u v : Nat) :=
  fill 10 22 (left x) (right x) (r+90+r) (fill 10 r u v 90 (mid x))

theorem shape (h : proper 134 x) : Ends 134 x 22 (left x) (right x) := by
  refine ⟨by decide,⟨by decide,?_,?_,?_⟩,rfl,rfl⟩
  · rw [left,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    exact h.1
  · rw [left,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    exact h.2
  · exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem fits (x : Nat) : mid x < 10^90 := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem exterior (hc : 134 ≤ 2^d) (h : proper 134 x) :
    orbit 10 x 1 =
    (left x + fixedReverse 10 d 22 (right x))*10^112 + key 10 d 90 (mid x)*10^22 +
    (right x + fixedReverse 10 d 22 (left x)) ∧ right x + fixedReverse 10 d 22 (left x) < 10^112 := by
  have ok := (shape h).legal
  constructor
  · rw [actual hc h]
    have e := formula (w:=22) (m:=90) hc ok.2.2.1 ok.2.2.2 (fits x)
    have xx : x = fill 10 22 (left x) (right x) 90 (mid x) := (shape h).wrap
    rw [← xx] at e
    exact e
  · obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width (by decide : 1<10) 22 (left x) ok.2.2.1
    have t := EndpointGrowth.word_bound (by decide : 1<10) A.reverse
    rw [List.length_reverse,lA] at t
    have lo := ok.2.2.2
    rw [← vA,fixed_correct (by decide : 1<10) (show 22≤2^d by omega) A lA]
    omega

theorem interior (cap : 22+(r+90+r)+22 ≤ 2^d) (h : proper 134 x)
    (hu : u<10^r) (hv : v<10^r) :
    orbit 10 (stretch r x u v) 1 =
    (left x + fixedReverse 10 d 22 (right x))*10^(22+(r+90+r)) +
    ((u + fixedReverse 10 d r v)*10^(r+90) + key 10 d 90 (mid x)*10^r +
      (v + fixedReverse 10 d r u))*10^22 + (right x + fixedReverse 10 d 22 (left x)) := by
  have ok := (shape h).legal
  have l := packed_lt hu hv (fits x)
  have size := fill_ok ok l
  rw [stretch,actual cap size,formula cap ok.2.2.1 ok.2.2.2 l,
    formula (show r+90+r≤2^d by omega) hu hv (fits x)]

theorem preserve (hx : proper 134 x) (hy : proper 134 y) (eq : orbit 10 x 1=orbit 10 y 1)
    (hu : u<10^r) (hv : v<10^r) :
    orbit 10 (stretch r x u v) 1=orbit 10 (stretch r y u v) 1 := by
  let d := 22+(r+90+r)+22
  have cap : 22+(r+90+r)+22 ≤ 2^d := Nat.le_of_lt Nat.lt_two_pow_self
  have sm : 22+90+22 ≤ 2^d := by omega
  have midEq : key 10 d 90 (mid x) = key 10 d 90 (mid y) := by
    have e := eq
    rw [actual sm hx,actual sm hy] at e
    have p := cut (w:=22) (m:=90) (d:=d) (x:=x) (y:=y) (f:=0) (g:=0) sm hx.2 hy.2
      (by decide) (by decide) (congrArg (· + 0*10^22) e)
    exact Nat.add_right_cancel p
  obtain ⟨ex,lx⟩ := exterior sm hx
  obtain ⟨ey,ly⟩ := exterior sm hy
  rw [ex,ey,midEq] at eq
  have hi : left x+fixedReverse 10 d 22 (right x) = left y+fixedReverse 10 d 22 (right y) := by omega
  have lo : right x+fixedReverse 10 d 22 (left x) = right y+fixedReverse 10 d 22 (left y) := by omega
  rw [interior cap hx hu hv,interior cap hy hu hv,hi,midEq,lo]

theorem decode {c f t : Nat} (ha : b<10^w) (hb : c<10^w) (hz : z<10^m) (ht : t<10^m)
    (eq : fill 10 w a b m z = fill 10 w f c m t) : a=f ∧ b=c ∧ z=t := by
  have h := congrArg (·%10^w) eq
  rw [fill,fill,Nat.mul_comm _ (10^w),Nat.mul_add_mod,Nat.mul_comm _ (10^w),Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  subst c
  unfold fill at eq
  have e := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Nat.add_right_cancel eq)
  have k := congrArg (·%10^m) e
  rw [Nat.mul_comm _ (10^m),Nat.mul_add_mod,Nat.mul_comm _ (10^m),Nat.mul_add_mod,
    Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt ht] at k
  subst t
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Nat.add_right_cancel e),rfl,rfl⟩


theorem distinct {i j : Nat} (hx : proper 134 x) (hy : proper 134 y) (hu : u<10^r) (hv : v<10^r)
    (hi : i<10^r) (hj : j<10^r) (eq : stretch r x u v = stretch r y i j) :
    x=y ∧ u=i ∧ v=j := by
  obtain ⟨ea,eb,ec⟩ := decode (shape hx).legal.2.2.2 (shape hy).legal.2.2.2
    (packed_lt hu hv (fits x)) (packed_lt hi hj (fits y)) eq
  obtain ⟨p,q,t⟩ := decode hv hj (fits x) (fits y) ec
  refine ⟨?_,p,q⟩
  have ex : x = fill 10 22 (left x) (right x) 90 (mid x) := (shape hx).wrap
  have ey : y = fill 10 22 (left y) (right y) 90 (mid y) := (shape hy).wrap
  rw [ea,eb,t] at ex
  exact ex.trans ey.symm

theorem base (r u v : Nat) : stretch r (seed 0 0 0) u v = seed r u v := by
  unfold stretch
  rw [show left (seed 0 0 0) = f0.a by decide +kernel,
    show right (seed 0 0 0) = f0.b by decide +kernel,
    show mid (seed 0 0 0) = f0.z by decide +kernel]
  rfl

/-- A positive fraction of every sufficiently large even width simultaneously
realizes the maximal backward depths zero through eleven. -/
theorem family (r : Nat) :
    ∃ g : Fin factor → Fin (10^r) → Fin (10^r) → Nat,
      (∀ i u v, Maximal (134+2*r) (g i u v)) ∧
      ∀ i j u v a b, g i u v = g j a b → i=j ∧ u=a ∧ v=b := by
  obtain ⟨xs,nd,len,members,mem⟩ := amount 0
  rw [Nat.pow_zero,Nat.mul_one] at len
  let h (i : Fin factor) := xs[i.val]'(len.symm ▸ i.isLt)
  have desc (i : Fin factor) : proper 134 (h i) ∧
      orbit 10 (h i) 1 = orbit 10 (seed 0 0 0) 1 := by
    have hy : h i ∈ xs := List.get_mem xs ⟨i.val,len.symm ▸ i.isLt⟩
    exact ⟨(mem _ hy).1.1,((members _).mp hy).2⟩
  refine ⟨fun i u v => stretch r (h i) u.val v.val,?_,?_⟩
  · intro i u v
    have hy := desc i
    have e := preserve hy.1 (free 0 0 0 (by decide) (by decide)).1 hy.2 u.isLt v.isLt
    rw [base] at e
    exact consequence u.isLt v.isLt e
  · intro i j u v a b eq
    obtain ⟨z,p,q⟩ := distinct (desc i).1 (desc j).1 u.isLt v.isLt a.isLt b.isLt eq
    refine ⟨Fin.ext ?_,Fin.ext p,Fin.ext q⟩
    exact nd.eq_of_getElem_eq (len.symm ▸ i.isLt) (len.symm ▸ j.isLt) z

#print axioms family
end HistoryDensity
