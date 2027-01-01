import ShareSplits

/-! Effective tests for ordinary, positive predecessors. The case
of leading one and trailing zero requires a shorter predecessor. -/
namespace DecimalShare
open Coded ImagePairs DecimalAncestor DecimalObstruction DecimalMiddle
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000
variable {u v w : W} {q n k : Nat} {s t : Cut} {a b : D}
variable {qs : List Nat} {ws : List W}

def reached (w : W) := ∃ x, 0<x ∧ x+Ordinary.rev 10 x=value w

def smaller (w : W) := lead w==1 && state w.tail .c
def same (q : Nat) (w : W) := q != 1 && state w .a
def either (q : Nat) (w : W) := same q w || smaller w

theorem short_real (v : W) (p : Arrives .c v) : reached (1::v) := by
  suffices ∃ z : W, 0<lead z ∧ mirrorSum z=10^v.length+value v by
    obtain ⟨z,h,e⟩ := this
    refine ⟨value z,positiveValue h,?_⟩
    rw [←repSum,canonical h,e,val_cons,show (1:D).val=1 from rfl,Nat.one_mul]
  by_cases l : v.length<2
  · obtain ⟨z,h,b⟩ := p
    simp only [Cut.lo,Cut.hi,Nat.add_zero,Nat.one_mul] at b
    refine ⟨z,?_,b⟩
    cases z with
    | nil =>
      have : mirrorSum ([]:W)=0 := rfl
      have po : 0<10^v.length := Nat.pow_pos (by decide)
      omega
    | cons a r =>
      have g : r.length=0 := by rw [List.length_cons] at h;omega
      obtain rfl := List.length_eq_zero_iff.mp g
      have : mirrorSum [a]=a.val+a.val := by simp [mirrorSum,DecimalAncestor.one]
      have po : 0<10^v.length := Nat.pow_pos (by decide)
      change 0<a.val
      omega
  obtain ⟨a,b,u,g,h⟩ := peel (w:=v) (n:=v.length-2) (by omega)
  rw [g] at p ⊢
  obtain ⟨t,d,c,inward⟩ := peelStep p
  obtain ⟨z,_,m,e⟩ := buildStep (x:=a) (y:=b) c inward
  have pos : 0<d := by
    have := t.bits
    simp only [Column,show Cut.c.hi=1 from rfl,show Cut.c.lo=0 from rfl] at c
    omega
  exact ⟨z,e pos,by simpa [Cut.lo,Cut.hi] using m⟩

theorem same_real (ha : 0<a.val) (q' : a.val+b.val≠1)
    (ok : Arrives .a (wrap a v b)) : reached (wrap a v b) := by
  obtain ⟨t,d,c,p⟩ := peelStep ok
  obtain ⟨z,_,m,e⟩ := buildStep (x:=a) (y:=b) c p
  have pos : 0<d := by
    have := t.bits
    simp only [Column,show Cut.a.hi=0 from rfl,show Cut.a.lo=0 from rfl] at c
    omega
  exact ⟨value z,positiveValue (e pos),by
    rw [←repSum,canonical (e pos)]
    simpa [Cut.hi,Cut.lo] using m⟩

theorem direct_pos {z : W} (leadZ : 0<lead z) (len : z.length=(wrap a v b).length)
    (eq : mirrorSum z=value (wrap a v b)) (ha : 0<a.val) :
    a.val+b.val≠1 := by
  obtain ⟨c,d,u,rfl,g⟩ := peel (n:=v.length) (w:=z) (by rw [len];simp [wrap])
  change 0<c.val at leadZ
  have k := EndpointGrowth.word_bound (by decide : 1<10) (wrap a v b)
  rw [show (wrap a v b).length=v.length+2 by simp [wrap],Nat.pow_add] at k
  rw [ImagePairs.sum,g,DecimalAncestor.wrapped] at eq
  rw [DecimalAncestor.wrapped] at k
  unfold layer at eq
  intro e
  have pow := Nat.mul_le_mul_right (10^v.length) (show 10≤c.val+d.val by omega)
  omega

theorem criterion (ha : 0<a.val) :
    either (a.val+b.val) (wrap a v b)=true ↔ reached (wrap a v b) := by
  let u : W := v++[b]
  have h : 0<lead (wrap a v b) := ha
  simp only [either,same,smaller,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    state]
  rw [scan_ok _ _ (Nat.le_refl _) .a,scan_ok _ _ (Nat.le_refl _) .c]
  change ((a.val+b.val≠1 ∧ Arrives .a (wrap a v b)) ∨
    (a.val=1 ∧ Arrives .c u)) ↔ _
  constructor
  · rintro (⟨ne,r⟩|⟨e,g⟩)
    · exact same_real ha ne r
    · have eq : a=1 := Fin.ext e
      rw [eq]
      exact short_real u g
  · rintro ⟨x,p,f⟩
    have len := widths x
    rw [f,canonical h] at len
    have eq := (repSum x).trans f
    by_cases same : (rep x).length=(wrap a v b).length
    · have leadZ : 0<lead (rep x) := (EndpointGrowth.standard_form (by decide : 1<10) x).2 p
      exact .inl ⟨direct_pos leadZ same eq ha,
        rep x,same,by simpa [Cut.hi,Cut.lo] using eq⟩
    change (rep x).length≤u.length+1 ∧ u.length+1≤_ at len
    change (rep x).length≠u.length+1 at same
    have l : (rep x).length=u.length := by omega
    have k := mirror_bound (rep x)
    rw [l] at k
    change mirrorSum (rep x)=value (a::u) at eq
    rw [val_cons] at eq
    have a1 : a.val=1 := by
      by_cases big : 2≤a.val
      · have := Nat.mul_le_mul_right (10^u.length) big
        omega
      omega
    exact .inr ⟨a1,rep x,l,by simpa [Cut.hi,Cut.lo,a1] using eq⟩

#print axioms criterion
end DecimalShare
