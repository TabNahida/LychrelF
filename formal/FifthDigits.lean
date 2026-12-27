import FifthCore

/-! For ordinary positive integers, every 22 increases save at least one step in the limit. -/
namespace MersenneRate
open EndpointGrowth hiding credit
open FourPair DyadicGap
set_option maxHeartbeats 2000000
variable {b r t m n g k x y a h u v j f d l i : Nat} {c e p q z : Port} {X Y Z W : Frame}

open Coded

theorem Plate.step (hb : 1<b) (p : Plate b) :
    ∃ v : Plate b, add hb (value p.panel.word)=value v.panel.word ∧
      ((v.panel.word.length=p.panel.word.length ∧ Same b p.frame v.frame) ∨
       (v.panel.word.length=p.panel.word.length+1 ∧ Longer b p.frame v.frame)) := by
  have pv := p.valid
  obtain ⟨hs,smax,qmax,rest⟩ := pv
  obtain ⟨e,o,oo,lo⟩ := column (n:=p.rim.s) hb (by omega)
  obtain ⟨d,l,ll,low⟩ := column (n:=p.rim.q+o) hb (by omega)
  obtain ⟨u,w,j,i,m,h,n,q,r,jj,len,mid,body,g3,g4,g5,u1,u2,u3,u4,u5,u6⟩ :=
    emitFive hb p.inside p.core p.link ll
  obtain ⟨c,k,kk,high⟩ := column (n:=p.rim.q+j) hb (by omega)
  obtain ⟨a,t,tt,hi⟩ := column (n:=p.rim.s+k) hb (by omega)
  have g2 := gateOf qmax oo jj kk ll low high
  have main := column_sum lo low body high hi
  have head : add hb (value p.panel.word)=mirrorSum p.panel.word := by
    rw [add,(correct hb p.panel.word p.panel.lead).2]
    rfl
  rw [head,sum_digits]
  rw [show p.panel.ends=p.rim.toEnds from rfl,
      show p.panel.middle=p.inside.word from rfl]
  rw [main,←len]
  rcases digit_cases tt hi with ⟨rfl,down⟩|⟨rfl,up⟩
  · let v : Plate b := ⟨⟨a,c,u,d,e,by omega⟩,w,mid⟩
    have zero : o=0 := by have := digit_cases oo lo;omega
    have quiet : Flat b p.rim.toEnds v.rim.toEnds :=
      flatColumns hs oo ll jj kk lo low high down
    refine ⟨v,?_,.inl ⟨?_,.make k j l i m h n q r p.valid v.valid p.last v.last quiet ?_ ?_ ?_ ?_ ?_⟩⟩
    · simp only [Nat.zero_mul,Nat.zero_add,v,Board.panel,Panel.word,four_sides]
    · simp [v,Board.panel,Panel.word,len]
    · change a.val+e.val=2*p.rim.s+k
      rw [zero,Nat.mul_zero] at lo
      omega
    · subst o
      exact ⟨g2,by change c.val+d.val+b*k+b*l=2*p.rim.q+j+0;omega⟩
    · exact ⟨g3,by change u.a.val+u.e.val+b*j+b*m=2*p.inside.s+i+l;omega⟩
    · exact ⟨g4,by change u.c.val+u.d.val+b*i+b*n=2*p.inside.q+h+m;omega⟩
    · exact ⟨g5,by change w.a.val+w.e.val+b*h+b*r=2*p.core.sum+q+n;omega⟩
  · let one : Fin b := ⟨1,hb⟩
    let s : Shell b := ⟨c,u.a,u.c::u.middle,u.d,u.e⟩
    let v : Plate b := ⟨⟨one,a,s,d,e,Nat.zero_lt_succ 0⟩,
        ⟨u.c,w.a::w.inside,w.e⟩,by change u.c::u.middle=_;rw [mid];rfl⟩
    have grow : Rise b p.rim.toEnds v.rim.toEnds :=
      riseColumns hb (by omega) oo kk e.isLt ll jj low high lo up
    have out : Out b p.rim.s o := by have := digit_cases oo lo;unfold Out;omega
    refine ⟨v,?_,.inr ⟨?_,.make k j l i m h n q r o a.val c.val u.a.val u.c.val
      w.a.val p.valid v.valid v.last grow out g2 g3 g4 g5 ?_ ?_ ?_ high ?_ u2 ?_ u4 ?_ u6⟩⟩
    · change _ = value ([one] ++ ([a,c] ++ (u.word ++ [d,e])))
      rw [value_append,four_sides]
      have first : value [one]=1 := by simp [value,fromLow,one]
      have len' : ([a,c] ++ (u.word ++ [d,e])).length=u.word.length+4 := by simp
      rw [first,len',Nat.pow_add]
    · change ([one] ++ ([a,c] ++ (u.word ++ [d,e]))).length=p.panel.word.length+1
      simp [Board.panel,Panel.word,len]
    · change 1+e.val+b*o=1+p.rim.s
      omega
    · change p.rim.s+k=b+a.val
      omega
    · change a.val+d.val+b*l=a.val+p.rim.q+o
      omega
    · change c.val+u.e.val+b*m=c.val+p.inside.s+l
      omega
    · change u.a.val+u.d.val+b*n=u.a.val+p.inside.q+m
      omega
    · change u.c.val+w.e.val+b*r=u.c.val+p.core.sum+n
      omega

theorem Plate.follow (hb : 1<b) (p : Plate b)
    (w : Walk b p.frame t g) (n : Nat) :
    ∃ (v : Plate b) (u : Nat), Walk b v.frame (t+n) (g+u) ∧
      iterate hb (value p.panel.word) n=value v.panel.word ∧
      v.panel.word.length=p.panel.word.length+u := by
  induction n generalizing p t g with
  | zero => exact ⟨p,0,w,by rw [iterate],rfl⟩
  | succ n ih =>
    obtain ⟨v,eq,c⟩ := p.step hb
    rw [iterate,eq]
    rcases c with ⟨len,e⟩|⟨len,e⟩
    · obtain ⟨a,u,walk,same,total⟩ := ih v (w.same e)
      refine ⟨a,u,?_,same,by omega⟩
      rw [show t+(n+1)=t+1+n by omega]
      exact walk
    · obtain ⟨a,u,walk,same,total⟩ := ih v (w.more e)
      refine ⟨a,u+1,?_,same,by omega⟩
      rw [show t+(n+1)=t+1+n by omega,show g+(u+1)=g+1+u by omega]
      exact walk

theorem length_growth (hb : 1<b) (band : Band b r) (n t : Nat)
    (len : 10≤(digits hb n).length) :
    22*t ≤ (22*r+65)*((digits hb (iterate hb n t)).length-(digits hb n).length)
          + (22*r+87) := by
  obtain ⟨same,pos⟩ := standard_form hb n
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h,digits] at len
    · omega
  obtain ⟨p,hp⟩ := plateOf (by simpa using len) (pos hn)
  have hv : value p.panel.word=n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨v,u,w,eq,length⟩ := p.follow hb (.empty p.valid p.last) t
  have bound := w.finite band
  rw [hv] at eq
  rw [hp,List.length_reverse] at length
  rw [eq,(correct hb v.panel.word v.panel.lead).2,List.length_reverse,length,
    Nat.add_sub_cancel_left]
  simpa using bound

theorem all_positive (hb : 1<b) (band : Band b r) (n t : Nat) (pos : 0<n) :
    22*t ≤ (22*r+65)*(digits hb (iterate hb n t)).length + (22*r+87) + 22*(b^9-n) := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    by_cases len : 10≤(digits hb n).length
    · have bound := length_growth hb band n (t+1) len
      have := Nat.mul_le_mul_left (22*r+65)
        (Nat.sub_le (digits hb (iterate hb n (t+1))).length (digits hb n).length)
      omega
    · have small : n<b^9 := by
        have bound := word_bound hb (digits hb n).reverse
        rw [value,List.length_reverse,List.reverse_reverse,(standard_form hb n).1] at bound
        exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega))
      have growth := increasing hb pos
      have next := ih (add hb n) (by omega)
      rw [iterate]
      omega

#print axioms length_growth
#print axioms all_positive
end MersenneRate
