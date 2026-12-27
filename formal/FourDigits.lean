import FourCount

/-! Connect the finite four-pair walks to ordinary unpadded digit expansions. -/
namespace FourPair
open Coded EndpointGrowth DyadicGap
set_option maxHeartbeats 1800000
variable {b r t n g k f h j l i m : Nat}

structure Shell (b : Nat) where
  a : Fin b
  c : Fin b
  middle : Word b
  d : Fin b
  e : Fin b

def Shell.word (p : Shell b) := [p.a,p.c] ++ (p.middle ++ [p.d,p.e])
def Shell.s (p : Shell b) := p.a.val+p.e.val
def Shell.q (p : Shell b) := p.c.val+p.d.val

theorem shellOf {w : Word b} (len : 4≤w.length) : ∃ p : Shell b, p.word=w := by
  match w with
  | [] => simp at len
  | [_] => simp at len
  | a::c::tail =>
    have ht : 2≤tail.reverse.length := by simp at len ⊢;omega
    have rev : tail=tail.reverse.reverse := by simp
    generalize tail.reverse=u at ht rev
    match u with
    | [] => simp at ht
    | [_] => simp at ht
    | e::d::m => exact ⟨⟨a,c,m.reverse,d,e⟩, by simp [Shell.word,rev]⟩

theorem Shell.sum (p : Shell b) :
    mirrorSum p.word =
      ((p.s*b+p.q)*b^p.middle.length+mirrorSum p.middle)*b^2+(p.q*b+p.s) := by
  unfold mirrorSum word s q
  rw [four_sides]
  have eq : ([p.a,p.c] ++ (p.middle ++ [p.d,p.e])).reverse =
          [p.e,p.d] ++ (p.middle.reverse ++ [p.c,p.a]) := by simp
  rw [eq,four_sides,List.length_reverse]
  grind

theorem innerSum {s q B x y d e a c i j h k u : Nat}
    (e1 : s+f=e+b*i) (e2 : q+i=d+b*j) (m0 : x+j=y+B*h)
    (e3 : q+h=c+b*k) (e4 : s+k=a+b*u) :
    ((s*b+q)*B+x)*b^2+(q*b+s)+f =
      (((a*b+c)*B+y)*b^2+(d*b+e)) + B*b^4*u := by
  have high : s*b+q+h = a*b+c+b^2*u := by grind
  have low : q*b+s+f=d*b+e+b^2*j := by grind
  rw [Nat.add_assoc,low]
  grind

theorem gateOf {a e : Fin b} {x : Nat} (bound : x+1<2*b)
    (ff : f≤1) (hh : h≤1) (kk : k≤1) (ll : l≤1)
    (lo : x+f=e.val+b*l) (hi : x+h=a.val+b*k) : Gate b x k f h l := by
  have := digit_cases ll lo
  have := digit_cases kk hi
  unfold Gate Out
  omega

/-- Add a shell with a low carry coming in from the outside. -/
theorem Shell.emit (hb : 1<b) (p : Shell b) (ff : f≤1) :
    ∃ (v : Shell b) (k i m h n : Nat),
      k≤1 ∧ v.word.length=p.word.length ∧
      mirrorSum p.word+f=value v.word+b^p.word.length*k ∧
      Gate b p.s k f i m ∧ Gate b p.q i m h n ∧
      p.s+f=v.e.val+b*m ∧ p.s+i=v.a.val+b*k ∧
      p.q+m=v.d.val+b*n ∧ p.q+h=v.c.val+b*i := by
  have ps : p.s+1<2*b := by unfold s;omega
  have pq : p.q+1<2*b := by unfold q;omega
  obtain ⟨e,m,mm,lo⟩ := column (n:=p.s+f) hb (by omega)
  obtain ⟨d,n,nn,bot⟩ := column (n:=p.q+m) hb (by omega)
  obtain ⟨mid,h,len,hh,v⟩ := mid_column hb p.middle n nn
  obtain ⟨c,i,ii,top⟩ := column (n:=p.q+h) hb (by omega)
  obtain ⟨a,k,kk,hi⟩ := column (n:=p.s+i) hb (by omega)
  refine ⟨⟨a,c,mid,d,e⟩,k,i,m,h,n,kk,?_,?_,gateOf ps ff ii kk mm lo hi,
             gateOf pq mm hh ii nn bot top,lo,hi,bot,top⟩
  · simp [word,len]
  · rw [p.sum,innerSum lo bot v top hi]
    have length : p.word.length=p.middle.length+4 := by simp [word]
    rw [length,Nat.pow_add]
    simp only [word,four_sides,len]

structure Board (b : Nat) where
  a : Fin b
  c : Fin b
  inside : Shell b
  d : Fin b
  e : Fin b
  lead : 0<a.val

def Board.panel (p : Board b) : Panel b := ⟨p.a,p.c,p.inside.word,p.d,p.e,p.lead⟩
def Board.rim (p : Board b) : Rim := ⟨p.panel.ends,p.inside.s,p.inside.q⟩

theorem Board.valid (p : Board b) : Valid b p.rim := by
  have := p.lead
  simp only [Valid,rim,panel,Panel.ends,Shell.s,Shell.q]
  omega

theorem boardOf {w : Word b} (len : 8≤w.length) (pos : 0<Coded.lead w) :
    ∃ p : Board b, p.panel.word=w := by
  obtain ⟨p,eq⟩ := panel_of_word w pos (by omega)
  have l : p.word.length=p.middle.length+4 := by simp [Panel.word]
  obtain ⟨v,mid⟩ := shellOf (w:=p.middle) (by rw [eq] at l;omega)
  exact ⟨⟨p.a,p.c,v,p.d,p.e,p.leading⟩,by simpa [Board.panel,Panel.word,mid] using eq⟩

theorem Board.step (hb : 1<b) (p : Board b) :
    ∃ v : Board b, add hb (value p.panel.word)=value v.panel.word ∧
      ((v.panel.word.length=p.panel.word.length ∧ Stable b p.rim v.rim) ∨
       (v.panel.word.length=p.panel.word.length+1 ∧ Increase b p.rim v.rim)) := by
  have pv := p.valid
  obtain ⟨hs,smax,qmax,rest⟩ := pv
  obtain ⟨e,o,oo,lo⟩ := column (n:=p.rim.s) hb (by omega)
  obtain ⟨d,l,ll,low⟩ := column (n:=p.rim.q+o) hb (by omega)
  obtain ⟨u,j,i,m,h,n,jj,len,body,g3,g4,u1,u2,u3,u4⟩ := p.inside.emit hb ll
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
  · let v : Board b := ⟨a,c,u,d,e,by omega⟩
    have zero : o=0 := by have := digit_cases oo lo;omega
    have quiet : Flat b p.rim.toEnds v.rim.toEnds :=
      flatColumns hs oo ll jj kk lo low high down
    refine ⟨v,?_,.inl ⟨?_,.make k j l i m h n p.valid v.valid quiet ?_ ?_ ?_ ?_⟩⟩
    · simp only [Nat.zero_mul,Nat.zero_add,v,panel,Panel.word,four_sides]
    · simp [v,panel,Panel.word,len]
    · change a.val+e.val=2*p.rim.s+k
      rw [zero,Nat.mul_zero] at lo
      omega
    · subst o
      exact ⟨g2,by change c.val+d.val+b*k+b*l=2*p.rim.q+j+0;omega⟩
    · exact ⟨g3,by change u.a.val+u.e.val+b*j+b*m=2*p.inside.s+i+l;omega⟩
    · exact ⟨g4,by change u.c.val+u.d.val+b*i+b*n=2*p.inside.q+h+m;omega⟩
  · let one : Fin b := ⟨1,hb⟩
    let s : Shell b := ⟨c,u.a,u.c::u.middle,u.d,u.e⟩
    let v : Board b := ⟨one,a,s,d,e,Nat.zero_lt_succ 0⟩
    have grow : Rise b p.rim.toEnds v.rim.toEnds :=
      riseColumns hb (by omega) oo kk e.isLt ll jj low high lo up
    have out : Out b p.rim.s o := by have := digit_cases oo lo;unfold Out;omega
    refine ⟨v,?_,.inr ⟨?_,.make k j l i m h n o p.valid v.valid grow out g2 g3 g4 ?_ ?_ ?_ ?_ ?_⟩⟩
    · change _ = value ([one] ++ ([a,c] ++ (u.word ++ [d,e])))
      rw [value_append,four_sides]
      have first : value [one]=1 := by simp [value,fromLow,one]
      have len' : ([a,c] ++ (u.word ++ [d,e])).length=u.word.length+4 := by simp
      rw [first,len',Nat.pow_add]
    · change ([one] ++ ([a,c] ++ (u.word ++ [d,e]))).length=p.panel.word.length+1
      simp [panel,Panel.word,len]
    · change c.val+u.e.val+b*k+b*m=p.rim.q+j+(p.inside.s+l)
      omega
    · change u.a.val+u.d.val+b*j+b*n=p.inside.s+i+(p.inside.q+m)
      omega
    · omega
    · change 1+e.val+b*o=1+p.rim.s
      omega
    · change a.val+d.val+b+b*l=p.rim.s+k+(p.rim.q+o)
      omega

theorem Board.follow (hb : 1<b) (p : Board b)
    (w : Walk4 b p.rim t g) (n : Nat) :
    ∃ (v : Board b) (u : Nat), Walk4 b v.rim (t+n) (g+u) ∧
      iterate hb (value p.panel.word) n=value v.panel.word ∧
      v.panel.word.length=p.panel.word.length+u := by
  induction n generalizing p t g with
  | zero => exact ⟨p,0,w,by rw [iterate],rfl⟩
  | succ n ih =>
    obtain ⟨v,eq,c⟩ := p.step hb
    rw [iterate,eq]
    rcases c with ⟨len,e⟩|⟨len,e⟩
    · obtain ⟨a,u,walk,same,total⟩ := ih v (w.stable e)
      refine ⟨a,u,?_,same,by omega⟩
      rw [show t+(n+1)=t+1+n by omega]
      exact walk
    · obtain ⟨a,u,walk,same,total⟩ := ih v (w.more e)
      refine ⟨a,u+1,?_,same,by omega⟩
      rw [show t+(n+1)=t+1+n by omega,show g+(u+1)=g+1+u by omega]
      exact walk

theorem length_growth (hb : 1<b) (band : Region b r) (n t : Nat)
    (len : 8≤(digits hb n).length) :
    6*t ≤ (6*r+17)*((digits hb (iterate hb n t)).length-(digits hb n).length)
          + (6*r+23) := by
  obtain ⟨same,pos⟩ := standard_form hb n
  have hn : 0<n := by
    by_cases h : n=0
    · simp [h,digits] at len
    · omega
  obtain ⟨p,hp⟩ := boardOf (by simpa using len) (pos hn)
  have hv : value p.panel.word=n := by rw [hp,value,List.reverse_reverse,same]
  obtain ⟨v,u,w,eq,length⟩ := p.follow hb (.empty p.valid) t
  have bound := w.finite band
  rw [hv] at eq
  rw [hp,List.length_reverse] at length
  rw [eq,(correct hb v.panel.word v.panel.lead).2,List.length_reverse,length,
    Nat.add_sub_cancel_left]
  simpa using bound

theorem all_positive (hb : 1<b) (band : Region b r) (n t : Nat) (pos : 0<n) :
    6*t ≤ (6*r+17)*(digits hb (iterate hb n t)).length + (6*r+23) + 6*(b^7-n) := by
  induction t generalizing n with
  | zero => omega
  | succ t ih =>
    by_cases len : 8≤(digits hb n).length
    · have bound := length_growth hb band n (t+1) len
      have := Nat.mul_le_mul_left (6*r+17)
        (Nat.sub_le (digits hb (iterate hb n (t+1))).length (digits hb n).length)
      omega
    · have small : n<b^7 := by
        have bound := word_bound hb (digits hb n).reverse
        rw [value,List.length_reverse,List.reverse_reverse,(standard_form hb n).1] at bound
        exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by omega) (by omega))
      have growth := increasing hb pos
      have next := ih (add hb n) (by omega)
      rw [iterate]
      omega

#print axioms length_growth
#print axioms all_positive
end FourPair
