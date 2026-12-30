import HistoryDepth

/-! Certify a uniform step for arbitrary middle digits by comparing
the two possible high carries. -/
namespace History
open CenterParents CenterTransfer Ordinary Coded RunCertificate
set_option maxHeartbeats 2400000

structure Ends (n x w a b : Nat) : Prop where
  len : 2*w ≤ n
  legal : CenterTransfer.legal 10 w a b
  hi : x/10^(n-w)=a
  lo : x%10^w=b

variable {n x w a b k f j m u g : Nat}

theorem Ends.proper (h : Ends n x w a b) : CenterParents.proper n x := by
  obtain ⟨l,⟨pos,low,high,_⟩,r,_⟩ := h
  rw [← r] at low high
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),← Nat.pow_add,
    show w-1+(n-w)=n-1 by omega] at low
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_add,
    show w+(n-w)=n by omega] at high
  exact ⟨low,high⟩

theorem fromFill (h : legal 10 w a b) (v : u<10^m) :
    Ends (w+m+w) (fill 10 w a b m u) w a b := by
  have lo := h.2.2.2
  refine ⟨by omega,h,?_,?_⟩
  · rw [fill,show w+m+w-w=w+m by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
      Nat.mul_comm _ (10^w),Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt lo,Nat.add_zero,
      Nat.mul_comm a,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.div_eq_of_lt v,Nat.add_zero]
  · rw [fill,Nat.mul_comm _ (10^w),Nat.mul_add_mod,Nat.mod_eq_of_lt lo]

theorem Ends.wrap (h : Ends n x w a b) :
    x = fill 10 w a b (n-2*w) (center w (n-2*w) x) := by
  obtain ⟨l,_,r,t⟩ := h
  rw [← r,← t,fill,center,show n-w=w+(n-2*w) by omega,Nat.pow_add,
    ← Nat.div_div_eq_div_mul,Nat.mul_comm _ (10^(n-2*w)),Nat.div_add_mod,
    Nat.mul_comm,Nat.div_add_mod]

def turn (w a : Nat) := fixedReverse 10 7 w a

theorem endFormula (h : legal 10 w a b) (size : w ≤ 128) (v : u<10^m) :
    ∃ t, t+1 < 2*10^m ∧
    orbit 10 (fill 10 w a b m u) 1 =
      (a+turn w b)*10^(w+m)+t*10^w+(b+turn w a) := by
  have hb : 1<10 := by decide
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width hb w a h.2.2.1
  obtain ⟨B,lB,vB⟩ := EndpointGrowth.fixed_width hb w b h.2.2.2
  obtain ⟨U,lU,vU⟩ := EndpointGrowth.fixed_width hb m u v
  let p : Pair 10 := ⟨A,B⟩
  have len : p.l.length=p.r.length := lA.trans lB.symm
  have leadA := leading hb A (by rw [lA]; exact h.1) (by rw [lA,vA]; exact h.2.1)
  have pos : 0 < lead (p.wrap U) := lead_append _ _ leadA
  have val : value (p.wrap U) = fill 10 w a b m u := by
    rw [val_wrap _ _ len]
    simp only [p,fill,vA,lA,vB,vU,lU]
  have sm := EndpointGrowth.word_bound hb U.reverse
  rw [List.length_reverse,lU] at sm
  refine ⟨u+value U.reverse,by omega,?_⟩
  rw [orbit_eq hb,iterate,iterate,← val,add,(correct hb _ pos).2]
  change mirrorSum (p.wrap U) = _
  rw [sum_wrap _ _ len,turn,turn,← vA,← vB,
    fixed_correct hb (show w ≤ 2^7 from size) A lA,
    fixed_correct hb (show w ≤ 2^7 from size) B lB]
  simp only [p,vA,vB,vU,lA,lU,mirrorSum,Nat.pow_add,Nat.mul_assoc,Nat.add_assoc]

theorem turn_lt (h : a<10^w) (l : w≤128) : turn w a < 10^w := by
  obtain ⟨A,lA,vA⟩ := EndpointGrowth.fixed_width (by decide : 1<10) w a h
  rw [turn,← vA,fixed_correct (by decide) (show w≤2^7 from l) A lA]
  have t := EndpointGrowth.word_bound (by decide : 1<10) A.reverse
  rwa [List.length_reverse,lA] at t

theorem Ends.image (h : Ends n x w a b) (l : w≤128) :
    (orbit 10 x 1%10^w=(b+turn w a)%10^w) ∧
    (orbit 10 x 1/10^(n-w)=a+turn w b ∨ orbit 10 x 1/10^(n-w)=a+turn w b+1) := by
  rw [h.wrap]
  obtain ⟨t,small,eq⟩ := endFormula h.legal l (u:=center w (n-2*w) x)
    (m:=n-2*w) ParentBands.smaller
  rw [eq,show n-w=w+(n-2*w) by have := h.len;omega]
  let m := n-2*w
  have lo := h.legal.2.2.2
  have hi := turn_lt h.legal.2.2.1 l
  have size : t*10^w+(b+turn w a)<2*10^(w+m) := by
    have le := Nat.mul_le_mul_right (10^w) (show t+2 ≤ 2*10^m from by unfold m; omega)
    rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_add,Nat.add_comm m w] at le
    omega
  constructor
  · rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm (a+turn w b) (10^w),← Nat.add_mul,
        Nat.mul_comm _ (10^w),Nat.mul_add_mod]
  · rw [Nat.add_assoc,Nat.mul_comm (a+turn w b),Nat.mul_add_div (Nat.pow_pos (by decide))]
    have r := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<10))).mpr size
    have z := Nat.zero_le ((t*10^w+(b+turn w a))/10^(w+m))
    have twice : (t*10^w+(b+turn w a))/10^(w+m) = 0 ∨ (t*10^w+(b+turn w a))/10^(w+m) = 1 := by omega
    unfold m at twice
    rcases twice with e|e
    · exact Or.inl (by rw [e,Nat.add_zero])
    · exact Or.inr (by rw [e])

theorem Ends.distinct (h : Ends n x w a b) (l : w≤128)
    (r : (b+b)%10^w ≠ (b+turn w a)%10^w) : x ≠ rev 10 x := by
  intro e
  have z := (h.image l).1
  rw [orbit,orbit,← e,Nat.add_mod x x,h.lo] at z
  exact r z

theorem advance (h : Ends n x w a b) (l : w≤128) (short : k≤w) (ok : legal 10 k f j)
    (high : (a+turn w b)/10^(w+g-k) = f)
    (more : (a+turn w b+1)/10^(w+g-k) = f)
    (low : (b+turn w a)%10^k = j) :
    Ends (n+g) (orbit 10 x 1) k f j := by
  have len := h.len
  obtain ⟨u,v⟩ := h.image l
  refine ⟨by omega,ok,?_,?_⟩
  · rw [show n+g-k=(n-w)+(w+g-k) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul]
    rcases v with v|v
    · rwa [v]
    · rwa [v]
  · have step := congrArg (· % 10^k) u
    have d := Nat.pow_dvd_pow 10 short
    rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at step
    exact step.trans low

def pattern : Nat → Nat → Nat → Tape
  | 0,_,_ => .stop 11
  | w+1,a,b => .pair (a/10^w+b%10) (pattern w (a%10^w) (b/10))

theorem front_eq (len : 2*w ≤ n) (fit : x < 10^n) :
    front w n x = pattern w (x/10^(n-w)) (x%10^w) := by
  induction w generalizing n x with
  | zero => rfl
  | succ w ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
    rw [front,pattern,Nat.add_sub_cancel,ih (by omega) ParentBands.smaller,edges]
    have step : r+2-(w+1)=1+(r-w) := by omega
    have lo : center 1 r x%10^w=x%10^(w+1)/10 := by
      rw [center,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show w≤r by omega)),
        ← Nat.mod_mul_right_div_self,Nat.pow_add,Nat.pow_one]
      rw [Nat.mul_comm 10]
    have hi : center 1 r x/10^(r-w)=x/10^(1+(r-w))%10^w := by
      rw [center,Nat.pow_add 10 1 (r-w),← Nat.div_div_eq_div_mul,
        ← Nat.mod_mul_right_div_self (x/10^1),← Nat.pow_add _ (r-w),show r-w+w=r by omega]
    rw [lo,step,hi,Nat.div_div_eq_div_mul,← Nat.pow_add,
      show 1+(r-w)+w=r+1 by omega,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 10 (show 1≤w+1 by omega))]

theorem Ends.front_ok (h : Ends n x w a b) : front w n x = pattern w a b := by
  rw [front_eq h.len h.proper.2,h.hi,h.lo]
end History
