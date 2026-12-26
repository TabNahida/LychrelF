import PowerBases

/-!
Insert eight opposite pairs into the A and D families. After the first
addition a parameter doubles until the inserted sums all equal b-1.
One more addition leaves the original power-of-two family unchanged.
-/
namespace RootStrips
open PowerBases Coded Ordinary

variable {b t h r : Nat} {hb : 1 < b}
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def extend (f : Frame) (l s : List Nat) : Frame :=
  ⟨f.x ++ l,f.z,s.reverse ++ f.y,f.high⟩

def initial (b h : Nat) (e : Bool) : Frame :=
  extend (if e then d b else a b)
    [b-1,b-1,h-1,0,b-1,b-1,h-1,h-1] [b-1,b-1,0,0,1,h,0,0]

def base (b t : Nat) (e : Bool) : Frame :=
  if e then q b t else pre b t

def first (b h : Nat) (e : Bool) : Frame :=
  extend (base b 1 e)
    [b-1,b-2,h-1,1,1,h-1,h-1,h] [b-2,b-1,h,0,0,h,h,h-1]

def row (b t : Nat) (e : Bool) : Frame :=
  extend (base b t e)
    [b-t,b-t-1,b-1,t-1,t,0,0,0] [b-t-1,b-t,0,t,t-1,b-1,b-1,b-1]

theorem extend_ok {f : Frame} {l s : List Nat} (ok : f.ok b)
    (hl : allowed b l) (hs : allowed b s) (len : l.length = s.length) :
    (extend f l s).ok b := by
  obtain ⟨x,z,y,head,size,diff⟩ := ok
  have p : allowed b (f.x ++ l) := by simp [allowed] at *; grind
  have a : allowed b (s.reverse ++ f.y) := by simp [allowed] at *; grind
  have first : 0 < ((f.x++l).head?).getD 0 := by
    cases e : f.x <;> simp [e] at head ⊢ <;> omega
  have len' : (f.x++l).length = (s.reverse ++ f.y).length := by simp [size,len,Nat.add_comm]
  refine ⟨p,z,a,first,len',?_⟩
  change read b (f.x++l) ≠ read b (s.reverse ++ f.y).reverse
  rw [List.reverse_append,List.reverse_reverse]
  intro h
  have hb : 1 < b := by
    cases e : f.x with
    | nil => simp [e] at head
    | cons u xs =>
      have := x u (by simp [e])
      simp [e] at head
      omega
  have v : allowed b (f.y.reverse++s) := by simp [allowed] at *; grind
  have u : value (asWord hb (f.x++l)) = value (asWord hb (f.y.reverse++s)) := by
    rw [read_word hb p,read_word hb v,h]
  have w := same_digits hb (by simp [asWord,size,len]) u
  have j := congrArg (List.map Fin.val) (List.reverse_inj.mp w)
  rw [decode_word hb p,decode_word hb v] at j
  exact diff (congrArg (read b) (List.append_inj_left j (by simp [size])))

theorem initial_ok (e : Bool) (lo : 2 ≤ h) (eq : b = 2*h) :
    (initial b h e).ok b := by
  apply extend_ok
  · cases e
    · exact a_ok (by omega)
    · exact d_ok (by omega)
  · simp [allowed]; omega
  · simp [allowed]; omega
  · rfl

theorem base_ok (e : Bool) (pos : 0 < t) (bound : 2*t ≤ b) :
    (base b t e).ok b := by
  cases e
  · simp only [base,pre,Bool.false_eq_true,ite_false]
    split
    · exact p_ok pos (by omega)
    · exact h_ok pos (by omega)
  · exact q_ok pos (by omega)

theorem first_ok (e : Bool) (lo : 2 ≤ h) (eq : b = 2*h) :
    (first b h e).ok b := by
  apply extend_ok (base_ok e (by decide) (by omega))
  · simp [allowed]; omega
  · simp [allowed]; omega
  · rfl

theorem row_ok (e : Bool) (pos : 0 < t) (bound : 2*t ≤ b) :
    (row b t e).ok b := by
  apply extend_ok (base_ok e pos bound)
  · simp [allowed]; omega
  · simp [allowed]; omega
  · rfl

local macro "poly_close" : tactic =>
  `(tactic| (apply Int.ofNat_inj.mp
             simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
             repeat rw [Int.ofNat_sub (by omega)]
             try simp only [Int.natCast_add,Int.natCast_mul]
             grind))

theorem enter (e : Bool) (lo : 2 ≤ h) (eq : b = 2*h) :
    edge b (initial b h e) (first b h e) := by
  subst b
  intro u
  cases e <;>
    simp [initial,first,base,pre,extend,a,d,p,q,Frame.calc,Frame.turn,Frame.run,PowerBases.read,
      show 2 < 2*h by omega] <;>
    poly_close
theorem second (e : Bool) (lo : 2 ≤ h) (eq : b = 2*h) :
    edge b (first b h e) (row b 2 e) := by
  subst b
  intro u
  cases e <;>
    by_cases big : 4 < 2*h
  all_goals
    try rw [show h = 2 by omega]
  all_goals
    simp [first,row,base,pre,extend,half,p,q,Frame.calc,Frame.turn,Frame.run,PowerBases.read,
      show 2 < 2*h by omega,big] <;>
      poly_close

theorem advance (e : Bool) (pos : 0 < t) (bound : 4*t ≤ b) :
    edge b (row b t e) (row b (2*t) e) := by
  intro u
  have h : 2*t < b := by omega
  cases e <;>
    by_cases big : 2*(2*t) < b
  all_goals
    try rw [show b = 4*t by omega]
  all_goals
    simp [row,base,pre,extend,half,p,q,Frame.calc,Frame.turn,Frame.run,PowerBases.read,
      h,big,show 2*t < 4*t by omega,show ¬ 2*(2*t) < 4*t by omega] <;>
      poly_close

theorem returns (e : Bool) (pos : 0 < h) (eq : b = 2*h) (n : Nat) :
    (row b h e).num b n + (row b h e).turn.num b n =
    (base b h e).num b (n+8) + (base b h e).turn.num b (n+8) := by
  have bpos : 0 < b := by omega
  have z : b^(n+8)-1 = (b^n-1+1)*b^8-1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ b^n from Nat.pow_pos bpos),Nat.pow_add]
  unfold Frame.num
  rw [z]
  generalize b^n-1 = u
  have large := Nat.mul_pos (show 0 < u+1 by omega) (Nat.pow_pos (n:=8) bpos)
  subst b
  cases e <;>
    simp [row,base,pre,extend,half,q,Frame.calc,Frame.turn,Frame.run,PowerBases.read] <;>
      poly_close
theorem climbRows (e : Bool) (pos : 0 < t) (eq : b = 2*(t*2^r)) (n : Nat) :
    segment hb ((row b t e).num b n) r ((row b (t*2^r) e).num b n) := by
  induction r generalizing t with
  | zero => simp [segment,iterate]
  | succ r ih =>
    have scale : t*2^(r+1) = 2*t*2^r := by rw [Nat.pow_succ]; ac_rfl
    rw [scale] at eq ⊢
    have high := Nat.mul_le_mul_left (2*t) (Nat.two_pow_pos r)
    rw [Nat.add_comm r 1]
    exact (step (row_ok e pos (by omega)) (advance e pos (by omega)) n).join
      (ih (by omega) eq)

theorem route (e : Bool) (eq : b = 2^(r+2)) (n : Nat) :
    segment hb ((initial b (2^(r+1)) e).num b n) (r+2)
       ((row b (2^(r+1)) e).num b n) := by
  have bh : b = 2*2^(r+1) := by rw [eq,Nat.pow_succ']
  have h : 2 ≤ 2^(r+1) := by
    rw [Nat.pow_succ']
    have := Nat.two_pow_pos r
    omega
  have p := climbRows (hb:=hb) (r:=r) e (t:=2) (by decide)
    (by rw [← Nat.pow_succ']; exact bh) n
  rw [← Nat.pow_succ'] at p
  rw [show r+2 = 1+1+r by omega]
  exact ((step (initial_ok e h bh) (enter e h bh) n).join
    (step (first_ok e h bh) (second e h bh) n)).join p

def goal (b n : Nat) (e : Bool) :=
  if e then (a b).num b (n+9) else (d b).num b (n+8)

theorem joins (e : Bool) (eq : b = 2^(r+2)) (n : Nat) :
    segment hb ((initial b (2^(r+1)) e).num b n) (r+3) (goal b n e) := by
  have bh : b = 2*2^(r+1) := by rw [eq,Nat.pow_succ']
  have h := Nat.two_pow_pos (r+1)
  apply (route (hb:=hb) e eq n).join (j:=1)
  apply one (row_ok e h (by omega))
  rw [returns e h bh]
  cases e
  · simp only [base,pre,goal,Bool.false_eq_true,ite_false,show ¬ 2*2^(r+1)<b by omega]
    exact h_d h bh _
  · have z := q_a h bh (b^(n+8)-1)
    rw [Nat.sub_add_cancel (show 1 ≤ b^(n+8) from Nat.pow_pos (by omega)),← Nat.pow_succ] at z
    exact z

theorem safe (e : Bool) (eq : b = 2^(r+2)) (n : Nat) :
    Lychrel hb ((initial b (2^(r+1)) e).num b n) := by
  apply lift_segment (joins e eq n)
  cases e
  · obtain ⟨_,_,p,q⟩ := halves (hb:=hb) eq (n+8)
    exact lift_segment (p.join q) (family eq (n+9))
  · exact family eq (n+9)

#print axioms joins
#print axioms safe
end RootStrips
