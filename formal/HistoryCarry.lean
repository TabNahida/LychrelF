import ParentBands

/-! Strip one outer pair from both sides of a decimal reverse addition.
The high carry is stored with a bias of one. A growth by one digit
allows the whole exposed high digit to enter at the next cut. -/
namespace History
open CenterParents ParentBands CenterTransfer Ordinary
set_option maxHeartbeats 2800000

inductive Tape where
  | stop (tag : Nat)
  | pair (q : Nat) (rest : Tape)
  deriving Inhabited

/-- Tags 0 to 9 are single digits, 10 is the empty word, 11 an open cut. -/
def front : Nat → Nat → Nat → Tape
  | 0, _, _ => .stop 11
  | k+1, n, x => .pair (edges (n-2) x) (front k (n-2) (center 1 (n-2) x))

def full : Nat → Nat → Tape
  | 0, _ => .stop 10
  | 1, x => .stop x
  | n+2, x => .pair (edges n x) (full n (center 1 n x))

structure Carry (d g n x y a c : Nat) : Prop where
  grow : g ≤ 1
  cap : n ≤ 2^d
  small : x < 10^n
  fit : y < 10^(n+g)
  high : a ≤ 10^g
  low : c ≤ 1
  eq : key 10 d n x+a*10^n+c = y+10^n

def Start (g n x y : Nat) :=
  0 < edges n x ∧ (g=1 → y/10^(n+g+1)=1)

def Move (first : Bool) (g a c q p u v : Nat) :=
  q ≤ 18 ∧ u ≤ 10^g ∧ v ≤ 1 ∧
  ∃ i j, i < 10 ∧ j < 10 ∧ p=i+j ∧ q+c=j+10*v ∧
    q+10*a=9+10^g*i+u ∧ (first=true → 0<q ∧ (g=1 → i=1))

inductive Shift : Bool → Nat → Nat → Nat → Tape → Tape → Prop
  | openEnd : Shift first g a c (.stop 11) (.stop 11)
  | empty (h : a+c=1) : Shift false 0 a c (.stop 10) (.stop 10)
  | grow (h : a+c=y+1) (hy : y<10) : Shift false 1 a c (.stop 10) (.stop y)
  | digit (h : 2*x+10*a+c=y+10) (hx : x<10) (hy : y<10) :
      Shift false 0 a c (.stop x) (.stop y)
  | both (h : 2*x+10*a+c=y+10) (hx : x<10) (hy : y<100) :
      Shift false 1 a c (.stop x) (.pair (y/10+y%10) (.stop 10))
  | more {q p u v : Nat} {s t : Tape} (h : Move first g a c q p u v)
      (r : Shift false g u v s t) : Shift first g a c (.pair q s) (.pair p t)

variable {d g n x y a c k w : Nat} {first : Bool}

theorem balance {q z t i s B : Nat} (fit : z < s*B) (tiny : t < 2*B)
    (eq : (q+10*a)*B+t=z+(s*i+10)*B) :
    ∃ u, u ≤ s ∧ q+10*a=9+s*i+u ∧ t+u*B=z+B := by
  have h : 9+s*i ≤ q+10*a := by
    apply Classical.byContradiction
    intro h
    have b := Nat.mul_le_mul_right B (show q+10*a ≤ s*i+8 by omega)
    rw [Nat.add_mul (s*i) 8] at b
    rw [Nat.add_mul (s*i) 10] at eq
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h
  rw [hu,Nat.add_mul,Nat.add_mul,Nat.add_mul (s*i) 10] at eq
  have e : t+u*B=z+B := by omega
  refine ⟨u,?_,hu,e⟩
  apply Classical.byContradiction
  intro h
  have b := Nat.mul_le_mul_right B (show s+1 ≤ u by omega)
  rw [Nat.add_mul,Nat.one_mul] at b
  omega

theorem take (h : Carry d g (n+2) x y a c) (lead : first=true → Start g n x y) :
    ∃ u v, Move first g a c (edges n x) (edges (n+g) y) u v ∧
      Carry d g n (center 1 n x) (center 1 (n+g) y) u v := by
  obtain ⟨grow,cap,sm,fit,high,low,eq⟩ := h
  obtain ⟨pe,b⟩ := peel cap sm
  let q := edges n x
  let v := (q+c)/10
  have vb : v ≤ 1 := by unfold v q; omega
  have rem := congrArg (· % 10) eq
  rw [pe,Nat.pow_succ 10 n,Nat.pow_succ 10 (n+1)] at rem
  simp [Nat.add_mod,Nat.mul_mod] at rem
  have bot : q+c=y%10+10*v := by
    have r : (q+c)%10=y%10 := by simpa [q,Nat.add_mod,Nat.mul_mod] using rem
    exact (Nat.mod_add_div (q+c) 10).symm.trans (by rw [r])
  let t := key 10 d n (center 1 n x)+v
  let i := y/10^(n+g+1)
  have l : n ≤ 2^d := by omega
  have tiny : t < 2*10^n := by
    have := sum_bound (x:=center 1 n x) l smaller
    unfold t
    omega
  have ok : center 1 (n+g) y < 10^g*10^n := by
    rw [← Nat.pow_add,Nat.add_comm g n]
    exact smaller
  have e : (q+10*a)*10^n+t=center 1 (n+g) y+(10^g*i+10)*10^n := by
    have part := partition (n+g) y
    change y=(i*10^(n+g)+_)*10+_ at part
    rw [Nat.pow_add, Nat.mul_comm (10^n), ← Nat.mul_assoc,Nat.mul_comm i] at part
    rw [pe,Nat.mul_add,Nat.mul_one,Nat.pow_succ 10 (n+1),Nat.pow_succ 10 n,
        ← Nat.mul_assoc a,← Nat.mul_assoc a,← Nat.mul_assoc (edges n x)] at eq
    rw [Nat.add_mul,Nat.add_mul, Nat.mul_comm 10 a,Nat.mul_assoc a,Nat.mul_comm 10 (10^n),
        ← Nat.mul_assoc a]
    unfold q t at ⊢
    unfold q at bot
    omega
  obtain ⟨u,ub,hq,he⟩ := balance ok tiny e
  refine ⟨u,v,⟨b,ub,vb,i,y%10,?_,Nat.mod_lt _ (by decide),rfl,bot,hq,lead⟩,
    grow,l,smaller,smaller,ub,vb,?_⟩
  · exact top (n:=n+g) (by rwa [show n+g+2=n+2+g by omega])
  · unfold t at he
    omega

theorem trim (h : Carry d g (w+n+w) x y a c) :
    ∃ u v, Carry d g n (center w n x) (center w (n+g) y) u v := by
  induction w generalizing x y a c with
  | zero =>
    simp only [Nat.zero_add,Nat.add_zero] at h
    exact ⟨a,c,by simpa only [center,Nat.pow_zero,Nat.div_one,
      Nat.mod_eq_of_lt h.small,Nat.mod_eq_of_lt h.fit] using h⟩
  | succ w ih =>
    rw [show w+1+n+(w+1)=w+n+w+2 by omega] at h
    obtain ⟨u,v,_,h'⟩ := take (first:=false) h (by simp)
    have r := ih h'
    rw [shrink,show w+n+w+g=w+(n+g)+w by omega,shrink] at r
    exact r

theorem near (h : Carry d g n x y a c) :
    Shift false g a c (full n x) (full (n+g) y) := by
  induction n using CenterParents.pairs generalizing x y a c with
  | zero =>
    obtain ⟨l,_,sx,sy,_,_,e⟩ := h
    have ex : x=0 := by omega
    rw [ex,emptyKey] at e
    rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
    · exact Shift.empty (by omega)
    · exact Shift.grow (by omega) sy
  | one =>
    obtain ⟨l,_,sx,sy,_,_,e⟩ := h
    rw [singleKey _ sx,Nat.mul_comm a] at e
    rcases (show g=0 ∨ g=1 by omega) with rfl|rfl
    · exact Shift.digit e sx sy
    · exact Shift.both e sx sy
  | more n ih =>
    obtain ⟨u,v,h',h''⟩ := take (first:=false) h (by simp)
    rw [full,show n+2+g=n+g+2 by omega,full]
    exact Shift.more h' (ih h'')

theorem far (len : 2*k ≤ n) (h : Carry d g n x y a c)
    (start : first=true → Start g (n-2) x y) :
    Shift first g a c (front k n x) (front k (n+g) y) := by
  induction k generalizing n x y a c first with
  | zero => exact Shift.openEnd
  | succ k ih =>
    obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel] at start
    obtain ⟨u,v,h',h''⟩ := take h start
    rw [front,front,show r+2+g=r+g+2 by omega,Nat.add_sub_cancel,Nat.add_sub_cancel]
    exact Shift.more h' (ih (by omega) h'' (by simp))

theorem ordinary (l : 2 ≤ n) (grow : g ≤ 1) (s : proper n x) (t : proper (n+g) y)
    (e : orbit 10 x 1 = y) :
    Carry n g n x y 1 0 ∧ Start g (n-2) x y := by
  have cap : n ≤ 2^n := Nat.le_of_lt Nat.lt_two_pow_self
  have b := CenterParents.small_step s.2
  rw [e] at b
  rw [actual cap s] at e
  refine ⟨⟨grow,cap,s.2,t.2,Nat.pow_pos (by decide),by decide,by rw [e,Nat.one_mul,Nat.add_zero]⟩,?_,?_⟩
  · have a := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0<10) (n:=n-1))).mpr
      (show 1*10^(n-1) ≤ x by rw [Nat.one_mul]; exact s.1)
    unfold edges
    rw [show n-2+1=n-1 by omega]
    omega
  · intro r
    subst g
    rw [show n-2+1+1=n by omega]
    have i := t.1
    rw [Nat.add_sub_cancel] at i
    have z := Nat.pow_pos (by decide : 0<10) (n:=n)
    exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul z).mpr b))
      ((Nat.le_div_iff_mul_le z).mpr (by rw [Nat.one_mul]; exact i))
end History
