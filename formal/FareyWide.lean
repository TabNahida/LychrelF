import FareyTwo

/-! Explicit endpoints, alternating low words and literal carry states. -/
namespace Ribbon.Farey
open Overlap
set_option maxHeartbeats 8000000

variable {b v m n a z : Nat} {X Y P : Word}

theorem Can.take (h : Can b a v m) (e : n≤m) : Can b a v n := by
  obtain ⟨L,H,c,d,x,y,l,r,f⟩ := h
  exact ⟨L,H,c,d,x,y,l,r,fun i t => f i (by omega)⟩

def alt (a z : Nat) : Word := fun i => if i%2=0 then a else z
def repeatAt (v : Nat) (Y : Word) : Word := fun i => Y (i%v)

theorem alternating (e : a≠z) : Primitive (alt a z) 2 := by
  constructor
  · intro i;unfold alt;rw [Nat.add_mod_right]
  intro t h
  have p := h 0
  simp [alt] at p
  omega

theorem markLast (hv : 0<v) {j : Nat} (hj : j<v)
    (single : ∀ i,i<v → Y i=Y j → i=j) : Primitive (repeatAt v Y) v := by
  constructor
  · intro i;unfold repeatAt;rw [Nat.add_mod_right]
  intro t p
  have e := p j
  unfold repeatAt at e
  rw [Nat.mod_eq_of_lt hj] at e
  have x := single _ (Nat.mod_lt _ hv) e
  have f := Nat.mod_add_div (j+t) v
  rw [x] at f
  exact ⟨(j+t)/v,by omega⟩

def col (b x y p r : Nat) :=
  x+b*(r/2)+r%2=y+b*(p%2)+p/2 ∧ p/2≤x+b*(r/2) ∧ x+b*(r/2)≤2*(b-1)+p/2

def lowBit (n : Nat) := decide (n/2=1)
def highBit (n : Nat) := decide (n%2=1)

theorem lo (e : a<4) : (lowBit a).toNat=a/2 := by
  rcases show a=0 ∨ a=1 ∨ a=2 ∨ a=3 by omega with rfl|rfl|rfl|rfl <;> decide
theorem hi (a : Nat) : (highBit a).toNat=a%2 := by
  unfold highBit;rcases Nat.mod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide

theorem supply (dx : Digits b X) (dy : Digits b Y) (x : Primitive X a) (y : Primitive Y v)
    (f : ∀ i, P i<4) (g : ∀ i,i<m → col b (X i) (Y i) (P i) (P (i+1))) :
    Can b a v m := by
  refine ⟨X,Y,fun i => lowBit (P i),fun i => highBit (P i),dx,dy,x,y,?_⟩
  intro i t
  simp only [Column,lo (f _),hi]
  exact g i t

/-- The word 0011(b-1) followed by repeated 10 pairs. -/
def wideWord (b i : Nat) := if i<2 then 0 else if i<4 then 1 else if i=4 then b-1 else i%2
def wideState (v i : Nat) :=
  if i<5 then (i+1)%3 else if i≤v then 1+i%2 else if i=v+4 then 1 else 0

theorem wideStep (hb : 4≤b) (hv : 5≤v) (odd : v%2=1) (i : Nat) (e : i<v+4) :
    col b (alt 0 1 i) (repeatAt v (wideWord b) i) (wideState v i) (wideState v (i+1)) := by
  unfold repeatAt
  by_cases s : i<5
  · rw [Nat.mod_eq_of_lt (by omega)]
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with
      rfl|rfl|rfl|rfl|rfl <;>
      simp [alt,wideWord,wideState,col,show 5≤v from hv] <;> omega
  by_cases f : i<v
  · rw [Nat.mod_eq_of_lt f]
    have w : wideWord b i=i%2 := by unfold wideWord;(repeat' split) <;> omega
    rw [w,show wideState v i=1+i%2 by unfold wideState;(repeat' split) <;> omega,
      show wideState v (i+1)=1+(i+1)%2 by unfold wideState;(repeat' split) <;> omega]
    rcases Nat.mod_two_eq_zero_or_one i with r|r <;>
      rw [show (i+1)%2=1-i%2 by omega] <;> simp [alt,r,col] <;> omega
  have z : i%v=i-v := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [z]
  have cur : wideState v i=if i=v then 2 else 0 := by
    unfold wideState
    repeat' split
    all_goals omega
  have nxt : wideState v (i+1)=if i=v+3 then 1 else 0 := by
    unfold wideState
    repeat' split
    all_goals omega
  rw [cur,nxt]
  unfold wideWord alt col
  repeat' split
  all_goals simp at * <;> omega

theorem wide (hb : 4≤b) (hv : 5≤v) (odd : v%2=1) : Can b 2 v (v+4) := by
  apply supply (X:=alt 0 1) (Y:=repeatAt v (wideWord b)) (P:=wideState v)
    _ _ (alternating (by decide)) _ _ (wideStep hb hv odd)
  · intro i;unfold alt;split <;> omega
  · intro i;unfold repeatAt wideWord;(repeat' split) <;> omega
  · apply markLast (by omega) (j:=4) (by omega)
    intro i _ e
    simp [wideWord] at e
    (repeat' split at e) <;> omega
  · intro i;unfold wideState;(repeat' split) <;> omega

theorem special4 : Can 4 2 3 7 := by
  let w := fun i : Nat => if i=0 then 3 else 1
  let P := fun i : Nat => [0,1,3,2,2,0,1,3][i]?.getD 0
  have g : ∀ i : Fin 7, col 4 (alt 2 0 i.val) (repeatAt 3 w i.val)
      (P i.val) (P (i.val+1)) := by unfold col; decide +kernel
  apply supply (X:=alt 2 0) (Y:=repeatAt 3 w) (P:=P) _ _ (alternating (by decide))
    _ _ (fun i e => g ⟨i,e⟩)
  · intro i;unfold alt;split <;> decide
  · intro i;unfold repeatAt w;split <;> decide
  · apply markLast (by decide) (j:=0) (by decide)
    intro i _ e;simp [w] at e;exact e
  · intro i
    by_cases l : i<8
    · exact (show ∀ i : Fin 8,P i.val<4 by decide +kernel) ⟨i,l⟩
    unfold P
    rw [List.getElem?_eq_none (by simp;omega)];decide

theorem small3 (hb : 5≤b) : Can b 2 3 5 := by
  let w := fun i : Nat => if i=2 then b-1 else 1
  let P := fun i : Nat => if i≤2 then i else if i=3 then 2 else if i=4 then 1 else 3
  refine supply (X:=alt 0 1) (Y:=repeatAt 3 w) (P:=P) ?_ ?_ (alternating (by decide)) ?_ ?_ ?_
  · intro i;unfold alt;split <;> omega
  · intro i;unfold repeatAt w;split <;> omega
  · apply markLast (by decide) (j:=2) (by decide)
    intro i _ e;simp [w] at e;omega
  · intro i;unfold P;(repeat' split) <;> omega
  · intro i e
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl <;>
      simp [P,alt,repeatAt,w,col] <;> omega

theorem wideExact (hb : 4≤b) (hv : 3≤v) (odd : v%2=1) :
    Can b 2 v m ↔ m≤if v=3 ∧ 5≤b then 5 else v+4 := by
  constructor
  · rintro ⟨X,Y,c,d,dx,_,p,q,h⟩
    split
    · rename_i e
      obtain ⟨rfl,f⟩ := e
      exact threeAlt f p q.1 dx h
    exact largeAlt hb odd p q.1 dx h
  intro h
  by_cases e : v=3
  · subst v
    by_cases f : 5≤b
    · exact (small3 f).take (by simpa [f] using h)
    have : b=4 := by omega
    exact this.symm ▸ special4.take (by simpa [f] using h)
  exact (wide hb (by omega) odd).take (by simpa [e] using h)

#print axioms wideExact
end Ribbon.Farey
