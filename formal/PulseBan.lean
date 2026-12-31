import DecimalDawn

namespace DecimalRead.Pulse
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen block add out)

/-- The sums in q, read from the outside, preclude the m growth bits w. -/
def Ban (q : List Nat) (m w : Nat) : Prop :=
    ∀ x, 0<x → seen x q.length=q → bits x m ≠ w

theorem stop : Ban [] 0 1 := by
  intro x _ _
  exact Nat.zero_ne_one

/-- Either the current growth bit already differs, or the next
prefix is covered by the smaller proof with the required suffix. -/
def valid (q : List Nat) (c m w : Nat) (a : List Nat) (k v : Nat) : Prop :=
  (add q 0 c).top ≠ w / 2^m ∨
  (a.length ≤ q.length ∧ (out q c).take a.length=a ∧ k=m ∧ v=w%2^m)

instance (q a : List Nat) (c k m v w : Nat) : Decidable (valid q c m w a k v) := by
  unfold valid
  infer_instance

theorem move {q a : List Nat} (pa : Ban a k v) (ok : valid q c m w a k v)
    (hx : 0<x) (s : seen x q.length=q) (bit : upper ten x q.length=c)
    (record : bits x (m+1)=w) : False := by
  have g : (add q 0 c).top = G x := by
    have z := DecimalDelay.columns hx 0 q.length
    rw [Nat.zero_add, show lower ten x 0=0 from rfl, bit] at z
    rw [←s,seen,z]
  have lt := bounded (T x) m
  have hd : w/2^m=G x := by
    rw [←record,bits.eq_2,Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt lt,Nat.zero_add]
  have tl : w%2^m=bits (T x) m := by
    rw [←record,bits.eq_2,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  obtain ⟨size,ha,rfl,rfl⟩ := ok.resolve_left (by rw [hd,g]; simp)
  have tr := DecimalDelay.output hx q.length
  rw [s,bit] at tr
  rw [tr.1,seen,DecimalDelay.take _ _ size] at ha
  exact pa _ (pos hx) ha tl.symm

theorem fork {q a b : List Nat} {l : Nat} (p : Ban a k u) (r : Ban b l v)
    (ok : valid q 0 m w a k u ∧ valid q 1 m w b l v) : Ban q (m+1) w := by
  intro x hx s f
  rcases Middle.bit ten (n:=x) (j:=q.length) with g|g
  · exact move p ok.1 hx s g f
  · exact move r ok.2 hx s g f

def Under (q : List Nat) (m w : Nat) : Prop :=
    ∀ x, 0<x → Visit x → G x=1 → seen x q.length=q → bits x m ≠ w

theorem leaf {q : List Nat} (p : Ban q m w) : Under q m w :=
  fun x hx _ _ => p x hx

theorem combine {q : List Nat} (l : Under (q++[0]) m w) (r : Under (q++[11]) m w) :
    Under q m w := by
  intro x hx h d s
  have aux (b : Nat) (hb : pair ten x q.length=b) :
      seen x (q++[b]).length=q++[b] := by
    rw [List.length_append,List.length_singleton,seen,DecimalDelay.extend,Nat.zero_add,hb]
    unfold seen at s
    rw [s]
  rcases Back.special hx h d q.length with ha|ha
  · exact l _ hx h d (aux _ ha)
  · exact r _ hx h d (aux _ ha)

theorem first (p : Under [11] m w) (hx : 0<x) (h : Visit x) (d : G x=1) :
    bits x m ≠ w := by
  have a : pair ten x 0=11 :=
    (Back.special hx h d 0).resolve_left (Nat.ne_of_gt (sumPos hx))
  exact p _ hx h d (by simp [seen,block,a])

end DecimalRead.Pulse
