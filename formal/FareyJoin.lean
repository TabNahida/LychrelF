import FareyWalk

/-! Joining the ends and proving that a maximal match has the
prescribed least period even though the finite test never requires it. -/
namespace Ribbon.Farey.Alt
open Overlap
set_option maxHeartbeats 6000000

variable {a b i j k n r s t x y u v m : Nat} {p q h f g z : State}
    {P Q T : Path} {Y : Word}

def Film (m a b : Nat) (Y : Word) (P : Path) :=
  ∀ i, i<m → Line 3 (Y i) (alt a b i) (P i) (P (i+1))

theorem plus (odd : v%2=1) (a b i : Nat) : alt a b (i+v)=alt b a i := by
  unfold alt;split <;> split <;> omega

theorem twice (a b i v : Nat) : alt a b (i+2*v)=alt a b i := by
  unfold alt;rw [show (i+2*v)%2=i%2 by omega]

theorem necessary (odd : v%2=1) (dy : Digits 3 Y) (py : Period Y v)
    (e : Film m a b Y P) (l : 2*v+r≤m) :
    matchAt v r a b (P 0) (P v) (P (2*v))=true := by
  have t : Fits v r a b Y P (fun i => P (i+v)) (fun i => P (i+2*v)) := by
    intro i f
    refine ⟨dy i,e i (by omega),?_,?_⟩
    · have k := e (i+v) (by omega)
      rw [py i,plus odd,show i+v+1=i+1+v by omega] at k
      exact k
    intro w
    have k := e (i+2*v) (by omega)
    rw [twice,show i+2*v=i+v+v by omega,py,py,
        show i+v+v+1=i+1+2*v by omega,show i+v+v=i+2*v by omega] at k
    exact k
  simpa only [matchAt,Nat.zero_add,show v+v=2*v by omega] using hit t

theorem cap (ha : a<3) (hb : b<3) (ne : a≠b) (odd : v%2=1)
    (dy : Digits 3 Y) (py : Period Y v) (e : Film m a b Y P) :
    m≤2*v+extra v := by
  have n : (⟨a,ha⟩ : Fin 3)≠⟨b,hb⟩ := fun f => ne (congrArg Fin.val f)
  by_cases l : m≤2*v+extra v
  · exact l
  by_cases sm : v=1
  · subst v
    have eq : (fun _ => Y 0)=Y := by
      funext i;rw [←periodic_mod py i,show i%1=0 by omega]
    have k := smallOne _ _ n ⟨Y 0,dy 0⟩ (P 0)
    rw [eq] at k
    have z : 4≤m := by rw [show extra 1=1 by decide] at l;omega
    rw [follows (a:=a) (b:=b) (P:=P) dy (fun i (t : i<4) => e i (by omega))] at k
    contradiction
  by_cases sm3 : v=3
  · subst v
    have eq : three (Y 0) (Y 1) (Y 2)=Y := by
      funext i
      rw [←periodic_mod py i]
      unfold three
      rcases show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega with r|r|r <;> rw [r] <;> rfl
    have k := smallThree _ _ n ⟨Y 0,dy 0⟩ ⟨Y 1,dy 1⟩ ⟨Y 2,dy 2⟩ (P 0)
    rw [eq] at k
    have z : 10≤m := by rw [show extra 3=3 by decide] at l;omega
    rw [follows (a:=a) (b:=b) (P:=P) dy (fun i (t : i<10) => e i (by omega))] at k
    contradiction
  have f := (outcome (by omega) odd).2 sm3 _ _ n (P 0) (P v) (P (2*v))
  rw [necessary odd dy py e (by omega)] at f
  contradiction

def join (v : Nat) (P Q T : Path) : Path := fun i =>
  if i<v then P i else if i<2*v then Q (i-v) else T (i-2*v)

theorem joined (odd : v%2=1) (k : r≤v) (e : Fits v r a b Y P Q T)
    (x : P v=Q 0) (y : Q v=T 0) :
    Film (2*v+r) a b (repeatAt v Y) (join v P Q T) := by
  have fst (i) (l : i≤v) : join v P Q T i=P i := by
    by_cases s : i<v
    · simp [join,s]
    have : i=v := by omega
    simp [join,this,show v<2*v by omega,x]
  have snd (i) (l : i≤v) : join v P Q T (i+v)=Q i := by
    by_cases s : i<v
    · simp [join,show ¬i+v<v by omega,show i+v<2*v by omega]
    have : i=v := by omega
    simp [join,this,show v+v=2*v by omega,show ¬2*v<v by omega,y]
  have last (i) : join v P Q T (i+2*v)=T i := by
    simp [join,show ¬i+2*v<v by omega,show ¬i+2*v<2*v by omega]
  intro i l
  unfold repeatAt
  by_cases d : i<v
  · rw [fst _ (by omega),fst _ (by omega),Nat.mod_eq_of_lt d]
    exact (e i d).2.1
  by_cases f : i<2*v
  · let j := i-v
    have s : j<v := by unfold j;omega
    have w : i=j+v := by unfold j;omega
    rw [w,Nat.add_mod_right,Nat.mod_eq_of_lt s,plus odd,snd _ (by omega),
      show j+v+1=j+1+v by omega,snd _ (by omega)]
    exact (e j s).2.2.1
  let j := i-2*v
  have t : j<r := by unfold j;omega
  have s : j<v := by omega
  have w : i=j+2*v := by unfold j;omega
  rw [w,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt s,twice,last,
    show j+2*v+1=j+1+2*v by omega,last]
  exact (e j s).2.2.2 t

theorem gcdPeriod (hv : 0<v) (p : Period Y v) (q : Period Y t) :
    Period Y (Nat.gcd v t) := by
  intro i
  let P := fun j => Y j=Y i
  have g := movesGcd (P:=P) hv (fun j h => (p j).symm.trans h)
    v t (fun j h => (p j).trans h) (fun j h => (q j).trans h)
  exact g i rfl

theorem bestPrimitive (ha : a<3) (hb : b<3) (ne : a≠b) (odd : v%2=1)
    (dy : Digits 3 Y) (py : Period Y v) (e : Film (2*v+extra v) a b Y P) :
    Primitive Y v := by
  refine ⟨py,?_⟩
  intro t q
  have pos : 0<v := by omega
  have dv := Nat.gcd_dvd_left v t
  have o : (Nat.gcd v t)%2=1 := by
    by_cases l : 2 ∣ Nat.gcd v t
    · have := Nat.dvd_trans l dv;omega
    omega
  have z := cap ha hb ne o dy (gcdPeriod pos py q) e
  have g := Nat.le_of_dvd pos dv
  unfold extra at z
  have eq : v=Nat.gcd v t := by split at z <;> split at z <;> omega
  rw [eq]
  exact Nat.gcd_dvd_right v t

end Ribbon.Farey.Alt
