import PalRoute

/-! A finite automaton for testing whether 3y reversed is 5y.
Read y from the left and append two zero bits. The 3y stream is
delayed by two input digits and the 5y stream is read from the right. -/
namespace TriplePal
open PowerBases PowerCuts RadixShift
set_option maxHeartbeats 2200000
variable {a : Nat} {x y : List Nat}

structure State where
  p : Nat
  q : Nat
  c : Nat
  v : Nat
  deriving DecidableEq, Repr

def root : State := ⟨0,0,0,0⟩

def go (s : State) (a : Nat) : Option State :=
  let u := 5*a+s.v
  let k := 2*s.c + u%2
  if a<2 ∧ 3*s.p ≤ k ∧ k ≤ 3*s.p+2 then
    some ⟨s.q,a,k-3*s.p,u/2⟩
  else none

def scan (s : State) : List Nat → Bool
  | [] => decide (s=root)
  | a::xs => match go s a with
    | none => false
    | some z => scan z xs

def link (s : State) (x y : List Nat) :=
  allowed 2 (s.p::s.q::x) ∧ allowed 2 y ∧ x.length=y.length ∧
    3*read (s.p::s.q::x) = 4*(s.c*2^y.length+read y) ∧
    5*read x.reverse+s.v = read y.reverse

theorem limitRead (a : allowed 2 x) : read x < 2^x.length := by
  have e := complement a
  unfold num at e
  unfold read
  omega

theorem bounds {n k i j u : Nat} (l : i < u) (r : j < 4*u)
    (e : 3*j + 4*(n*u) = 4*(k*u+i)) :
    n ≤ k ∧ k ≤ n+2 ∧ 3*j = 4*((k-n)*u+i) := by
  have le : n ≤ k := by
    apply Classical.byContradiction
    intro z
    have a := Nat.mul_le_mul_right u (by omega : k+1 ≤ n)
    rw [Nat.add_mul,Nat.one_mul] at a
    omega
  have big : k ≤ n+2 := by
    apply Classical.byContradiction
    intro z
    have a := Nat.mul_le_mul_right u (by omega : n+3 ≤ k)
    rw [Nat.add_mul] at a
    omega
  refine ⟨le,big,?_⟩
  have m := Nat.mul_le_mul_right u le
  rw [Nat.sub_mul]
  omega

theorem follow {s : State} (h : link s x y) (c : s.c ≤ 2) : scan s x = true := by
  induction x generalizing s y with
  | nil =>
    obtain ⟨ok,_,l,e,f⟩ := h
    have v : y=[] := by simpa using l.symm
    subst y
    cases s
    simp [read,PowerBases.read,allowed] at ok e f c
    simp [scan,root]
    omega
  | cons a x ih =>
    cases y with
    | nil => simp [link] at h
    | cons d y =>
      obtain ⟨ok,v,l,e,f⟩ := h
      have o : allowed 2 (s.q::a::x) := fun i m => ok i (List.mem_cons_of_mem _ m)
      have z : allowed 2 y := fun i m => v i (List.mem_cons_of_mem _ m)
      have hd : d<2 := v d (by simp)
      have ha : a<2 := o a (by simp)
      have k : x.length=y.length := by simpa using l
      have lo := limitRead z
      have up : read (s.q::a::x) < 4*2^y.length := by
        have := limitRead o
        rw [List.length_cons,List.length_cons,k,Nat.pow_succ',Nat.pow_succ'] at this
        omega
      have eq : 3*read (s.q::a::x) + 4*((3*s.p)*2^y.length) =
          4*((2*s.c+d)*2^y.length+read y) := by
        change 3*(s.p*2^(x.length+2)+read (s.q::a::x)) =
          4*(s.c*2^(y.length+1)+(d*2^y.length+read y)) at e
        rw [k,Nat.pow_add,Nat.pow_succ] at e
        grind -verbose
      obtain ⟨left,right,rest⟩ := bounds lo up eq
      have fx : 5*(read x.reverse*2+a)+s.v = read y.reverse*2+d := by
        unfold read at f ⊢
        simpa [List.reverse_cons,readAppend,PowerBases.read] using f
      have bit : (5*a+s.v)%2=d := by omega
      let t : State := ⟨s.q,a,2*s.c+d-3*s.p,(5*a+s.v)/2⟩
      have edge : go s a=some t := by simp [go,t,ha,bit,left,right]
      rw [scan,edge]
      exact ih (s:=t) (y:=y) ⟨o,z,k,rest,by unfold t; simp; omega⟩ (by unfold t; simp; omega)

theorem accepted (p : allowed 2 x) (q : allowed 2 y) (k : x.length+2=y.length)
    (a : 3*read x=read y) (c : 5*read x.reverse=read y.reverse) :
    scan root (x++[0,0]) = true := by
  apply follow (y:=y) _ (by decide)
  unfold link root
  refine ⟨?_,q,?_,?_,?_⟩
  · simp [allowed] at p ⊢
    grind
  · simpa using k
  · simp [read,PowerBases.read,readAppend] at a ⊢
    omega
  · simpa [read,PowerBases.read] using c

end TriplePal
