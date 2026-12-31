import ShortBound

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- Ordinary finite-word period of the first n width changes. -/
def Period (x p n : Nat) := ∀ i, i+p<n → G (O x i)=G (O x (i+p))

def Least (x p n : Nat) := 0<p ∧ Period x p n ∧ ∀ q, 0<q → q<p → ¬ Period x q n

theorem bitAt (x : Nat) (i : Nat) (h : i<p) :
    G (O x i) = bits x p / 2^(p-1-i) % 2 := by
  have a := slice x (show p-1-i+1≤p by omega)
  rw [show p-(p-1-i+1)=i by omega] at a
  simpa [bits] using a.symm

theorem reduction (hp : 0<p) (r : Period x p n) (hi : i<n) :
    G (O x i)=G (O x (i%p)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<p
    · rw [Nat.mod_eq_of_lt h]
    have a := r (i-p) (by omega)
    rw [Nat.sub_add_cancel (by omega : p≤i)] at a
    rw [←a,ih (i-p) (by omega) (by omega),Nat.mod_eq_sub_mod (by omega : p≤i)]

theorem based (hp : 0<p) (r : Period x p n) : Matches x p (bits x p) n := by
  intro i hi
  rw [reduction hp r hi]
  exact bitAt x _ (Nat.mod_lt _ hp)

theorem rotation (r : Period x p n) (hi : i≤p) (room : 2*p≤n) :
    bits (O x i) p = bits x p / 2^(p-i) + bits x p % 2^(p-i) * 2^i := by
  have u : Same G x (O x p) i := by
    intro j hj
    rw [shift,Nat.add_comm p j]
    exact r j (by omega)
  have a := Pulse.cut (O x i) (p-i) i
  rw [Nat.sub_add_cancel hi,shift,Nat.add_sub_of_le hi,←bits_eq u] at a
  have v := slice (n:=p) (i:=0) (k:=p-i) x (by omega)
  rw [Nat.zero_add,show p-(p-i)=i by omega,Nat.pow_zero,Nat.div_one] at v
  rw [a,Pulse.firstBits _ hi,v,Nat.add_comm]

theorem isPrimitive (r : Least x p n) (room : 2*p≤n) :
    primitive p (bits x p)=true := by
  have all (j : Nat) (hj : j≤p-1) : each j (fun i =>
      bits x p/2^(i+1) + bits x p%2^(i+1)*2^(p-(i+1)) != bits x p)=true := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [each,Bool.and_eq_true,bne_iff_ne]
      refine ⟨?_,ih (by omega)⟩
      intro same
      have hp := r.1
      let d := p-(j+1)
      have d0 : 0<d := by unfold d; omega
      have dp : d<p := by unfold d; omega
      have b := rotation r.2.1 (Nat.le_of_lt dp) room
      rw [show p-d=j+1 by unfold d; omega] at b
      have e : bits (O x d) p = bits x p := b.trans same
      apply r.2.2 d d0 dp
      intro i hi
      have rev : Period (O x d) p (n-d) := by
        intro l hl
        rw [shift,shift,←Nat.add_assoc]
        exact r.2.1 _ (by omega)
      have h1 := based hp r.2.1 i (by omega)
      have h2 := based hp rev i (by omega)
      rw [e,shift,Nat.add_comm d i] at h2
      exact h1.trans h2.symm
  exact all _ (Nat.le_refl _)

theorem bound (h : Maximum p t) (a : 2*p≤n) (hx : 0<x) (r : Least x p n) :
    n≤t := h.1 _ _ _ hx (bounded _ _) (isPrimitive r a) (based r.1 r.2.1)

theorem short_list (hx : 0<x) (r : Least x p n) (length : 41≤n) (small : p≤10) :
    p=2 ∨ p=4 ∨ p=7 ∨ p=9 := by
  have := r.1
  have f {u : Nat} (h : Maximum p u) : n≤u := bound h (by omega) hx r
  have e : p=1 ∨ p=3 ∨ p=5 ∨ p=6 ∨ p=8 ∨ p=10 ∨ p=2 ∨ p=4 ∨ p=7 ∨ p=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|q
  · have := f constant; omega
  · have := f best3; omega
  · have := f best5; omega
  · have := f best6; omega
  · have := f best8; omega
  · have := f best10; omega
  exact q

end DecimalRead.ShortPeriod
