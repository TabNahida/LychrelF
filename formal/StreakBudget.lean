import StreakGate

/-! From finite visit budgets to a uniform inequality. These theorems
    take the results of the two decimal graph checks as hypotheses. -/
namespace DecimalStreak
set_option maxHeartbeats 1800000

def sum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f a n + f (a+n)

variable {f p : Nat → Nat} {a n j k t : Nat}

theorem split (f : Nat → Nat) (a j k : Nat) :
    sum f a (j+1+k) = sum f a j+f (a+j)+sum f (a+j+1) k := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    rw [Nat.add_succ,sum,ih,sum]
    rw [show a+(j+1+k)=a+j+1+k by omega]
    omega

def slack (f p : Nat → Nat) (i : Nat) :=
  1+p i-(11*f i+p (i+1))

def Equal (f p : Nat → Nat) (a n : Nat) := sum (slack f p) a n=0

structure Checks (f p : Nat → Nat) : Prop where
  price : ∀ i, p i≤103
  bit : ∀ i, f i≤1
  one : ∀ i, 11*f i+p (i+1)≤1+p i
  budget : ∀ i t, Equal f p i t → sum f i t ≤ 22
  peak : ∀ i t, p i=103 → sum f i t≤12 → Equal f p i t →
      t≤101 ∧ (t=29 → sum f i t≤11) ∧ (sum f i t=12 → f (i+t)=0)

theorem balance (h : Checks f p) (a n : Nat) :
    11*sum f a n+p (a+n)+sum (slack f p) a n=n+p a := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have := h.one (a+n)
    rw [sum,sum,show a+n.succ=a+n+1 by omega]
    unfold slack at *
    omega

theorem at_left (g : Nat → Nat) (a : Nat) (h : 0<sum g a n) :
    ∃ j k, n=j+1+k ∧ sum g a j=0 ∧ 0<g (a+j) := by
  induction n with
  | zero => simp [sum] at h
  | succ n ih =>
    rw [sum] at h
    by_cases e : sum g a n=0
    · exact ⟨n,0,rfl,e,by omega⟩
    obtain ⟨j,k,eq,u,v⟩ := ih (by omega)
    exact ⟨j,k+1,by omega,u,v⟩

theorem start (h : Checks f p) (high : p a=103) (ok : Equal f p a n) :
    n≤101 ∧ (n=29 → sum f a n≤11) ∧ sum f a n+f (a+n)≤12 := by
  induction n with
  | zero =>
    have := h.bit a
    simp [sum]
    omega
  | succ n ih =>
    have z : Equal f p a n := by
      unfold Equal at *
      rw [sum] at ok
      omega
    have b : sum f a (n+1) ≤ 12 := (ih z).2.2
    obtain ⟨s,u,v⟩ := h.peak _ _ high b ok
    have := h.bit (a+(n+1))
    exact ⟨s,u,by omega⟩

theorem general (h : Checks f p) (a n : Nat) :
    sum f a n ≤ 22 + 23*sum (slack f p) a n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases e : sum (slack f p) a n=0
    · have b := h.budget a n e
      omega
    obtain ⟨j,k,z,u,v⟩ := at_left (slack f p) a (n:=n) (by omega)
    have b := h.budget a j u
    have c := h.bit (a+j)
    have t := ih k (by omega) (a+j+1)
    rw [z,split,split (slack f p)]
    omega

theorem at_price (h : Checks f p) (a n : Nat) :
    254 * sum f a n + 23 * p (a+n) ≤ 23 * (n+p a) + 22 := by
  have := balance h a n
  have := general h a n
  omega

theorem strict (h : Checks f p) (a n : Nat) :
    254 * sum f a n ≤ 23*n + 2380 := by
  have w := balance h a n
  have ub := h.price a
  by_cases high : p a=103
  · by_cases e : sum (slack f p) a n=0
    · obtain ⟨length,short,b⟩ := start h high (n:=n) e
      omega
    obtain ⟨j,k,z,u,v⟩ := at_left (slack f p) a (n:=n) (by omega)
    have b := (start h high (n:=j) u).2.2
    have c := general h (a+j+1) k
    have r1 := split f a j k
    have r2 := split (slack f p) a j k
    rw [←z] at r1 r2
    omega
  · have := general h a n
    omega

theorem inclusive (h : Checks f p) (a t : Nat) :
    254 * sum f a (t+1) ≤ 23*t + 2403 := by
  have := strict h a (t+1)
  omega

theorem after (h : Checks f p) (off : sum f 0 a=0) (n : Nat) :
    254 * sum f 0 (a+n) ≤ 23*n + 2380 := by
  have d : sum f 0 (a+n) = sum f a n := by
    induction n with
    | zero => simpa [sum] using off
    | succ n ih => rw [Nat.add_succ,sum,ih,sum,Nat.zero_add]
  rw [d]
  exact strict h a n

theorem slopes {b c d y : Nat} (rate : 23*b≤254*c)
    (endpt : 11*b≤18*c+d) (time : 18≤t)
    (bound : 254*y≤23*t+2380) : b*y≤c*t+d := by
  have last := Nat.mul_le_mul_left c time
  by_cases small : y≤11
  · have q := Nat.mul_le_mul_left b small
    rw [Nat.mul_comm b 11] at q
    rw [Nat.mul_comm c 18] at last
    omega
  have e : 254*(y-11)≤23*(t-18) := by omega
  have r := Nat.mul_le_mul_right (y-11) rate
  have s := Nat.mul_le_mul_left c e
  rw [Nat.mul_assoc,Nat.mul_assoc] at r
  rw [Nat.mul_left_comm c 254,Nat.mul_left_comm c 23] at s
  rw [Nat.mul_sub,Nat.mul_comm b 11] at r
  rw [Nat.mul_sub c t 18,Nat.mul_comm c 18] at s
  rw [Nat.mul_comm c 18] at last
  have w := Nat.mul_le_mul_left b (show 11≤y by omega)
  rw [Nat.mul_comm b 11] at w
  omega


/-- Put the initial input at index zero. Start the price sequence with
    103. For i>0 its value is the actual leaf price at time i-1. -/
def pal (x i : Nat) :=
  if Ordinary.orbit 10 x i=Ordinary.rev 10 (Ordinary.orbit 10 x i) then 1 else 0

def hits (x t : Nat) := sum (pal x) 1 t
def including (x t : Nat) := sum (pal x) 0 (t+1)

theorem decimal {x : Nat} (h : Checks (pal x) p) (t : Nat) :
    254*hits x t≤23*t+2380 ∧ 254*including x t≤23*t+2403 :=
  ⟨strict h 1 t,inclusive h 0 t⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
theorem sharp : hits 10000 18=11 ∧ including 10001 17=11 := by decide +kernel

theorem necessary {c d : Nat}
    (a : ∀ x t, 0<x → 254*hits x t ≤ 23*t+c)
    (b : ∀ x t, 0<x → 254*including x t ≤ 23*t+d) : 2380≤c ∧ 2403≤d := by
  have u := a 10000 18 (by omega)
  have v := b 10001 17 (by omega)
  have q := sharp
  omega

end DecimalStreak
