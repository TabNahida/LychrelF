import RimNeighbors

/-! The alternating residue gives every digit and carry of a two-row path. -/
namespace Rim.Near
set_option maxHeartbeats 6000000
variable {k i : Nat} {a : Int}

def ell (k : Nat) (a : Int) (i : Nat) :=
  if i%2 = 0 then num k a i else modl k a - num k a i

def bit (k : Nat) (a : Int) (i : Nat) : Int :=
  if modl k a < 2*ell k a i then 1 else 0

def prev (k : Nat) (a : Int) (i : Nat) : Int := bit k a (i-1)

def off (k : Nat) (a : Int) (i : Nat) :=
  (ell k a i - 5 - 2*bit k a i + prev k a i)/2

theorem good (hk : 6 ≤ k) (ha : a=3 ∨ a=5) :
    62 ≤ radix k a ∧ modl k a = 2*radix k a+7 := by
  have := sizes hk
  unfold radix modl
  omega

theorem bits (k : Nat) (a : Int) (i : Nat) : bit k a i = 0 ∨ bit k a i = 1 := by
  unfold bit; split <;> omega

theorem ellRule (hk : 6 ≤ k) (ha : a=3 ∨ a=5) (hi : i < 2*k-1) :
    ell k a (i+1) + 2*ell k a i =
      modl k a + (if bit k a i = 1 then modl k a else 0) := by
  have h := (bands hk ha (Nat.le_of_lt hi)).2 hi
  unfold bit ell
  rw [nextNum hk ha hi]
  split at h <;> (repeat' split) <;> omega

theorem matchBit (hk : 6 ≤ k) (hi : i < 2*k-1) : bit k 3 i = bit k 5 i := by
  have a := (bands hk (a:=3) (.inl rfl) (Nat.le_of_lt hi)).2 hi
  have b := (bands hk (a:=5) (.inr rfl) (Nat.le_of_lt hi)).2 hi
  unfold bit ell
  by_cases p : above k i <;> simp only [p, ite_true, ite_false] at a b <;> (repeat' split) <;> omega

theorem zero (hk : 6 ≤ k) (ha : a=3 ∨ a=5) :
    bit k a 0 = 0 ∧ bit k a 1 = 1 ∧ off k a 1 = radix k a-3 := by
  have := good hk ha
  have e : ell k a 0 = 3 := by simp [ell,num,show 0<k by omega]
  have f : ell k a 1 = modl k a-6 := by simp [ell,num,show 1<k by omega]
  unfold off prev bit
  rw [Nat.sub_self,e,f]
  (repeat' split) <;> omega

theorem band (hk : 6 ≤ k) (ha : a=3 ∨ a=5) (hi : 1 ≤ i) (endp : i ≤ 2*k-1) :
    1 ≤ off k a i ∧ off k a i ≤ radix k a-3 ∧
    2*off k a i = ell k a i - 5 - 2*bit k a i + prev k a i := by
  have p := good hk ha
  have h := ellRule hk ha (i := i-1) (by omega)
  rw [show i-1+1=i by omega] at h
  have r := bits k a i
  have c := bits k a (i-1)
  by_cases t : i=1
  · subst i
    have f : ell k a 1 = modl k a-6 := by simp [ell,num,show 1<k by omega]
    have := zero hk ha
    unfold prev
    rw [Nat.sub_self]
    omega
  have l : 9 ≤ ell k a i ∧ ell k a i + 9 ≤ modl k a := by
    have := (bands hk ha endp).1 (by omega)
    unfold ell
    split <;> omega
  unfold off prev
  split at h <;> omega

end Rim.Near
