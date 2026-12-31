import ShortCarry

namespace DecimalRead.ShortPeriod
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

open DecimalDelay (seen add out locked)

/-- f is 1 or 2 for a prescribed carry of 0 or 1, and 3 when free. -/
structure Row where
  q : List Nat
  f : Nat
  n : Nat
  w : Nat

def permits (f c : Nat) : Prop := f=3 ∨ f=c+1

def Reject (r : Row) : Prop :=
  ∀ x, 0<x → seen x r.q.length=r.q → permits r.f (upper ten x r.q.length) → bits x r.n ≠ r.w

def holds (a b : Row) (c : Nat) : Prop :=
  b.f=3 ∨ (a.q.length=b.q.length ∧
    (b.f=1 ∧ locked a.q c=true ∨ b.f=2 ∧ forced a.q c=true))

def follows (a b : Row) (c : Nat) : Prop :=
  b.q.length ≤ a.q.length ∧ (out a.q c).take b.q.length=b.q ∧
  b.n+1=a.n ∧ b.w=a.w%2^b.n ∧ holds a b c

/-- Impossible carries can be skipped. Otherwise check the first bit
and a reference to a previously certified shorter suffix. -/
def edge (a b : Row) (c i j : Nat) : Prop :=
  ¬ permits a.f c ∨ (add a.q 0 c).top ≠ a.w/2^(a.n-1) ∨ (j<i ∧ follows a b c)

instance (a b : Row) (c i j : Nat) : Decidable (edge a b c i j) := by
  unfold edge permits follows holds
  infer_instance

theorem advance {a b : Row} (ok : follows a b c)
    (hx : 0<x) (s : seen x a.q.length=a.q) (u : upper ten x a.q.length=c)
    (f : bits x a.n=a.w) (bad : Reject b) : False := by
  obtain ⟨len,pr,d,e,m⟩ := ok
  have tr := DecimalDelay.output hx a.q.length
  rw [s,u] at tr
  rw [tr.1,seen,DecimalDelay.take _ _ len] at pr
  apply bad _ (pos hx) pr
  · rcases m with h|⟨r,h⟩
    · exact Or.inl h
    right
    rw [←r]
    rcases h with ⟨hb,bit⟩|⟨hb,bit⟩
    · have p := DecimalDelay.soundLock hx a.q.length
      rw [s,u] at p
      exact hb.trans (congrArg Nat.succ (p bit).symm)
    have p := soundForced hx a.q.length
    rw [s,u] at p
    exact hb.trans (congrArg Nat.succ (p bit).symm)
  rw [e,←f,←d,bits.eq_2,Nat.add_comm,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (bounded _ _)]

theorem takeEdge {a b : Row} (ok : edge a b c i j) (size : 0<a.n)
    (hx : 0<x) (s : seen x a.q.length=a.q) (u : upper ten x a.q.length=c)
    (v : permits a.f (upper ten x a.q.length)) (f : bits x a.n=a.w)
    (ih : j<i → Reject b) : False := by
  have z := DecimalDelay.columns hx 0 a.q.length
  rw [Nat.zero_add,show lower ten x 0=0 from rfl,u] at z
  have g : (add a.q 0 c).top=G x := by rw [←s,seen,z]
  have t := Pulse.firstBits x (show 1≤a.n by omega)
  have h : bits x 1=G x := by simp [bits]
  rw [f,h,←g] at t
  rw [u] at v
  obtain ⟨jlt,child⟩ := (ok.resolve_left (not_not_intro v)).resolve_left (by rw [t]; simp)
  exact advance child hx s u f (ih jlt)

def unpack (v : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => v%32 :: unpack (v/32) n

/-- Each 58-bit row gives two references, a carry test, a bit length,
a number of sums and up to five sums (outside first). -/
def get (data i : Nat) : Nat := (data >>> (58*i)) % 288230376151711744

def row (data w i : Nat) : Row :=
  let v := get data i
  let n := v/16777216%64
  ⟨unpack (v/8589934592) (v/1073741824%8),v/4194304%4,n,w%2^n⟩

def audit (data w i : Nat) : Bool :=
  let a := row data w i
  let j := get data i % 2048
  let k := get data i / 2048 % 2048
  decide (0<a.n) && decide (edge a (row data w j) 0 i j) && decide (edge a (row data w k) 1 i k)

theorem certified (h : each n (audit d w)=true) (hin : i<n) : Reject (row d w i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro x hx s u f
    have z := extract h hin
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at z
    rcases Middle.bit ten (n:=x) (j:=(row d w i).q.length) with b|b
    · exact takeEdge z.1.2 z.1.1 hx s b u f (fun p => ih _ p (Nat.lt_trans p hin))
    exact takeEdge z.2 z.1.1 hx s b u f (fun p => ih _ p (Nat.lt_trans p hin))

end DecimalRead.ShortPeriod
