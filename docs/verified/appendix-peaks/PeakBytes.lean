import PeakScan

/-! A single kernel computation checks all twelve byte inequalities.
No packing invariant on the input numbers is needed. -/
namespace FourPhase.Prefix.Peaks

def rep (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a + 256*rep a n

def lane (x : Nat) : Nat → Nat
  | 0 => x%64
  | i+1 => lane (x/256) i

def clean (n x : Nat) := x &&& rep 63 n

theorem rep_rem {a : Nat} (h : a < 256) (n : Nat) : rep a (n+1)%256 = a := by
  rw [rep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem rep_tail {a : Nat} (h : a < 256) (n : Nat) : rep a (n+1)/256 = rep a n := by
  rw [rep,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add]

theorem clean_succ (n x : Nat) : clean (n+1) x = x%64 + 256*clean n (x/256) := by
  have u : clean (n+1) x%256 = x%64 := by
    unfold clean
    rw [show 256=2^8 by decide,Nat.and_mod_two_pow,show 2^8=256 by decide,
        rep_rem (by decide),show 63=2^6-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    omega
  have v : clean (n+1) x/256 = clean n (x/256) := by
    unfold clean
    rw [show 256=2^8 by decide,Nat.and_div_two_pow,show 2^8=256 by decide,rep_tail (by decide)]
  omega

theorem keep {n d : Nat} (h : d &&& rep 128 (n+1) = rep 128 (n+1)) :
    128 ≤ d%256 ∧ d/256 &&& rep 128 n = rep 128 n := by
  have lo := congrArg (fun x => x%256) h
  have hi := congrArg (fun x => x/256) h
  rw [show 256=2^8 by decide,Nat.and_mod_two_pow,show 2^8=256 by decide,
      rep_rem (by decide)] at lo
  rw [show 256=2^8 by decide,Nat.and_div_two_pow,show 2^8=256 by decide,
      rep_tail (by decide)] at hi
  exact ⟨Nat.le_trans (Nat.le_of_eq lo.symm) Nat.and_le_left,hi⟩

theorem simultaneous {a x y n : Nat} (ha : a ≤ 1)
    (ok : (clean n x + rep (128+a) n - clean n y) &&& rep 128 n = rep 128 n)
    {i : Nat} (hi : i < n) : lane y i ≤ lane x i + a := by
  induction n generalizing x y i with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,v⟩ := keep ok
    rw [clean_succ,clean_succ,rep] at u v
    cases i with
    | zero => simp only [lane]; omega
    | succ i =>
      rw [lane,lane]
      apply ih _ (by omega)
      have e : (x%64 + 256*clean n (x/256) + (128+a + 256*rep (128+a) n) -
                (y%64 + 256*clean n (y/256)))/256 =
                clean n (x/256) + rep (128+a) n - clean n (y/256) := by omega
      rw [e] at v
      exact v

theorem down {x y : Nat} (ok : below x y = true) {i : Nat} (hi : i < 12) :
    lane y i ≤ lane x i := by
  exact simultaneous (n:=12) (x:=x) (y:=y) (a:=0) (by decide) (Nat.beq_eq.mp ok) hi

theorem plus {x y : Nat} (ok : paid x y = true) {i : Nat} (hi : i < 12) :
    lane y i ≤ lane x i + 1 := by
  exact simultaneous (n:=12) (x:=x) (y:=y) (a:=1) (by decide) (Nat.beq_eq.mp ok) hi

#print axioms FourPhase.Prefix.Peaks.simultaneous
#print axioms FourPhase.Prefix.Peaks.down
#print axioms FourPhase.Prefix.Peaks.plus
end FourPhase.Prefix.Peaks
