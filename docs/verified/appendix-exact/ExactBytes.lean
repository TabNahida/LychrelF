import ExactScan

/-! A single kernel computation checks all twelve byte inequalities.
No packing invariant on the input numbers is needed. -/
namespace FourPhase.Prefix.Exacts

def rep (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a + 256*rep a n

def clean (n x : Nat) := x &&& rep 127 n

theorem rep_rem {a : Nat} (h : a < 256) (n : Nat) : rep a (n+1)%256 = a := by
  rw [rep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem rep_tail {a : Nat} (h : a < 256) (n : Nat) : rep a (n+1)/256 = rep a n := by
  rw [rep,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add]

theorem clean_succ (n x : Nat) : clean (n+1) x = x%128 + 256*clean n (x/256) := by
  have u : clean (n+1) x%256 = x%128 := by
    unfold clean
    rw [show 256=2^8 by decide,Nat.and_mod_two_pow,show 2^8=256 by decide,
        rep_rem (by decide),show 127=2^7-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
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

theorem simultaneous {a x y n : Nat} (ha : a ≤ 2)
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
      have e : (x%128 + 256*clean n (x/256) + (128+a + 256*rep (128+a) n) -
                (y%128 + 256*clean n (y/256)))/256 =
                clean n (x/256) + rep (128+a) n - clean n (y/256) := by omega
      rw [e] at v
      exact v

theorem down {x y : Nat} (ok : below x y = true) {i : Nat} (hi : i < 12) :
    lane y i ≤ lane x i := by
  exact simultaneous (n:=12) (x:=x) (y:=y) (a:=0) (by decide) (Nat.beq_eq.mp ok) hi

theorem rounded {n i : Nat} (h : i < n) (x : Nat) :
    lane x i ≤ lane (x ||| rep 1 n) i ∧ lane (x ||| rep 1 n) i % 2 = 1 := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have r : rep 1 (n+1)%128 = 1 := by rw [rep]; omega
      rw [lane,lane,show 128=2^7 by decide,Nat.or_mod_two_pow,show 2^7=128 by decide,r]
      have test : (List.range 128).all (fun t => decide (t ≤ t ||| 1 ∧ (t ||| 1)%2=1)) = true :=
        by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp test (x%128) (List.mem_range.mpr (by omega)))
    | succ i =>
      rw [lane,lane,show 256=2^8 by decide,Nat.or_div_two_pow,show 2^8=256 by decide,
          rep_tail (by decide)]
      exact ih (by omega) _

theorem quick {x y : Nat} (ok : fast x y = true) {i : Nat} (hi : i < 12) (e : Nat) :
    step (lane x i) (lane y i) e := by
  have z := simultaneous (n:=12) (x:=x) (y:=y ||| rep 1 12) (a:=2)
    (by decide) (Nat.beq_eq.mp ok) hi
  obtain ⟨u,v⟩ := rounded hi y
  exact ⟨by omega,fun h p => by omega⟩

theorem plus {x z g : Nat} (ok : paid x z g = true) {i : Nat} (hi : i < 12) :
    step (lane x i) (lane (z/2) i) (z%2+2*g) := by
  rcases Bool.or_eq_true_iff.mp ok with a|b
  · exact quick a hi _
  · exact of_decide_eq_true (List.all_eq_true.mp b i (List.mem_range.mpr hi))

#print axioms FourPhase.Prefix.Exacts.rounded
#print axioms FourPhase.Prefix.Exacts.quick
#print axioms FourPhase.Prefix.Exacts.simultaneous
#print axioms FourPhase.Prefix.Exacts.down
#print axioms FourPhase.Prefix.Exacts.plus
end FourPhase.Prefix.Exacts
