import DecimalException

/-! Actual decimal orbits with a palindrome at 27 and matching ends at 40. -/
namespace DecimalLengths
open Coded RunCertificate EndAgreement DecimalException
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def Example (n x : Nat) : Prop :=
  (10^(n-1) ≤ x ∧ x < 10^n) ∧
  Ordinary.orbit 10 x 27 = Ordinary.rev 10 (Ordinary.orbit 10 x 27) ∧
  Agree (by decide : 1 < 10) 27 x (Ordinary.orbit 10 x 40)

def twin (k x : Nat) := x*10^k + x

def pad (k : Nat) : Word 10 := List.replicate k ⟨0, by decide⟩

private theorem pad_value (k : Nat) : value (pad k) = 0 := zeros _ _ rfl

private theorem pad_length (k : Nat) : (pad k).length = k := by simp [pad]

private theorem duplicate (n k x : Nat) (hn : 0 < n) (hk : n ≤ k)
    (lo : 10^(n-1) ≤ x) (hi : x < 10^n) :
    let d := fun y => (digits (by decide : 1 < 10) y).reverse
    d (twin k x) = d x ++ pad (k-n) ++ d x ∧
    Ordinary.rev 10 (twin k x) = twin k (Ordinary.rev 10 x) := by
  let hb : 1 < 10 := by decide
  obtain ⟨w, len, wx⟩ := EndpointGrowth.fixed_width hb n x hi
  have lead := leading hb w (by omega) (by rw [len, wx]; exact lo)
  have d := (correct hb w lead).2
  rw [wx] at d
  have e := (correct hb _ (lead_append _ w (lead_append w (pad (k-n)) lead))).2
  have v (u : Word 10) (l : u.length = n) :
      value (u ++ pad (k-n) ++ u) = twin k (value u) := by
    rw [value_append, value_append, pad_value, pad_length, Nat.add_zero, Nat.mul_assoc,
        ← Nat.pow_add, l, Nat.sub_add_cancel hk]
    rfl
  rw [v w len, wx] at e
  constructor
  · dsimp
    rw [e, d]
    simp
  · rw [Ordinary.reversal hb, Ordinary.reversal hb, e, d]
    have r : (pad (k-n)).reverse = pad (k-n) := by simp [pad]
    rw [List.reverse_append, List.reverse_append, r, ← List.append_assoc]
    exact v _ (by simpa using len)

theorem orbit_add (x a b : Nat) :
    Ordinary.orbit 10 x (a+b) = Ordinary.orbit 10 (Ordinary.orbit 10 x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (fun z => z + Ordinary.rev 10 z) ih

private theorem commute {k x y : Nat} {ns : List Nat}
    (hs : ∀ n ∈ ns, n ≤ k) (ok : march 10 7 x ns = some y) :
    Ordinary.orbit 10 (twin k x) ns.length = twin k y := by
  induction ns generalizing x with
  | nil =>
      simp [march] at ok
      subst y
      rfl
  | cons n ns ih =>
    rw [march] at ok
    split at ok
    · rename_i cond
      have eq := (duplicate n k x cond.1 (hs _ (by simp)) cond.2.2.1 cond.2.2.2).2
      have hx : Ordinary.orbit 10 x 1 = x + fixedReverse 10 7 n x :=
        sound (by decide : 1 < 10) (d:=7) (ns:=[n]) (by simp [march, cond])
      have h : Ordinary.orbit 10 (twin k x) 1 = twin k (x + fixedReverse 10 7 n x) := by
        rw [← hx]
        change twin k x + Ordinary.rev 10 (twin k x) = twin k (x + Ordinary.rev 10 x)
        rw [eq]
        simp only [twin, Nat.add_mul]
        omega
      rw [List.length_cons, Nat.add_comm, orbit_add, h]
      exact ih (fun i hi => hs i (by simp [hi])) ok
    · contradiction

theorem large (k : Nat) (hk : 78 ≤ k) : Example (63+k) (twin k seed) := by
  have eq : Ordinary.orbit 10 (twin k seed) 27 = twin k via :=
    commute (ns:=widths.take 27) (by simp [widths]; omega) (by decide +kernel)
  have fin : Ordinary.orbit 10 (twin k seed) 40 = twin k last :=
    commute (ns:=widths) (by simp [widths]; omega) (by decide +kernel)
  have p : Ordinary.orbit 10 seed 27 = Ordinary.rev 10 (Ordinary.orbit 10 seed 27) ∧
      Agree (by decide : 1 < 10) 27 seed (Ordinary.orbit 10 seed 40) := DecimalException.sharp.2
  rw [reaches, returns] at p
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h : 10^62 ≤ seed := by decide
    rw [show 63+k-1 = 62+k by omega, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  · have h : seed < 10^63 := by decide
    have h' : seed < 10^k := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add]
    calc
      twin k seed < seed*10^k+10^k := Nat.add_lt_add_left h' _
      _ = (seed+1)*10^k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 10^63*10^k := Nat.mul_le_mul_right _ h
  · rw [eq, (duplicate 72 k via (by decide) (by omega) (by decide) (by decide)).2, ← p.1]
  · rw [fin]
    obtain ⟨a,c,m,n,d,l,u,v⟩ := p.2
    refine ⟨a,c,m ++ c ++ pad (k-63) ++ a ++ m, n ++ c ++ pad (k-78) ++ a ++ n, d,l,?_,?_⟩
    · have e := (duplicate 63 k seed (by decide) (by omega) (by decide) (by decide)).1
      dsimp at e
      rw [e,u]
      simp [List.append_assoc]
    · have e := (duplicate 78 k last (by decide) hk (by decide) (by decide)).1
      dsimp at e
      rw [e,v]
      simp [List.append_assoc]

/-- Short examples supply just the two inner words and the palindrome.
    The width schedule translates the 63-digit one. -/
abbrev Row := Nat × Nat × Nat

def numeral (m u : Nat) :=
  (102592279571793202267237997*10^m+u)*10^27 + 280072386219139718687318530

def before (n : Nat) := (widths.take 27).map (fun w => w + (n-63))
def after (n : Nat) := (widths.drop 28).map (fun w => w + (n-63))

def valid (n : Nat) (r : Row) : Bool :=
  let u := r.1
  let y := r.2.1
  let v := r.2.2
  let x := numeral (n-54) u
  decide (10^(n-1) ≤ x ∧ x < 10^n ∧ u < 10^(n-54) ∧ v < 10^(n-39) ∧
    march 10 8 x (before n) = some y ∧
    march 10 8 y [n+9] = some (y+y) ∧
    march 10 8 (y+y) (after n) = some (numeral (n-39) v))

private theorem sound_row {n : Nat} {r : Row} (hv : valid n r = true) :
    Example n (numeral (n-54) r.1) := by
  simp only [valid, decide_eq_true_eq] at hv
  obtain ⟨b,c,d,e,p,q,h⟩ := hv
  let x := numeral (n-54) r.1
  let y := r.2.1
  have p' : Ordinary.orbit 10 x 27 = y := sound (by decide) p
  have q' : Ordinary.orbit 10 y 1 = y + y := sound (by decide) q
  have h' : Ordinary.orbit 10 (y+y) 12 = numeral (n-39) r.2.2 := sound (by decide) h
  change Example n x
  refine ⟨⟨b,c⟩, ?_, ?_⟩
  · rw [p']
    change y + Ordinary.rev 10 y = y + y at q'
    exact (Nat.add_left_cancel q').symm
  · have out : Ordinary.orbit 10 x 40 = numeral (n-39) r.2.2 := by
      rw [show 40 = 27+(1+12) by decide, orbit_add, p', orbit_add, q', h']
    rw [out]
    exact common (by decide : 1 < 10) (w:=27)
      (a:=102592279571793202267237997) (c:=280072386219139718687318530)
      (u:=r.1) (m:=n-54) (v:=r.2.2) (n:=n-39)
      (by decide) ⟨d,e⟩ rfl rfl

def consecutive (n : Nat) : List Row → Bool
  | [] => true
  | r::rs => valid n r && consecutive (n+1) rs

theorem interval {n : Nat} {rs : List Row} (h : consecutive n rs = true)
    (w : Nat) (lo : n ≤ w) (hi : w < n + rs.length) : ∃ x, Example w x := by
  induction rs generalizing n with
  | nil => simp at hi; omega
  | cons r rs ih =>
    rw [consecutive, Bool.and_eq_true] at h
    by_cases eq : n = w
    · subst w
      exact ⟨_, sound_row h.1⟩
    · rw [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

#print axioms large
#print axioms interval
end DecimalLengths
