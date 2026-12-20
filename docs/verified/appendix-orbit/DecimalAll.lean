import DecimalSmall

/-! Short inputs use the same slack units. Extend both bounded potentials
    back from the first three-digit state. The table carries no trust. -/
namespace FourPhase.Orbit
def raw : Nat := 9109262074274700704984915648516990346193768742910098055879684406573977108944656337857298105435250847596480275998650514842631172263122268000075564371035563033116840178372766534432429533577751280007061432036899060388050783663845820670442207152147357728463219864849352248531726877832102024572432549940224
def early (n : Nat) := (raw >>> (10*n))%1024

def chargeAt (n : Nat) (v : Triple) := if n < 100 then early n / 8 else v.price
def feeAt (n : Nat) (v : Triple) := if n < 100 then early n % 8 else v.fee
def P (n : Nat) := chargeAt n (view n)
def F (n : Nat) := feeAt n (view n)

def testShort (n : Nat) : Bool :=
  let v := simple n
  let m := n+v.rev
  let w := simple m
  let g := w.len-v.len
  let hit := if m=w.rev then 1 else 0
  decide (chargeAt n v.tri ≤ 110 ∧ feeAt n v.tri ≤ 7 ∧
    v.tri.toll w.tri + 70*g + chargeAt m w.tri ≤ 35+chargeAt n v.tri ∧
    hit + 4*g + feeAt m w.tri ≤ 2+feeAt n v.tri)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
theorem all_short : ((List.range 99).map (·+1)).all testShort = true := by decide +kernel

variable {n : Nat}
theorem two_charges (a : 0 < n) : P n ≤ 110 ∧ F n ≤ 7 ∧
    cost n + 70*δ n + P (next n) ≤ 35+P n ∧ hit (next n) + 4*δ n + F (next n) ≤ 2+F n := by
  by_cases b : n < 100
  · have h : n ∈ (List.range 99).map (·+1) :=
      List.mem_map.mpr ⟨n-1,List.mem_range.mpr (by omega),by omega⟩
    have v := List.all_eq_true.mp all_short n h
    obtain ⟨u,w⟩ := short_bound a b
    unfold testShort at v
    dsimp only at v
    rw [←simple_exact a (by omega)] at v
    have e : n+(info n).rev = next n := rfl
    rw [e,←simple_exact u w] at v
    exact of_decide_eq_true v
  · have be : ¬ next n < 100 := by unfold next; omega
    have a := charge (n:=n) (by omega)
    have v := hit_charge (n:=n) (by omega)
    simp only [P,F,feeAt,chargeAt,ite_eq_right b,ite_eq_right be]
    exact ⟨a.1,v.1,a.2,v.2⟩

theorem positive (a : 0 < n) (t : Nat) : 0 < Ordinary.orbit 10 n t := by
  induction t with
  | zero => exact a
  | succ t ih => rw [Ordinary.orbit]; omega

theorem finite (a : 0 < n) (t : Nat) :
    misses n t + 70*size (Ordinary.orbit 10 n t) + P (Ordinary.orbit 10 n t) ≤
      35*t + 70*size n + P n ∧
    hits n t + 4*size (Ordinary.orbit 10 n t) + F (Ordinary.orbit 10 n t) ≤
      2*t + 4*size n + F n := by
  induction t with
  | zero => simp [misses,hits,Ordinary.orbit]
  | succ t ih =>
    have v := two_charges (positive a t)
    unfold δ at v
    rw [misses,hits,show Ordinary.orbit 10 n (t+1) = next (Ordinary.orbit 10 n t) by rfl]
    omega

def gain (n t : Nat) := Ordinary.width 10 (Ordinary.orbit 10 n t) - Ordinary.width 10 n
def including (n t : Nat) := hit n + hits n t

/-- Continue the iteration even when a palindrome occurs.
    The last two inequalities count positive times and all times respectively. -/
theorem universal (a : 0 < n) (t : Nat) :
    misses n t + 70*gain n t ≤ 35*t + 110 ∧
    hits n t + 4*gain n t ≤ 2*t + 7 ∧ including n t + 4*gain n t ≤ 2*t + 8 := by
  have lo : n ≤ Ordinary.orbit 10 n t := by
    induction t with
    | zero => exact Nat.le_refl _
    | succ t ih => rw [Ordinary.orbit]; omega
  have := monotone lo
  have := finite a t
  have := two_charges a
  have : hit n ≤ 1 := by unfold hit; split <;> decide
  unfold including gain
  rw [width,width]
  omega

#print axioms FourPhase.Orbit.all_short
#print axioms FourPhase.Orbit.two_charges
#print axioms FourPhase.Orbit.finite
#print axioms FourPhase.Orbit.universal
end FourPhase.Orbit
