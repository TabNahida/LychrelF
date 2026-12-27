import RibbonPulse

/-! In every base at least three, two nonconstant periodic output
strips of a single reverse-and-add must have a common period factor. -/
namespace Ribbon
open Overlap
set_option maxHeartbeats 7000000
variable {X Y : Word} {i j d e k u v b : Nat}

theorem sameGap (a : Gap X i d) (b : Gap Y j e) (h : Windows X Y (min d e+1)) : d=e := by
  let m := min d e
  have l : m≤d := Nat.min_le_left _ _
  have r : m≤e := Nat.min_le_right _ _
  have s : 5≤m := Nat.le_min.mpr ⟨a.long,b.long⟩
  have even : m%2=0 := by
    rcases Nat.le_total d e with f|f
    · rw [show m=d by exact Nat.min_eq_left f]
      by_cases even : d%2=0
      · exact even
      · exact (oddLeft a b f h (by omega)).elim
    · rw [show m=e by exact Nat.min_eq_right f]
      by_cases even : e%2=0
      · exact even
      · exact (oddRight a b f h (by omega)).elim
  obtain ⟨p,g⟩ := h i j
  unfold Shift at g
  have x := g 2 (by omega)
  have y := g 3 (by omega)
  rw [a.two,b.two] at x
  rw [a.rest 3 (by omega) (by omega), b.rest 3 (by omega) (by omega)] at y
  have f4 : ∀ p q : State, Line 3 2 2 p q → q=3 := by decide
  have f0 : ∀ p q : State, Line 3 1 1 p q → p=3 → q=0 := by decide
  have z : p 4=0 := f0 _ _ y (f4 _ _ x)
  have mid : p m=0 := by
    rw [show m=4+2*((m-4)/2) by omega,←z]
    apply across
    intro t f w
    have c := g t (by omega)
    rwa [a.rest _ (by omega) (by omega),b.rest _ (by omega) (by omega)] at c
  have c := g m (by omega)
  rw [mid] at c
  rcases Nat.lt_trichotomy d e with f|f|f
  · rw [show m=d by exact Nat.min_eq_left (by omega),a.stop,b.rest _ (by omega) f] at c
    exact ((show ∀ q : State, ¬Line 3 0 1 0 q by decide) _ c).elim
  · exact f
  · rw [show m=e by exact Nat.min_eq_right (by omega),b.stop,a.rest _ (by omega) f] at c
    exact ((show ∀ q : State, ¬Line 3 1 0 0 q by decide) _ c).elim

theorem gap_divides (h : Within X pul) (dx : Digits 3 X) (a : X i=0)
    (same : ∀ i e, Gap X i e → e=d) (g : X (i+k)=0) : d ∣ k := by
  induction k using Nat.strongRecOn generalizing i with
  | ind k ih =>
    by_cases p : k=0
    · rw [p];exact Nat.dvd_zero _
    obtain ⟨e,l,m⟩ := firstGap dx h a (by omega) g
    have y := m.long
    have z := ih (k-e) (by omega) m.stop (by rwa [show i+e+(k-e)=i+k by omega])
    rw [show k=e+(k-e) by omega]
    exact Nat.dvd_add (by simp [same _ _ m]) z

theorem noPulse (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 3 X) (dy : Digits 3 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Windows X Y (u+1))
    (left : Within X pul) (right : Within Y pul) : False := by
  obtain ⟨i,a⟩ := zeroPulse hu px dx nx left
  obtain ⟨j,b⟩ := zeroPulse hv py dy ny right
  obtain ⟨d,_,p⟩ := firstGap dx left a hu ((px i).trans a)
  obtain ⟨e,_,q⟩ := firstGap dy right b hv ((py j).trans b)
  have gap {i k j t} (l : Gap X i k) (r : Gap Y j t) : k=t := by
    have z : k≤u := by
      by_cases a : k≤u
      · exact a
      exact (l.before u hu (by omega) ((px i).trans l.start)).elim
    exact sameGap l r (h.cut (by omega))
  have lu : d∣u := gap_divides left dx a
    (fun _ _ w => (gap w q).trans (gap p q).symm) ((px i).trans a)
  have lv : d∣v := gap_divides right dy b
    (fun _ _ w => (gap p w).symm) ((py j).trans b)
  have m := Nat.dvd_gcd lu lv
  rw [cop.gcd_eq_one] at m
  have := Nat.dvd_one.mp m
  have := p.long
  omega

theorem zeroCase (hb : 3≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Free b X Y)
    (xx : ∃ i,X i=0) (yy : ∃ i,Y i=0) : False := by
  rcases show b=3 ∨ 4≤b by omega with rfl|g
  · have p := catalogue hu hv px py dx dy nx ny xx yy (h.finite 3)
    rcases simpleCases hu hv cop px py dx dy nx ny h p with ⟨a,d⟩|⟨a,d⟩
    · exact noPulse hu hv cop px py dx dy nx ny (h.finite _) a d
    · exact noPulse hu hv cop (bar_period 3 px) (bar_period 3 py)
        (bar_digits (by decide) X) (bar_digits (by decide) Y)
        (bar_var dx nx) (bar_var dy ny) ((h.finite _).flip dx dy) (turn dx a) (turn dy d)
  · exact large g hu hv cop px py dx dy nx ny h xx yy

theorem obstruction (hb : 3≤b) (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (h : Fit b X Y) : FlatWord X ∨ FlatWord Y := by
  by_cases x : FlatWord X
  · exact .inl x
  by_cases y : FlatWord Y
  · exact .inr y
  have f := free hv cop.symm px py h
  rcases extreme hb hu cop px py dx dy x y f with ⟨a,d⟩|⟨a,d⟩
  · exact (zeroCase hb hu hv cop px py dx dy x y f a d).elim
  · exact (zeroCase hb hu hv cop (bar_period b px) (bar_period b py)
      (bar_digits (by omega) X) (bar_digits (by omega) Y)
      (bar_var dx x) (bar_var dy y) (f.bar' (by omega) dx dy) a d).elim

/-- Low and high outputs indexed by increasing depth. Each reflected input
pair has one common sum, bounded because both digits are base-b digits. -/
def Produced (b : Nat) (L H : Word) :=
  ∃ c d : Nat → Bool, ∀ i,
    Column b (L i) (H i) (c i) (d i) (c (i+1)) (d (i+1)) ∧
    (c i).toNat ≤ L i+b*(c (i+1)).toNat ∧
    L i+b*(c (i+1)).toNat ≤ 2*(b-1)+(c i).toNat

theorem sharedFactor (hb : 3≤b) (hu : 0<u) (hv : 0<v)
    (px : Period X u) (py : Period Y v) (dx : Digits b X) (dy : Digits b Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Produced b X Y) : 1<Nat.gcd u v := by
  obtain ⟨c,d,r⟩ := h
  have fit : Fit b Y (bar b X) := ⟨fun i => state (c i) (d i),
    fun i => Line.of_column (by omega) (dx i) (r i).1 (r i).2⟩
  have p := Nat.gcd_pos_of_pos_right u hv
  apply Classical.byContradiction
  intro e
  have cop : Nat.Coprime u v := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  rcases obstruction hb hv hu cop.symm py (bar_period b px) dy
      (bar_digits (by omega) X) fit with t|t
  · exact ny t
  · exact bar_var dx nx t

#print axioms sharedFactor
end Ribbon
