import TilePattern

/-! Exact arithmetic replication of every finite initial segment. -/
namespace Ordinary.Tiles
open Coded
variable {b k n a f r T : Nat}

theorem width_mono (hb : 1 < b) {x y : Nat} (le : x ≤ y) :
    width b x ≤ width b y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases hx : x=0
    · rw [width,dite_eq_right (by omega)]
      exact Nat.zero_le _
    have step (m : Nat) (hm : 0 < m) : width b m = width b (m/b) + 1 := by
      rw [width,dite_eq_left ⟨hb,hm⟩]
    rw [step x (by omega),step y (by omega)]
    exact Nat.add_le_add_right
      (ih (y/b) (Nat.div_lt_self (by omega) hb) (Nat.div_le_div_right le)) _

theorem before (hb : 1 < b) (pos : 0 < n) {t : Nat} (le : t ≤ T) :
    width b (orbit b n t) ≤ width b (orbit b n T) := by
  apply width_mono hb
  induction T with
  | zero => rw [show t=0 by omega]; exact Nat.le_refl _
  | succ T ih =>
    by_cases e : t=T+1
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (increasing hb pos T).2)

theorem finite (hb : 1 < b) (pos : 0 < n) (hk : width b (orbit b n T) ≤ k)
    (same : Pattern b k a f f) (t : Nat) (le : t ≤ T) :
    orbit b (f*n) t = f * orbit b n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have u := Nat.le_trans (before hb pos (by omega : t ≤ T)) hk
    have e := effect hb (increasing hb pos t).1 u same
    rw [orbit,ih (by omega),e.2,orbit.eq_2 b n,Nat.mul_add]

def Agrees (b x y T : Nat) :=
    ∀ t, t ≤ T →
      ((orbit b x t = rev b (orbit b x t)) ↔ (orbit b y t = rev b (orbit b y t)))

theorem pattern (hb : 1 < b) (pos : 0 < n) (hk : width b (orbit b n T) ≤ k)
    (same : Pattern b k a f f) :
    0 < f*n ∧ width b (f*n) = a + width b n ∧ Agrees b (f*n) n T := by
  have h := Nat.le_trans (before hb pos (Nat.zero_le T)) hk
  refine ⟨Nat.mul_pos (positive same) pos,(effect hb (n:=n) pos h same).1,?_⟩
  intro t le
  have z := effect hb (increasing hb pos t).1 (Nat.le_trans (before hb pos le) hk) same
  rw [finite hb pos hk same t le,z.2]
  exact ⟨Nat.eq_of_mul_eq_mul_left (positive same),congrArg (f*·)⟩

theorem two (hb : 1 < b) (pos : 0 < n) (hk : width b (orbit b n T) ≤ k) :
    0 < (1+b^k)*n ∧ width b ((1+b^k)*n) = k + width b n ∧
      Agrees b ((1+b^k)*n) n T := by
  apply pattern hb pos hk
  simpa using (Pattern.pair k (.one : Pattern b k 0 1 1) .one (Nat.le_refl _))

theorem exponent (hb : 1 < b) (x : Nat) : x < b^width b x := by
  have u := EndpointGrowth.word_bound hb (digits hb x).reverse
  rw [value,List.reverse_reverse,List.length_reverse,(EndpointGrowth.standard_form hb x).1] at u
  rwa [width_eq hb]

theorem one_width (hb : 1 < b) : width b 1 = 1 := by
  rw [width,dite_eq_left ⟨hb,by decide⟩,Nat.div_eq_of_lt hb,width,dite_eq_right (by omega)]

theorem length_pos (hb : 1 < b) (pos : 0 < n) : 0 < width b n := by
  rw [width,dite_eq_left ⟨hb,pos⟩]; omega

theorem fits (hb : 1 < b) (hk : 0 < k) (p : Pattern b k a f r) : f < b^(a+1) := by
  have t := (effect hb (n:=1) (by decide) (by rw [one_width hb]; exact hk) p).1
  rw [Nat.mul_one,one_width hb] at t
  rw [←t]
  exact exponent hb _

#print axioms Ordinary.Tiles.finite
#print axioms Ordinary.Tiles.pattern
#print axioms Ordinary.Tiles.two
end Ordinary.Tiles
