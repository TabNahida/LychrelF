import SamplePaths

/-! A paid prefix and a plan for the rest concatenate. A path that
ends before reaching the next paid prefix has a separate final bound. -/
namespace DecimalSample

def Cheap (a : Nat) (w : Bits) :=
  ∃ p, Plan w p ∧ 4*p^4 ≤ credit a * scale^w.length

variable {w z : Bits} {a s p n : Nat}

theorem concatenate (h : 0 < credit s) (pw : Plan w p)
    (paid : p^4*credit s ≤ credit a*scale^w.length)
    (tail : Cheap s z) : Cheap a (w++z) := by
  obtain ⟨q,r,u⟩ := tail
  refine ⟨p*q,pw.append r,?_⟩
  rw [Nat.mul_pow,List.length_append,Nat.pow_add]
  apply Nat.le_of_mul_le_mul_left _ h
  calc
    _ = (p^4*credit s)*(4*q^4) := by ac_rfl
    _ ≤ (credit a*scale^w.length)*(credit s*scale^z.length) :=
      Nat.mul_le_mul paid u
    _ = _ := by ac_rfl

def Shorter (d : Nat) := ∀ (b : Nat) (y : Bits), y.length < d →
    0 < b → b ≤ 18 → Walk b y → Cheap b y

theorem traverse (ok : tree n a s w = true) (low : 0 < s) (high : s ≤ 18)
    (path : Walk s z) (ih : Shorter (w++z).length) : Cheap a (w++z) := by
  induction n generalizing s w z with
  | zero => simp [tree] at ok
  | succ n step =>
    simp only [tree,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have got := offered 11 w ok.1
    rcases ok.2 with paid | ⟨last,h0,h1⟩
    · have d : z.length < (w++z).length := by
        rw [List.length_append]
        have : 0 < w.length := by cases w <;> simp_all
        omega
      exact concatenate (certified s low high).2 got paid.2 (ih s z d low high path)
    · cases z with
      | nil =>
        rw [List.append_nil]
        exact ⟨_,got,last⟩
      | cons b z =>
        obtain ⟨h,r,rfl,m⟩ := path
        have j := head_ok low high r
        have good : tree n a (head s h) (w++[rise s h]) = true := by
          rcases show h = 0 ∨ h = 1 by omega with rfl | rfl
          · exact h0
          · exact h1
        rw [show w++(rise s h::z) = (w++[rise s h])++z by simp] at ih ⊢
        exact step good j.1 j.2 m ih

theorem whole_path (p : 0 < s) (q : s ≤ 18) (v : Walk s w) : Cheap s w := by
  have all (d : Nat) : Shorter d := by
    induction d with
    | zero => intro b y l; omega
    | succ d ih =>
      intro b y l f g t
      apply traverse (w:=[]) (certified b f g).1 f g t
      intro c x e
      rw [List.nil_append] at e
      exact ih c x (by omega)
  exact all (w.length+1) s w (by omega) p q v

theorem true_orbit (a t : Nat) (p : 0 < a) :
    Cheap (Middle.pair ten a 0) (history a t) :=
  whole_path (first_pair a p).1 (first_pair a p).2 (honest_path a t p)

end DecimalSample
