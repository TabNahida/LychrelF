import LanguageWords

namespace DecimalLanguage
open Coded
open DecimalStrip (Gate Cell ten W O cut factor)
set_option maxHeartbeats 1600000
variable {d i j k m n x : Nat} {s t : Gate}

variable {target good : Flags} {out : Prop}

open Classical
noncomputable section

/-- Each visit has b colours. The count is over distinct records, never
over witnesses or over different paths with the same output mask. -/
def mass (b : Nat) : Nat → Lang → Nat
  | 0, f => if f [] then 1 else 0
  | n+1, f => mass b n (fun w => f (false::w)) + b*mass b n (fun w => f (true::w))

variable {f g h : Lang} {b : Nat}

theorem mono (b : Nat) (n : Nat) (p : ∀ w : Mask, w.length=n → f w → g w) :
    mass b n f≤mass b n g := by
  induction n generalizing f g with
  | zero =>
    have := p [] rfl
    simp only [mass]
    split <;> split <;> grind
  | succ n ih =>
    rw [mass,mass]
    refine Nat.add_le_add (ih ?_) (Nat.mul_le_mul_left _ (ih ?_)) <;>
      intro w e <;> exact p _ (by simp [e])

theorem nonzero (p : 0<b) {w : Mask} (a : f w) : 0<mass b w.length f := by
  induction w generalizing f with
  | nil => simp [mass,a]
  | cons c w ih =>
    rw [List.length_cons,mass]
    cases c
    · have := ih (f:=fun u => f (false::u)) a
      omega
    have := Nat.mul_pos p (ih (f:=fun u => f (true::u)) a)
    omega

theorem product (b m n : Nat)
    (p : ∀ u v : Mask, f (u++v) → g u ∧ h v) :
    mass b (m+n) f ≤ mass b m g * mass b n h := by
  induction m generalizing f g with
  | zero =>
    rw [Nat.zero_add,mass]
    split
    · rw [Nat.one_mul]
      exact mono b n fun w _ a => (p [] w a).2
    · next ng =>
      have e : mass b n (fun _ => False)=0 := by
        induction n with
        | zero => simp [mass]
        | succ n ih => simp [mass,ih]
      rw [Nat.zero_mul,←e]
      exact mono b n fun w _ a => ng (p [] w a).1
  | succ m ih =>
    rw [Nat.succ_add,mass,mass,Nat.add_mul,Nat.mul_assoc]
    refine Nat.add_le_add (ih ?_) (Nat.mul_le_mul_left _ (ih ?_))
    · exact fun u v a => p (false::u) v a
    exact fun u v a => p (true::u) v a

def count (b n : Nat) := mass b n Actual
def window (b h n : Nat) := mass b n (Local h)

theorem positive (p : 0<b) (n : Nat) : 0<count b n := by
  have h : Actual (record 1 n) := ⟨1,by decide,by rw [record_length]⟩
  have z := nonzero p h
  rwa [record_length] at z

theorem split (b m n : Nat) : count b (m+n)≤count b m*count b n :=
  product b m n fun _ _ => parts

theorem window_split (b k m n : Nat) :
    window b k (m+n) ≤ window b k m * window b k n :=
  product b m n fun _ _ => local_parts

theorem sandwich (b k n : Nat) :
    count b n ≤ window b k n ∧ (n≤k → window b k n=count b n) := by
  have h : count b n≤window b k n := mono b n fun _ _ => relax k
  exact ⟨h,fun p => Nat.le_antisymm
    (mono b n fun _ a => (diagonal (a ▸ p)).mp) h⟩

theorem blocks (b k m : Nat) : window b k (k*m)≤count b k ^ m := by
  induction m with
  | zero => simp only [window,Nat.mul_zero,Nat.pow_zero,mass];split <;> decide
  | succ m ih =>
    rw [Nat.mul_succ,Nat.pow_succ]
    exact Nat.le_trans (window_split _ _ _ _)
      (Nat.mul_le_mul ih (Nat.le_of_eq ((sandwich _ _ _).2 (Nat.le_refl k))))

end

end DecimalLanguage
