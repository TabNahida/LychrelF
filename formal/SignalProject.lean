import SignalIntegral

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

def calmTest : List Int → Bool
  | [] => true
  | d::w => decide (factor (d::w) ∣ H w) && calmTest w

theorem smooth_raw (g : calmTest w=true) (x : Nat → Int) :
    factor w ∣ raw w x := by
  induction w generalizing x with
  | nil => simp [raw]
  | cons d w ih =>
    rw [calmTest,Bool.and_eq_true,decide_eq_true_eq] at g
    rw [raw]
    apply Int.dvd_add (Int.dvd_mul_of_dvd_left g.1)
    rw [factor]
    split
    · next e => rw [e]; exact Int.mul_dvd_mul (by decide) (ih g.2 _)
    exact Int.dvd_mul_of_dvd_right (ih g.2 _)

def primitiveRow (x : Nat → Int) : Int := raw block x / C

theorem row_identity (x : Nat → Int) : C*primitiveRow x=raw block x := by
  have f : factor block ∣ raw block x := smooth_raw (by decide +kernel) x
  rw [block_factor] at f
  exact Int.mul_ediv_cancel' f

theorem collapsed : H block*a-D block*b=raw block x ↔ A*a-B*b=primitiveRow x := by
  rw [block_H,block_D,←row_identity,Int.mul_assoc,Int.mul_assoc,←Int.mul_sub]
  exact ⟨Int.eq_of_mul_eq_mul_left (by decide),fun e => by rw [e]⟩

theorem block_exact : Net 0 block x a b ↔
    A*a-B*b=primitiveRow x ∧ ∃ s t, 2∣a-s ∧ Net 8 block x s t := by
  refine ⟨fun e => ⟨collapsed.mp e.relation,a,b,by simp,e.weaken _⟩,?_⟩
  rintro ⟨p,s,t,h,m⟩
  exact (integral (light_ok (by decide +kernel)) (collapsed.mpr p)
    (by rw [show demand block=1 by decide +kernel,Int.pow_one];exact h) m).1

/-- Successive blocks may have unrelated right hand sides. The mod-eight
path need only agree at its first point modulo two. -/
theorem infinite_exact (f : Nat → Nat → Int) (z : Nat → Int) :
    (∀ i, Net 0 block (f i) (z i) (z (i+1))) ↔
    (∀ i, A*z i-B*z (i+1)=primitiveRow (f i)) ∧
    ∃ r : Nat → Int, 2∣z 0-r 0 ∧ ∀ i, Net 8 block (f i) (r i) (r (i+1)) := by
  refine ⟨fun p => ⟨fun i => collapsed.mp (p i).relation,z,by simp,
    fun i => (p i).weaken 8⟩,?_⟩
  rintro ⟨p,r,g,h⟩
  have e (i : Nat) (a : 2∣z i-r i) :
      Net 0 block (f i) (z i) (z (i+1)) ∧ 2∣z (i+1)-r (i+1) :=
    integral (light_ok (by decide +kernel)) (collapsed.mpr (p i))
      (by rw [show demand block=1 by decide +kernel,Int.pow_one];exact a) (h i)
  have k (i : Nat) : 2∣z i-r i := by
    induction i with
    | zero => exact g
    | succ i ih => exact (e i ih).2
  exact fun i => (e i (k i)).1

theorem primitive_reading (g : A*a-B*b=primitiveRow x) (p : 0≤b) (r : b≤18) :
    a=(primitiveRow x + A - 1)/A ∧ b=(A*a-primitiveRow x)/B := by
  rw [show A=15155711885840711887280128 by decide,
      show B=476837158203125 by decide] at g ⊢
  omega

end DecimalSignal
