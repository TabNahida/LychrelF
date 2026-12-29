import SignalSwap

namespace DecimalSignal
set_option maxHeartbeats 1200000
variable {w u v : List Int} {a b c d h k m q s t : Int} {x y : Nat → Int} {n : Nat}
variable {r t₂ u₁ u₂ v₁ v₂ z : Int} {i j e f : Nat}

theorem repeat_value (n : Nat) (f : Nat → Int) (l : ∀ i, i≤n → 0≤f i ∧ f i<n) :
    ∃ i j, i<j ∧ j≤n ∧ f j=f i := by
  induction n generalizing f with
  | zero => have := l 0 (by omega); omega
  | succ n ih =>
    by_cases e : ∃ j, j≤n ∧ f (n+1)=f j
    · obtain ⟨j,m,h⟩ := e
      exact ⟨j,n+1,by omega,by omega,h⟩
    let g (i : Nat) := if f i < f (n+1) then f i else f i-1
    have b (i : Nat) (m : i≤n) : 0≤g i ∧ g i<n := by
      have y : f (n+1) ≠ f i := fun h => e ⟨i,m,h⟩
      have := l i (by omega)
      have := l (n+1) (by omega)
      unfold g; split <;> omega
    obtain ⟨i,j,h,q,t⟩ := ih g b
    have x : f (n+1) ≠ f j := fun z => e ⟨j,q,z⟩
    have y : f (n+1) ≠ f i := fun z => e ⟨i,by omega,z⟩
    exact ⟨i,j,h,by omega,by unfold g at t; split at t <;> split at t <;> omega⟩

theorem small_unit (p : 0<i) (lt : i<2*2^e) : Bez i (K (2^e)) := by
  have pos : 0<2^e := Nat.pow_pos (by decide)
  have g : 0<(i : Int) := by omega
  let y (j : Nat) := A^j*B^(i-j)
  obtain ⟨x,z,l,r,w⟩ := repeat_value i (fun j => y j%i)
    (fun _ _ => ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ g⟩)
  have t := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp w)
  have f : y z-y x=A^x*B^(i-z)*N (z-x) := by
    unfold y N
    rw [show A^z=A^x*A^(z-x) by rw [←Int.pow_add,show x+(z-x)=z by omega],
      show B^(i-x)=B^(i-z)*B^(z-x) by rw [←Int.pow_add,show i-z+(z-x)=i-x by omega]]
    grind
  rw [f] at t
  exact ((((unit_A pos).pow x).times ((unit_B pos).pow (i-z))).times
    (new_part (i:=z-x) (by omega) (by omega))).of_dvd t

theorem small (p : 0<i) (lt : i≤2*2^e) : Bez i (K (2^e)) := by
  by_cases h : i=2*2^e
  · rw [h, Int.natCast_mul,Int.natCast_pow]
    have y := unit_two (n:=2^e) (Nat.pow_pos (by decide))
    exact y.times (y.pow e)
  exact small_unit p (by omega)

theorem all_powers (p : 0<i) (lt : i≤2*2^e) (j : Nat) :
    crossed (2^e) ((i : Int)^j) :=
  (price (Nat.pow_pos (by decide))).mpr ((small p lt).pow j)

/-- The same incompatible pair passes all these tests, including powers
of a product of distinct test moduli, with no restriction on exponents. -/
theorem finite_tests (xs : List Int) (ok : ∀ a∈xs, Bez a (K (2^e))) :
    crossed (2^e) xs.prod := by
  apply (price (Nat.pow_pos (by decide))).mpr
  induction xs with
  | nil => exact ⟨1,0,by simp⟩
  | cons d xs ih =>
    rw [List.prod_cons]
    exact (ok _ List.mem_cons_self).times (ih fun a h => ok a (List.mem_cons_of_mem _ h))

theorem missed (e : Nat) :
    (∀ i : Nat, 0<i → i≤2*2^e → ∀ j : Nat, crossed (2^e) ((i : Int)^j)) ∧
    (∀ i : Nat, 0<i → i<2*2^e → ∀ j : Nat,
      crossed (2^e) ((H (rounds i)-D (rounds i))^j)) ∧
    ¬ ∃ q, Stripe (2*2^e) (bit 0) (bit (53*2^e)) q :=
  ⟨fun _ a b => all_powers a b,fun _ a b => hidden a b,impossible (Nat.pow_pos (by decide))⟩

end DecimalSignal
