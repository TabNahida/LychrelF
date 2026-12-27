import ScaleMass
import ScaleTimes

/-! An upper bound on the mass at every prefix of the eight-gap schedule. -/
namespace ScaleDigits

variable {a b k t i L g : Nat} {es : List Beat}

def load (b : Nat) (es : List Beat) : Nat :=
  (es.map (fun e => 1+b^e.up)).prod

theorem load_eq (b : Nat) (es : List Beat) :
    load b es * 2^(es.map Beat.up).sum = 2^es.length * (b+1)^(es.map Beat.up).sum := by
  induction es with
  | nil => simp [load]
  | cons e es ih =>
    cases e <;>
      simp only [load,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,
                  Beat.up,Nat.zero_add,Nat.pow_zero,Nat.pow_succ,Nat.one_add] at * <;>
      grind

theorem gains_le (es : List Beat) (le : i≤t) : gains es i ≤ gains es t := by
  induction le with
  | refl => exact Nat.le_refl _
  | step h ih => rw [gains_step]; omega

theorem gap_sum (L k : Nat) : ((gap L k).map Beat.up).sum = 1 := by
  simp [gap,Beat.up]

theorem rounds_sum (L n : Nat) : ((rounds L n).map Beat.up).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rounds,List.map_append,List.sum_append,gap_sum,ih,Nat.add_comm]

theorem gains_bound (L t : Nat) : gains (plan L) t ≤ 8 := by
  have total : gains (plan L) ((plan L).length+t) = 8 := by
    rw [gains,List.take_of_length_le (by omega)]
    simp only [plan,List.map_append,List.sum_append,gap_sum,rounds_sum]
  exact Nat.le_trans (gains_le _ (Nat.le_add_left ..)) (Nat.le_of_eq total)

theorem after_two (hl : 5≤L) (ht : 2*L<t) : 2 ≤ gains (plan L) t := by
  have a : (plan L)[L]? = some .gain := (plan_gain hl _).mpr ⟨1,by decide,by decide,by simp⟩
  have b : (plan L)[2*L]? = some .gain := (plan_gain hl _).mpr ⟨2,by decide,by decide,rfl⟩
  have c := gains_le (plan L) (show L+1≤2*L by omega)
  have d := gains_le (plan L) (show 2*L+1≤t by omega)
  rw [gains_step,ite_eq_left a] at c
  rw [gains_step,ite_eq_left b] at d
  omega

theorem compare_powers (hb : 31≤b) (hk : k≤16) : (b+1)^k ≤ 2*b^k := by
  have lo : 32^k ≤ 2*31^k := by
    have eq : 32^k * 31^(16-k) ≤ 2*31^k * 31^(16-k) := by
      apply Nat.le_trans (Nat.mul_le_mul_left (32^k)
        (Nat.pow_le_pow_left (show 31≤32 by decide) (16-k)))
      rw [←Nat.pow_add,Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hk]
      decide
    exact Nat.le_of_mul_le_mul_right eq (Nat.pow_pos (by decide))
  have eq := Nat.pow_le_pow_left (show 31*(b+1)≤32*b by omega) k
  rw [Nat.mul_pow,Nat.mul_pow] at eq
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (show 0<31 by decide))
  apply Nat.le_trans eq
  have := Nat.mul_le_mul_right (b^k) lo
  grind

theorem safe_bound (hb : 31≤b) (hl : b+1=2^L) (ht : t≤8*L) (hg : g≤8)
    (early : 2*L<t → 2≤g) :
    2 * (2^t * (b+1)^g) ≤ b^(8+g) * 2^g := by
  by_cases h : 2≤g
  · have eq : 2^t ≤ (b+1)^8 := by
      rw [hl,←Nat.pow_mul,Nat.mul_comm L]; exact Nat.pow_le_pow_right (by decide) ht
    have y := Nat.mul_le_mul_right ((b+1)^g) eq
    rw [←Nat.pow_add] at y
    have v := Nat.le_trans y (compare_powers hb (by omega))
    have w := Nat.mul_le_mul_left (b^(8+g)) (Nat.pow_le_pow_right (n:=2) (by decide) h)
    apply Nat.le_trans (Nat.mul_le_mul_left 2 v)
    rw [Nat.mul_comm (b^(8+g))] at w
    rw [←Nat.mul_assoc]
    exact w
  · have a : t≤2*L := by omega
    have eq : 2^t ≤ (b+1)^2 := by
      rw [hl,←Nat.pow_mul,Nat.mul_comm L];exact Nat.pow_le_pow_right (by decide) a
    have y := Nat.mul_le_mul_right ((b+1)^g) eq
    rw [←Nat.pow_add] at y
    have v := Nat.le_trans y (compare_powers hb (by omega))
    have q : 4 ≤ b^6 := by
      exact Nat.le_trans (show 4≤31^6 by decide) (Nat.pow_le_pow_left hb _)
    have w := Nat.mul_le_mul_right (b^(2+g)) q
    rw [←Nat.pow_add,←Nat.add_assoc] at w
    apply Nat.le_trans (Nat.mul_le_mul_left 2 v)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans w (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

theorem capacity (hb : 31≤b) (hl : b+1=2^L) (hL : 5≤L) (ht : t≤8*L) :
    2 * load b ((plan L).take t) ≤ b^(8+gains (plan L) t) := by
  have bound := safe_bound hb hl ht (gains_bound L t) (after_two hL)
  have eq := load_eq b ((plan L).take t)
  rw [List.length_take,plan_len hL,Nat.min_eq_left (by omega)] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=gains (plan L) t) (show 0<2 by decide))
  rw [Nat.mul_assoc]
  unfold gains
  rw [eq]
  exact bound

end ScaleDigits
