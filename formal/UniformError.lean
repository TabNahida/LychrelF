import UniformRepeat

/-! Compare the exact normalized difference to a genuine digit in the
larger base. The bound uses the spacing only at earlier layers. -/
namespace Cadence.Uniform.Rail
set_option maxHeartbeats 4400000
variable {a g d j h : Nat} {m : Int} {F : Flow a g d m} (v : Rail F)

def err (j i : Nat) := 2*(m*v.z j i-v.B*F.x j i)
def used (j i : Nat) := (a:Int)*(v.e j i+v.f j i)+v.C j i+v.R (j+1) i

theorem errStep (dep : j<d) (i : Nat) :
    v.err (j+1) (i+1)=a*(v.err (j+1) i+v.err j i)+2*m*v.used j i := by
  unfold err used
  rw [v.offset j i dep,v.change j i dep]
  grind

theorem usedBand (dep : j<d) (i : Nat) : 0≤v.used j i ∧ v.used j i≤4*a := by
  obtain ⟨_,_,e,_,_,c,w⟩ := v.bounds j i (by omega)
  have rb := v.bounds (j+1) i dep
  have fb := v.grows j i dep
  unfold bit at e fb
  have u := Int.mul_le_mul_of_nonneg_left
    (show v.e j i+v.f j i≤2 by omega) (show 0≤(a:Int) by omega)
  have y := Int.mul_nonneg (show 0≤(a:Int) by omega) (show 0≤v.e j i+v.f j i by omega)
  unfold used
  omega

theorem box (dep : j<d) {x y k l u : Int}
    (prev : ∀ i, x ≤ v.err j i ∧ v.err j i ≤ y) (cap : ∀ i, v.used j i≤k)
    (lo : (a-1:Int)*l ≤ -(a:Int)*y-2*m*k)
    (hi : -(a:Int)*x ≤ (a-1:Int)*u) (i : Nat) :
    l ≤ v.err (j+1) i ∧ v.err (j+1) i ≤ u := by
  have c : Cyclic g (v.err (j+1)) := by
    intro r
    rw [err,err,v.wrap (j+1) dep r,F.cyclic _ r dep]
  have pa : 0<(a-1:Int) := by have := F.large; omega
  have pm : 0≤2*m := by have := F.pos; omega
  constructor
  · obtain ⟨r,small⟩ := c.low F.groups
    apply Int.le_trans _ (small i)
    apply Int.le_of_mul_le_mul_left _ pa
    apply Int.le_trans lo
    have lim := small (r+1)
    rw [v.errStep dep r,Int.mul_add] at lim
    have b := Int.mul_le_mul_of_nonneg_left (prev r).2 (show 0≤(a:Int) by omega)
    have ub := Int.mul_le_mul_of_nonneg_left (cap r) pm
    rw [Int.neg_mul,Int.sub_mul,Int.one_mul]
    omega
  · obtain ⟨r,large⟩ := c.high F.groups
    apply Int.le_trans (large i)
    apply Int.le_of_mul_le_mul_left _ pa
    apply Int.le_trans _ hi
    have lim := large (r+1)
    rw [v.errStep dep r,Int.mul_add] at lim
    have b := Int.mul_le_mul_of_nonneg_left (prev r).1 (show 0≤(a:Int) by omega)
    have ub := Int.mul_nonneg pm (v.usedBand dep r).1
    rw [Int.neg_mul,Int.sub_mul,Int.one_mul]
    omega

theorem startErr (i : Nat) : -5*m ≤ v.err 1 i ∧ v.err 1 i ≤ 0 := by
  have am := Int.mul_le_mul_of_nonneg_right (show (4:Int)≤a by have := F.large; omega)
    (Int.le_of_lt F.pos)
  apply v.box (j:=0) F.depth (x:=0) (y:=0) (k:=2*a-1) _ _ _ _ i
  · intro t; simp [err,F.empty,(v.start t).1]
  · intro t
    unfold used
    obtain ⟨_,f,e,_,c⟩ := v.start t
    rw [e,f,c,Int.zero_add,Int.mul_one,Int.add_zero]
    simp only [Nat.reduceAdd]
    have := v.bounds 1 t F.depth
    omega
  · have := F.pos
    grind
  · simp

theorem smallOne (F : Flow a g d m) (i : Nat) : 0 < F.x 1 i ∧ 2*F.x 1 i < m := by
  have p : 2 < (a:Int)-1 := by have := F.large; omega
  have t := F.first i
  have pm := F.pos
  have u : 0 < F.x 1 i := by
    by_cases h : F.x 1 i ≤0
    · have := Int.mul_le_mul_of_nonneg_left h (show 0≤(a:Int)-1 by omega)
      rw [Int.mul_zero,t] at this
      omega
    · omega
  have w := Int.mul_lt_mul_of_pos_right p u
  rw [t] at w
  exact ⟨u,w⟩

theorem secondErr (dep : 2≤d) (i : Nat) : -9*m ≤ v.err 2 i ∧ v.err 2 i ≤ 9*m := by
  have am := Int.mul_le_mul_of_nonneg_right (show (4:Int)≤a by have := F.large; omega)
    (Int.le_of_lt F.pos)
  apply v.box (j:=1) dep (x:=-5*m) (y:=0) (k:=3*a) v.startErr _ _ _ i
  · intro t
    have n : ∀ i, ¬m ∣ F.x 1 i := by
      intro k hd
      have := smallOne F k
      have := Int.le_of_dvd this.1 hd
      omega
    have e := (v.aligned F.depth n t).2
    have z := v.bounds 2 t dep
    have w := (v.start t).2.2.2.1
    have u := (v.bounds 1 t F.depth).2.2.1
    have r := v.grows 1 t dep
    unfold bit at u r
    have y := Int.mul_le_mul_of_nonneg_left
      (show v.e 1 t+v.f 1 t≤2 by omega) (show 0≤(a:Int) by omega)
    unfold used
    rw [e,w]
    simp only [Nat.reduceAdd]
    omega
  · have := F.pos
    grind
  · have := F.pos
    grind

theorem error (hj : 2≤j) (dep : j≤d) (i : Nat) :
    -(3:Int)^j*m ≤ v.err j i ∧ v.err j i ≤ 3^j*m := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    by_cases z : j=1
    · subst j; exact v.secondErr dep i
    have aj : (9:Int)≤3^j := by
      have u := Nat.pow_le_pow_right (show 0<3 by decide) (show 2≤j by omega)
      exact_mod_cast u
    have ma := F.pos
    have a4 := F.large
    have ap := Int.mul_le_mul_of_nonneg_right (show (4:Int)≤a by omega) (Int.le_of_lt ma)
    have aw := Int.mul_le_mul_of_nonneg_right aj (Int.le_of_lt ma)
    have z1 := Int.mul_le_mul_of_nonneg_left aw (show 0≤2*(a:Int)-3 by omega)
    rw [Int.pow_succ]
    apply v.box (j:=j) dep (k:=4*a) (x:=-(3:Int)^j*m) (y:=3^j*m)
      (ih (by omega) (by omega)) (fun t => (v.usedBand dep t).2) _ _ i
    · grind
    · grind

include v in
theorem fraction (dep : j≤d) (good : F.Good j) (i : Nat) :
    -m ≤ 2*F.x j i ∧ 2*F.x j i ≤ 3*m := by
  have pm := F.pos
  have b := v.upper
  by_cases small : j<2
  · rcases (show j=0 ∨ j=1 by omega) with e|e
    · rw [e,F.empty]; omega
    · have := smallOne F i
      rw [e]
      omega
  have u := good.1 m.toNat (by omega) (by
    intro k
    rw [Int.toNat_of_nonneg (by omega)]
    exact Int.dvd_mul_right ..)
  have un := Nat.pow_le_pow_left (show 3≤a-1 by have := F.large; omega) j
  have e : (3:Int)^j ≤ m := by
    have : 3^j ≤ m.toNat := Nat.le_trans un u
    have := Int.ofNat_le.mpr this
    rw [Int.natCast_pow,Int.toNat_of_nonneg (by omega)] at this
    exact this
  have b1 := Int.mul_le_mul_of_nonneg_right (show (3:Int)^j+2 ≤ v.B by omega) (Int.le_of_lt pm)
  have w := v.error (by omega : 2≤j) dep i
  have z := v.bounds j i dep
  have lo := Int.mul_le_mul_of_nonneg_left z.1 (Int.le_of_lt pm)
  have hi := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt z.2.1) (Int.le_of_lt pm)
  unfold err at w
  constructor <;> apply Int.le_of_mul_le_mul_left _ (show 0<v.B by omega) <;> grind

end Cadence.Uniform.Rail
