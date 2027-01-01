import NineEntry

/-! Convert a rational growth inequality per *pair* of digits into an
integer power of ten per digit. Both endpoint comparisons use powers
of integers. No floating point estimates enter the result. -/
namespace Nine
open PellMiddle
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem round_down {p b h c n M E : Nat} (pos : 0 < b)
    (first : 10^h ≤ c^200) {a : Nat} (gain : b^200 * 10^a ≤ p^200)
    (len : 200*E ≤ h+a*n) (large : p^n*c ≤ b^n*M) : 10^E ≤ M := by
  apply (Nat.pow_le_pow_iff_left (by decide : 200≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos pos : 0 < b^n) : 0 < (b^n)^200)
  rw [← Nat.mul_pow (b^n) M]
  apply Nat.le_trans _ (Nat.pow_le_pow_left large _)
  calc
    _ = (b^200)^n * 10^(200*E) := by
      rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm n 200,← Nat.pow_mul,Nat.mul_comm E 200]
    _ ≤ (b^200)^n * 10^(h+a*n) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) len)
    _ = (b^200*10^a)^n * 10^h := by
      rw [Nat.pow_add,Nat.mul_pow,← Nat.pow_mul 10 a n]; ac_rfl
    _ ≤ (p^200)^n*c^200 := Nat.mul_le_mul (Nat.pow_le_pow_left gain _) first
    _ = (p^n*c)^200 := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 200 n]

def evenResult := ∀ n, 10^(123*(58+2*n)/200-8) ≤
    tally (58+2*n) (reaches (47+2*n))

def oddResult := ∀ n, 10^(121*(45+2*n)/200-8) ≤
    tally (45+2*n) (reaches (33+2*n))

theorem from_even {u : Node} (e : u.states=[1143976384281064])
    (h : ∀ n, 17^n*1831108351686458958070 ≤ 1^n*count (0+2*21+2*n) u) :
    evenResult := by
  intro n
  let m := 0+2*21+2*n
  have s := even_copies e m
  rw [show m+16=58+2*n by unfold m; omega,show m+5=47+2*n by unfold m; omega] at s
  apply Nat.le_trans _ s
  apply round_down (b:=1) (p:=17) (n:=n) (a:=246) (h:=5534)
      (c:=7938000*1831108351686458958070) (by decide) (by decide +kernel)
      (by decide +kernel) (by omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (1^n)]
  exact Nat.mul_le_mul_left _ (h n)

theorem from_odd {u : Node} (e : u.states=[1143976384281026])
    (h : ∀ n, 1623^n*72557879279209 ≤ 100^n*count (1+2*14+2*n) u) :
    oddResult := by
  intro n
  let m := 1+2*14+2*n
  have s := odd_copies e m
  rw [show m+16=45+2*n by unfold m; omega,show m+4=33+2*n by unfold m; omega] at s
  apply Nat.le_trans _ s
  apply round_down (b:=100) (p:=1623) (n:=n) (a:=242) (h:=3845)
      (c:=364500*72557879279209) (by decide) (by decide +kernel)
      (by decide +kernel) (by omega)
  rw [Nat.mul_left_comm,Nat.mul_left_comm (100^n)]
  exact Nat.mul_le_mul_left _ (h n)

end Nine
