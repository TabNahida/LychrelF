import UniformOrder

/-! Addition across a run of time groups acts on neighboring layers
by the recurrence x' = a(x+y) modulo the difference of the bases. -/
namespace Cadence.Uniform
set_option maxHeartbeats 3000000
def span (a t : Nat) := a^t - 1

variable {a d j h g r n t : Nat} {m : Int}

theorem spanInt (pa : 1 < a) (t : Nat) :
    (span a t : Int) = (a:Int)^t - 1 := by
  have := Nat.pow_pos (n:=t) (show 0<a by omega)
  rw [span,Int.natCast_sub (by omega),Int.natCast_pow]
  rfl

theorem spanPos (pa : 1 < a) (p : 0<t) : 0 < span a t := by
  have := Nat.pow_le_pow_right (show 0<a by omega) p
  simp only [Nat.pow_one] at this
  unfold span
  omega

theorem spanUnit (pa : 1 < a) (p : 0<t) : (span a t).Coprime a := by
  let k := Nat.gcd (span a t) a
  have h : k ∣ span a t := Nat.gcd_dvd_left ..
  have hx : k ∣ a := Nat.gcd_dvd_right ..
  have u : k ∣ a^t := by
    cases t with
    | zero => omega
    | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hx _
  have := Nat.dvd_sub u h
  have hn := Nat.pow_pos (n:=t) (show 0 < a by omega)
  rw [show a^t-span a t = 1 from by unfold span; omega] at this
  exact Nat.dvd_one.mp this

structure Flow (a g d : Nat) (m : Int) where
  pos : 0 < m
  large : 4 ≤ a
  groups : 0 < g
  depth : 0 < d
  x : Nat → Nat → Int
  empty : ∀ i, x 0 i = 0
  first : ∀ i, ((a:Int)-1)*x 1 i = m
  cyclic : ∀ h i, h ≤ d → x h (i+g) = x h i
  step : ∀ h i, h < d → Cong m (x (h+1) (i+1)) (a*(x (h+1) i+x h i))

namespace Flow
variable (F : Flow a g d m)

def Turn (j n : Nat) : Prop :=
  ∀ h i, h ≤ j → Cong m (F.x h (i+n)) (F.x h i)
def Kills (j r : Nat) : Prop := ∀ i, m ∣ (r:Int)*F.x j i
include F in
theorem base : 1<a := by have := F.large; omega

theorem around (hj : j ≤ d) : F.Turn j g :=
  fun h i e => Cong.of_eq (F.cyclic h i (by omega))

theorem advance (hj : j < d) (c v : Int) (i : Nat)
    (h : ∀ k : Nat, Cong m (c*F.x j (i+k)) ((a:Int)^k*v)) (n : Nat) :
    Cong m (c*F.x (j+1) (i+n)) ((a:Int)^n*(c*F.x (j+1) i+n*v)) := by
  induction n with
  | zero => simp [Cong]
  | succ n ih =>
    rw [← Nat.add_assoc,Int.pow_succ,Int.natCast_succ]
    apply ((F.step j (i+n) hj).scale c).trans
    exact (((ih.add (h n)).scale a)).adjust (by grind) (by grind)

theorem fold (hj : j < d) (ht : F.Turn (j+1) t) {c v : Int} {i : Nat}
    (h : ∀ k : Nat, Cong m (c*F.x j (i+k)) ((a:Int)^k*v)) :
    Cong m ((span a t:Int)*c*F.x (j+1) i) ((-((a:Int)^t)*t)*v) := by
  have eq := ((ht (j+1) i (by omega)).flip.scale c).trans (F.advance hj c v i h t)
  obtain ⟨b,hb⟩ := eq
  rw [spanInt F.base]
  exact ⟨-b,by grind⟩

theorem advance0 (hj : j < d) (c : Int) (i : Nat)
    (h : ∀ i, m ∣ c*F.x j i) (n : Nat) :
    Cong m (c*F.x (j+1) (i+n)) ((a:Int)^n*(c*F.x (j+1) i)) := by
  simpa using F.advance hj c 0 i (by intro k; simpa using Cong.vanish (h (i+k))) n

theorem consume (hj : j < d) (ht : F.Turn (j+1) t)
    (h : F.Kills j r) : F.Kills (j+1) (span a t * r) := by
  intro i
  have e := F.fold hj ht (c:=r) (v:=0) (i:=i)
    (by intro k; simpa using Cong.vanish (h (i+k)))
  rw [Int.mul_zero] at e
  rw [Int.natCast_mul]
  exact e.zero

theorem length (hj : j ≤ d) (ht : F.Turn j t) :
    F.Kills j ((span a t)^j) := by
  induction j with
  | zero => intro i; simp [F.empty]
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact F.consume hj ht (ih (by omega) (fun h i h' => ht h i (by omega)))

theorem unit (hj : j ≤ d) {n : Nat} (dn : Den m (F.x j) n) : n.Coprime a := by
  have h := dn.least _ (F.length hj (F.around hj))
  have p := (spanUnit F.base F.groups).pow_left j
  have e := Nat.gcd_dvd_left n a
  have f := Nat.gcd_dvd_right n a
  rw [Nat.coprime_iff_gcd_eq_one] at p
  have he := Nat.dvd_gcd (Nat.dvd_trans e h) f
  rw [p] at he
  exact Nat.dvd_one.mp he

theorem project (hj : j < d) (h : F.Kills (j+1) r) : F.Kills j r := by
  obtain ⟨n,dn⟩ := denominator F.pos (F.x j)
  have e : n ∣ r*a := by
    apply dn.least
    intro i
    have hi := ((F.step j i hj).scale r).same (h (i+1))
    have hn := Int.dvd_mul_of_dvd_right (b:=(a:Int)) (h i)
    have ht := Int.dvd_sub hi hn
    rw [Int.natCast_mul]
    obtain ⟨u,w⟩ := ht
    exact ⟨u,by grind⟩
  obtain ⟨v,hv⟩ := (F.unit (by omega) dn).dvd_of_dvd_mul_right e
  intro i
  rw [hv,Int.natCast_mul,Int.mul_comm (n:Int),Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_right (dn.kill _)

theorem precedes (hj : j ≤ d) (hl : h ≤ j) (k : F.Kills j r) : F.Kills h r := by
  induction j with
  | zero =>
    rw [show h=0 by omega]
    exact k
  | succ j ih =>
    by_cases e : h=j+1
    · rw [e]; exact k
    · exact ih (by omega) (by omega) (F.project hj k)

end Flow
end Cadence.Uniform
