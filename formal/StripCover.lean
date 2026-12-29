import DecimalStrip

/-! Observe only the even cuts out to half the width. These data
determine the second iterate. If the width does not grow on the
first step, they already determine the first iterate. -/
namespace DecimalStrip
open Middle (pair next)
open Coded
set_option maxHeartbeats 800000
variable {x y n m j k : Nat}

def rest (x j : Nat) :=
  fromLow ((digits ten x).drop j) + fromLow ((digits ten x).reverse.drop j)

theorem rest_zero (x : Nat) : rest x 0=next 10 x := by
  rw [rest,List.drop_zero,List.drop_zero,(EndpointGrowth.standard_form ten x).1,
      next,Ordinary.reversal ten]
  rfl

theorem rest_last (x : Nat) : rest x (W x)=0 := by
  unfold rest W Middle.width
  rw [List.drop_eq_nil_of_le (Nat.le_refl _),List.drop_eq_nil_of_le (by simp)]
  rfl

theorem rest_step (x i : Nat) : rest x i=pair ten x i+10*rest x (i+1) := by
  unfold rest pair Middle.low Middle.high
  rw [Middle.split _ i,Middle.split _ i,Nat.mul_add]
  omega

theorem mirror (h : j<W x) : pair ten x (W x-1-j)=pair ten x j := by
  have a : Middle.high ten x j=Middle.low ten x (W x-1-j) := Middle.reflected _ h
  have b : Middle.high ten x (W x-1-j)=Middle.low ten x (W x-1-(W x-1-j)) :=
    Middle.reflected _ (show W x-1-j<W x by omega)
  rw [show W x-1-(W x-1-j)=j by omega] at b
  unfold pair
  omega

theorem restore (size : W x=W y)
    (h : ∀ i, i<W x → pair ten x i=pair ten y i) : next 10 x=next 10 y := by
  have lemma1 (n : Nat) (p : n≤W x) : rest x (W x-n)=rest y (W x-n) := by
    induction n with
    | zero =>
      rw [Nat.sub_zero,rest_last,size,rest_last]
    | succ n ih =>
      have z : W x-(n+1)<W x := by omega
      rw [rest_step x,rest_step y,h _ z,show W x-(n+1)+1=W x-n by omega,ih (by omega)]
  have v := lemma1 (W x) (Nat.le_refl _)
  rwa [Nat.sub_self,rest_zero,rest_zero] at v

theorem finish (size : W x=W y) (cap : W x≤4*m+1)
    (center : W x=4*m+1 → pair ten x (2*m)=pair ten y (2*m))
    (h : ∀ i, i<m → sums x (2*i)=sums y (2*i)) : next 10 x=next 10 y := by
  have front (j : Nat) (hj : j<2*m) : pair ten x j=pair ten y j := by
    have f := h (j/2) (by omega)
    simp only [sums,Pair.mk.injEq] at f
    rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with a|a
    · simpa only [←a] using f.1
    · simpa only [←a] using f.2
  apply restore size
  intro j hj
  by_cases hit : j<2*m
  · exact front _ hit
  by_cases mid : W x=4*m+1 ∧ j=2*m
  · rw [mid.2]; exact center mid.1
  rw [←mirror hj,←mirror (x:=y) (show j<W y by omega),←size]
  exact front _ (by omega)

def Grid (x y n m : Nat) : Prop :=
  W x=W y ∧ 2*m≤W x ∧ W x≤4*m ∧
    ∀ i, i<m → readings x (2*i) n=readings y (2*i) n

theorem common_width (hx : 0<x) (hy : 0<y) (h : Grid x y n m) (pos : 0<n) :
    W (next 10 x) = W (next 10 y) := by
  obtain ⟨w,_,cap,obs⟩ := h
  have hw : 0<W x := Middle.width_pos ten hx
  have z := entry (obs 0 (by omega)) pos
  have f : factor x=factor y := congrArg Prod.fst z
  have c : Middle.upper ten x 0=Middle.upper ten y 0 := by
    unfold factor at f
    have b := Middle.bit ten (n:=x) (j:=0)
    have d := Middle.bit ten (n:=y) (j:=0)
    split at f <;> split at f <;> omega
  unfold W at w ⊢
  rw [(Middle.grows ten _ hx).1,(Middle.grows ten _ hy).1,c,w]

theorem exposed {x : Nat} (b : W x=2*j) (g : W (next 10 x)=2*j+1) :
    pair ten (next 10 x) j + 2 = 2*((cut x j).a + (cut x j).c) := by
  have wx : 0<x := by
    by_cases z : x=0
    · subst x
      have e : W (next 10 0)=0 := by decide +kernel
      omega
    omega
  have one : Middle.upper ten x 0=1 := by
    have e := (Middle.grows ten x wx).1
    unfold W at b g
    omega
  have c : Middle.upper ten x j = Middle.lower ten x j := by
    have z : Middle.width ten x-j=j := by unfold W at b; omega
    rw [Middle.upper,z]; rfl
  have a := Middle.either ten (n:=x) (j:=j)
  have m : Middle.high ten (next 10 x) j=Middle.low ten (next 10 x) j := by
    have h : Middle.high ten (next 10 x) j =
        Middle.low ten (next 10 x) (W (next 10 x)-1-j) :=
      Middle.reflected _ (show j<W (next 10 x) by omega)
    rwa [show W (next 10 x)-1-j=j by omega] at h
  simp only [pair,cut,one,↓reduceIte,c]
  omega

theorem second (hx : 0<x) (hy : 0<y) (h : Grid x y n m)
    (cnt : n=9 ∨ n=6 ∧ W (next 10 x)=W x+1) : O x 2=O y 2 := by
  have size := common_width hx hy h (by omega)
  obtain ⟨w,p,cap,obs⟩ := h
  have bound : W (next 10 x) ≤ W x+1 := (Middle.length_step ten _).2
  have hxw : 0<W x := Middle.width_pos ten hx
  apply finish size (m:=m) (by omega)
  · intro z
    have c := entry (obs (m-1) (by omega)) (i:=0) (by omega)
    have d : cut x (2*(m-1)+2)=cut y (2*(m-1)+2) :=
      congrArg (fun p => p.2.2) c
    rw [show 2*(m-1)+2=2*m by omega] at d
    have s0 := exposed (x:=x) (j:=2*m) (by omega) (by omega)
    have s1 := exposed (x:=y) (j:=2*m) (by omega) (by omega)
    rw [d] at s0
    omega
  intro i hi
  rcases cnt with rfl|⟨rfl,g⟩
  · exact (nine hx hy (by omega) (by omega) (obs i hi)).1 1 (by decide) (by decide)
  · exact (six hx hy (by omega) (by omega) g (obs i hi)).1 1 (by decide) (by decide)

theorem first (hx : 0<x) (hy : 0<y) (h : Grid x y 9 m)
    (flat : W (next 10 x)=W x) : O x 1=O y 1 := by
  obtain ⟨w,p,cap,obs⟩ := h
  have e := (Middle.grows ten x hx).1
  have d : D x 0=1 := by
    have z : Middle.upper ten x 0=0 := by unfold W at flat; omega
    change factor x=1
    simp [factor,z]
  apply finish w (m:=m) (by omega) (by intro h; omega)
  intro i hi
  have a : 2*i+2≤W x := by omega
  have b : 2*i+2≤W y := by omega
  have t := (recorded hx hy a b (entry (obs i hi) (show 0<9 by decide))).2
  rw [d] at t
  exact ordinary_input t ((nine hx hy a b (obs i hi)).1 1 (by decide) (by decide))

end DecimalStrip
