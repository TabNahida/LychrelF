import SpatialCarry

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

theorem first (start : pair hb x 0=b-1) (g : upper hb x 0=1) :
    pair hb (next b x) 0=b := by
  have hn : 0<x := by
    apply Middle.positive hb
    by_cases z : width hb x=0
    · simp [upper,z,Middle.carry] at g
    omega
  have a : Neutral hb x 1 := by
    intro i h; rw [show i=0 by omega]; exact start
  rw [pair,Neutral.flatLow hb a (by decide),(Middle.grows hb x hn).2 g]
  omega

/-- The hard case is an initial run of b-1 sums, with a low carry
entering the second copy. An output period reaching back into this
initial run is impossible. -/
theorem past (h : Period hb x p) (k : Period hb (next b x) e)
    (fit : p+e+1 < width hb (next b x))
    (c : lower hb x p=1) (s : pair hb x 0=b-1) :
    low hb (next b x) (e+p)=low hb (next b x) e := by
  have len := (Middle.length_step hb x).2
  have pp := h.1
  have pe := k.1
  by_cases same : low hb (next b x) (e+p)=low hb (next b x) e
  · exact same
  have z := (loose hb h (i:=e) (by omega) same).2
  have d := second_digit hb h (by omega) c s
  have hi : high hb (next b x) p < b := Middle.small hb _ _
  rcases Middle.bit hb (n:=x) (j:=0) with g|g
  · have u := Period.position hb k (i:=p) (by omega)
    have r := Nat.mod_lt p pe
    rw [pair,pair,d,Neutral.flatLow hb z r,Neutral.flatHigh hb z (by omega) g r] at u
    omega
  · have u := k.2 0 (by omega)
    rw [Nat.zero_add,first hb s g,pair,Neutral.newHigh hb z (by omega) g pe] at u
    have l : low hb (next b x) e < b := Middle.small hb _ _
    omega

theorem imbalance (k : Period hb (next b x) e)
    (eq : width hb (next b x)=p+e+r+1)
    (join : low hb (next b x) (e+p)=low hb (next b x) e) :
    pair hb (next b x) 0 + low hb (next b x) r =
      pair hb (next b x) p + low hb (next b x) (r+p) := by
  have a := k.2 0 (by omega)
  have f := k.2 p (by omega)
  rw [Nat.zero_add,pair,Guard.mirror hb _ (by omega),
    show width hb (next b x)-1-e=r+p by omega] at a
  rw [Nat.add_comm p e,pair,join,Guard.mirror hb _ (by omega),
    show width hb (next b x)-1-(e+p)=r by omega] at f
  omega

theorem blocked (base : 3≤b) (h : Period hb x p) (k : Period hb (next b x) e)
    (fit : p+e<width hb (next b x)) (c : lower hb x p=1) (s : pair hb x 0=b-1) :
    False := by
  let r := width hb (next b x)-1-p-e
  have eq : width hb (next b x)=p+e+r+1 := by unfold r; omega
  have pe := k.1
  have len := (Middle.length_step hb x).2
  have v : pair hb (next b x) p < b := by
    rw [pair,second_digit hb h (by omega) c s,Nat.zero_add]
    exact Middle.small hb _ _
  have rp : 0<r := by
    by_cases z : r=0
    · have d := k.2 p (by omega)
      rw [←mirror hb _ fit,show width hb (next b x)-1-(p+e)=0 by omega] at d
      rcases Middle.bit hb (n:=x) (j:=0) with g|g
      · have f : Neutral hb x 1 := by intro i hi; rwa [show i=0 by omega]
        rw [pair,Neutral.flatLow hb f (by decide),Neutral.flatHigh hb f (by omega) g (by decide)] at d
        omega
      rw [first hb s g] at d
      omega
    omega
  have a := imbalance hb k eq (past hb h k (by omega) c s)
  have u := plus_one hb h (i:=r) (by omega)
  rcases Middle.bit hb (n:=x) (j:=0) with g|g
  · have z : Neutral hb x 1 := by intro i hi; rwa [show i=0 by omega]
    rw [pair,Neutral.flatLow hb z (by decide),Neutral.flatHigh hb z (by omega) g (by decide)] at a
    omega
  rw [first hb s g] at a
  have y := (loose hb h (i:=r) (by omega) (by omega)).2
  have d := k.2 p (by omega)
  have f : pair hb (next b x) r=pair hb (next b x) p := by
    rw [←d,←mirror hb _ fit,show width hb (next b x)-1-(p+e)=r by omega]
  rw [pair,Neutral.newHigh hb y (by omega) g rp] at f
  have bnd : low hb (next b x) (r+p) < b := Middle.small hb _ _
  omega

end Spatial
