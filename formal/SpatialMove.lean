import SpatialBreak

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

theorem passes (base : 3≤b) (h : Period hb x p) (k : Period hb (next b x) e)
    (fit : p+e<width hb (next b x)) : Period hb (next b x) p := by
  let y := next b x
  let n := width hb y
  change p+e<n at fit
  have le : n ≤ width hb x+1 := (Middle.length_step hb x).2
  have inside (i : Nat) (l : 0<i) (u : i+p+1<n) : low hb y (i+p)=low hb y i := by
    by_cases s : low hb y (i+p)=low hb y i
    · exact s
    obtain ⟨c,a⟩ := loose hb h (i:=i) (by omega) s
    exact False.elim (blocked hb base h k fit c (a 0 l))
  have inner (i : Nat) (l : 0<i) (u : i+p+1<n) :
      pair hb y (i+p)=pair hb y i := by
    have a := inside (n-1-(i+p)) (by omega) (by omega)
    rw [show n-1-(i+p)+p=n-1-i by omega] at a
    unfold n at a
    rw [pair,pair,inside i l u,Guard.mirror hb y (show i+p<n by omega),
      Guard.mirror hb y (show i<n by omega),a]
  have pe := k.1
  have out : pair hb y p=pair hb y 0 := by
    have a : pair hb y (e+p)=pair hb y p := by rw [Nat.add_comm];exact k.2 p fit
    by_cases eq : p+e+1=n
    · have r := mirror hb y (i:=e+p) (show e+p<n by omega)
      rw [show width hb y-1-(e+p)=0 by change n-1-(e+p)=0;omega] at r
      exact a.symm.trans r.symm
    rw [inner e pe (by omega)] at a
    have v := k.2 0 (show 0+e<n by omega)
    rw [Nat.zero_add] at v
    exact a.symm.trans v
  refine ⟨h.1,?_⟩
  intro i hi
  change i+p<n at hi
  by_cases z : i=0
  · subst i; rw [Nat.zero_add]; exact out
  by_cases l : i+p+1<n
  · exact inner i (by omega) l
  change pair hb y _ = pair hb y _
  rw [←mirror hb y hi,←mirror hb y (i:=i) (show i<n by omega),
    show width hb y-1-(i+p)=0 by change n-1-(i+p)=0;omega,
    show width hb y-1-i=p by change n-1-i=p;omega]
  exact out.symm

end Spatial
