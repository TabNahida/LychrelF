import SpatialRun

namespace Spatial
open Middle (width low high pair upper lower next)
open Ordinary (orbit rev)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {b : Nat} (hb : 1<b) {a c d e g h i j k m n p q r s t u v w x y z : Nat}

def Shares (x y : Nat) := ∀ i, i<width hb x → pair hb y i=pair hb x i

def Follows (x y t : Nat) :=
  ∀ i, i≤t → Shares hb (orbit b x i) (orbit b y i)

theorem Shares.period (h : Shares hb x y) (size : width hb y=width hb x+p)
    (gap : 0<p) : Period hb y p := by
  refine ⟨gap,?_⟩
  intro i hi
  have l : i<width hb x := by omega
  rw [←mirror hb y hi,show width hb y-1-(i+p)=width hb x-1-i by omega,
    h _ (by omega),mirror hb x l,h _ l]

theorem impossible_gain (base : 3≤b) (px : 0<x) (py : 0<y)
    (a : pair hb x 0=pair hb y 0) (v : pair hb (next b x) 0=pair hb (next b y) 0)
    (g : upper hb x 0=0) (r : upper hb y 0=1) : False := by
  have f := Middle.high_column hb x 0 (Middle.width_pos hb px)
  have t := Middle.high_column hb y 0 (Middle.width_pos hb py)
  have u := bitH hb y (0+1)
  rw [g,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at f
  rw [r,Nat.mul_one] at t
  have l := Middle.low_column hb x 0
  have m := Middle.low_column hb y 0
  have ex : lower hb x 0 = 0 := rfl
  have ey : lower hb y 0 = 0 := rfl
  rw [ex] at l
  rw [ey] at m
  have hl : low hb (next b x) 0 < b := Middle.small hb _ _
  have hr : low hb (next b y) 0 < b := Middle.small hb _ _
  have hh : high hb (next b x) 0 < b := Middle.small hb _ _
  rw [pair,pair,(Middle.grows hb y py).2 r] at v
  rcases Middle.either hb (n:=x) (j:=0+1) with i|i <;>
    rcases Middle.either hb (n:=y) (j:=0+1) with j|j <;>
    rw [i] at l <;> rw [j] at m <;> simp only [Nat.mul_zero,Nat.mul_one] at l m <;> omega

theorem Follows.gap (base : 3≤b) (px : 0<x) (py : 0<y)
    (size : width hb y=width hb x+p) (h : Follows hb x y t) :
    width hb (orbit b y t)=width hb (orbit b x t)+p := by
  induction t with
  | zero => exact size
  | succ i ih =>
    have z := ih (fun j hj => h j (by omega))
    have u := (Ordinary.increasing hb px i).1
    have v := (Ordinary.increasing hb py i).1
    have a := h i (by omega) 0 (Middle.width_pos hb u)
    have c := h (i+1) (by omega) 0 (Middle.width_pos hb (Ordinary.increasing hb px _).1)
    have eq : upper hb (orbit b y i) 0=upper hb (orbit b x i) 0 := by
      rcases Middle.bit hb (n:=orbit b y i) (j:=0) with f|f <;>
        rcases Middle.bit hb (n:=orbit b x i) (j:=0) with g|g
      · omega
      · exact False.elim (impossible_gain hb base v u a c f g)
      · exact False.elim (impossible_gain hb base u v a.symm c.symm g f)
      omega
    change width hb (next b (orbit b y i))=width hb (next b (orbit b x i))+p
    rw [(Middle.grows hb _ v).1,(Middle.grows hb _ u).1,eq,z]
    omega

theorem Follows.repeat (base : 3≤b) (px : 0<x) (py : 0<y)
    (size : width hb y=width hb x+p) (d : 0<p) (h : Follows hb x y t) :
    Repeats hb y p t := by
  intro i hi
  exact Shares.period hb (h i hi) (Follows.gap hb base px py size
    (fun j hj => h j (by omega))) d

theorem Follows.wall (base : 3≤b) (px : 0<x) (py : 0<y)
    (size : width hb y=width hb x+p) (d : 0<p) (h : Follows hb x y t)
    (div : p ∣ m) (le : width hb x≤m) :
    width hb (orbit b x t) ≤ m := by
  have a := Middle.width_pos hb px
  have z := Follows.gap hb base px py size h
  have u := cap hb (Follows.repeat hb base px py size d h) (by omega)
    (show p ∣ m+p from Nat.dvd_add div (Nat.dvd_refl p)) (by omega)
  omega

end Spatial
