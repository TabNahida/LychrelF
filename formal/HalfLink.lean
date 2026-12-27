import HalfCore

/-! Exact connection of the bit transducer to ordinary binary reverse-and-add. -/
namespace Half
open Coded Middle Shift Slow RunShell
set_option maxHeartbeats 2700000
variable {n m l i j : Nat} {x y z : Bits}

def slice (x : Bits) : Slice := ⟨x.length,value x,value x.reverse⟩
def num (d : Nat) (x : Bits) := ((ends 2 d).wrap 2 (slice x)).val

theorem view (d : Nat) (h : d<2) (x : Bits) : View 2 d (num d x) (slice x) :=
  ⟨h,⟨x,rfl,rfl,rfl⟩,rfl⟩

theorem widthNum (d : Nat) (h : d<2) (x : Bits) :
    width base (num d x)=x.length+4 := ((view d h x).basic base).1

theorem fromAt (a : At base n i) (w : 4≤width base n) : ∃ x, n=num i x := by
  obtain ⟨u,h,e,g⟩ := present a w
  obtain ⟨x,l,v,b⟩ := e
  have eq : slice x=u := by cases u;simp_all [slice]
  rw [← eq] at g
  exact ⟨x,g.symm⟩

theorem numUnique (h : num 0 x=num 0 y) : x=y := by
  have l : x.length=y.length := by
    have w := congrArg (width base) h
    rw [widthNum _ (by decide),widthNum _ (by decide)] at w;omega
  apply unique l
  change (2*2^x.length+value x)*4+0=(2*2^y.length+value y)*4+0 at h
  rw [l] at h
  omega

theorem firstStep (x : Bits) :
    next 2 (num 0 x)=(2*2^x.length+mirrorSum x)*4+1 := by
  rw [next,((view 0 (by decide) x).basic base).2]
  change (2*2^x.length+value x)*4+0 + ((0*2^x.length+value x.reverse)*4+1) = _
  rw [Nat.zero_mul,mirrorSum]
  omega

theorem secondStep (x : Bits) :
    next 2 (num 1 x)=(5*2^x.length+mirrorSum x+1)*4 := by
  rw [next,((view 1 (by decide) x).basic base).2]
  change (3*2^x.length+value x)*4+1 + ((2*2^x.length+value x.reverse)*4+3) = _
  rw [mirrorSum];omega

theorem Step.value (h : Step x y) :
    atTime 2 (num 0 x) 2=num 0 y := by
  obtain ⟨z,rfl,d,f,g⟩ := h
  have a := f.eq
  have b := g.eq
  simp only [show (0:Bit).val=0 by rfl,show (1:Bit).val=1 by rfl,Nat.zero_mul,Nat.one_mul] at a b
  have l := f.len
  have e : next 2 (num 0 x) = num 1 d := by
    rw [firstStep]
    change _=(3*2^d.length+Coded.value d)*4+1
    rw [l];omega
  change next 2 (next 2 (num 0 x))=_
  rw [e,secondStep]
  change _=(2*2^(List.length ((1:Bit)::z))+Coded.value (1::z))*4+0
  rw [List.length_cons,Nat.pow_succ,headVal,g.len,l,show (1:Bit).val=1 by rfl]
  rw [l] at *
  omega

theorem toStep (h : next 2 (num 0 x)=num 1 y) (g : next 2 (num 1 y)=num 0 z)
    (l : y.length=x.length) (k : z.length=y.length+1) : Step x z := by
  rw [firstStep] at h
  rw [secondStep] at g
  change _=(3*2^y.length+value y)*4+1 at h
  change _=(2*2^z.length+value z)*4+0 at g
  have b := small z
  rw [l] at h
  rw [k,Nat.pow_succ] at g b
  obtain ⟨u,t,e⟩ := EndpointGrowth.fixed_width base y.length (mirrorSum y+1) (by omega)
  refine ⟨u,unique (by rw [List.length_cons,t,k]) ?_,y,⟨l,?_⟩,⟨t,?_⟩⟩
  · rw [headVal,t,e,show (1:Bit).val=1 by rfl];omega
  · rw [show (1:Bit).val=1 by rfl,show (0:Bit).val=0 by rfl];omega
  · rw [show (1:Bit).val=1 by rfl,show (0:Bit).val=0 by rfl,Nat.zero_mul,e,Nat.zero_add]

theorem stepRound (size : 4≤width base (sample 2 1 n i))
    (z : Round base (sample 2 1 n i) 1)
    (e : sample 2 1 n i=num 0 x) (f : sample 2 1 n (i+1)=num 0 y) : Step x y := by
  have t := z.atStep (by decide) (Nat.lt_of_lt_of_le (by decide : 1<4) size) (Nat.le_refl 1)
  have m : width base (next 2 (sample 2 1 n i))=width base (sample 2 1 n i) := z.held
  obtain ⟨u,q⟩ := fromAt (i:=1) (n:=next 2 (sample 2 1 n i)) t (by rw [m];exact size)
  have g := z.widths (Nat.lt_of_lt_of_le (by decide : 1<4) size)
  rw [← later,e,f] at g
  rw [later] at f
  change next 2 (next 2 (sample 2 1 n i))=num 0 y at f
  rw [q] at f m
  rw [e] at q m
  rw [widthNum _ (by decide),widthNum _ (by decide)] at m g
  exact toStep q f (by omega) (by omega)

theorem track (h : Regime base 1 n) :
    ∃ w : Nat → Bits, (∀ i, sample 2 1 n i=num 0 (w i)) ∧
      ∀ i, Step (w i) (w (i+1)) := by
  have size (i : Nat) : 4≤width base (sample 2 1 n i) := by
    rw [h.size (by decide)]
    exact Nat.le_trans h.1 (Nat.le_add_right _ _)
  have a (i : Nat) := fromAt (h.outer (by decide) i) (size i)
  let w (i : Nat) := Classical.choose (a i)
  have e (i : Nat) : sample 2 1 n i=num 0 (w i) := Classical.choose_spec (a i)
  exact ⟨w,e,fun i => stepRound (size i) (h.round (by decide) i) (e i) (e (i+1))⟩

theorem padded (x : Bits) : num 0 (pad x)=(expand 2 0 (slice x) 1).val := by
  change (2*2^(pad x).length+value (pad x))*4+0=
    (2*2^(1+x.length+1)+((1*2^x.length+value x)*2+0))*4+0
  rw [pad,frameLen,frameVal,show (1:Bit).val=1 by rfl,show (0:Bit).val=0 by rfl,
    show 1+x.length+1=x.length+2 by omega]

theorem two (h : Step x y) (k : Step y (pad x)) : Test base 1 1 (num 0 x) := by
  refine ⟨by rw [widthNum _ (by decide)];omega,by decide,?_⟩
  change Match 2 _ 1 _ (atTime 2 (num 0 x) (2+2))
  rw [sum,h.value,k.value,padded]
  exact (view 0 (by decide) x).formula base 1

#print axioms track
#print axioms two
end Half
