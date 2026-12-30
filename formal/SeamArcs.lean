import SeamRead

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768
variable {x y j k i n m p t u v d r : Nat}

/-- A transducer step consumes a sum, emits the next sum and moves
one position inward. The target encodes the two carries together. -/
def pack (d : Nat) (g : Gate) :=
  (if d=10 then 4 else 0)+2*g.a+g.c

theorem unpack {g : Gate} (m : d=1 ∨ d=10) (h : g.good d) :
    radix (pack d g)=d ∧ gate (pack d g)=g := by
  rcases g with ⟨a,c⟩
  rcases h with ⟨s,l⟩
  rcases m with rfl|rfl <;> simp [radix,gate,pack] at * <;>
    split <;> omega

structure Arc where
  src : Nat
  dst : Nat
  inner : Nat

def move (z q h : Nat) : Option Arc :=
  let a := q+10*(gate z).a
  let b := radix z*h+9
  let c := q+(gate z).c
  if b≤a ∧ a≤b+radix z then
    some ⟨q,h+c%10,pack (radix z) ⟨a-b,c/10⟩⟩
  else none

def arcs (z : Nat) : List Arc :=
  (List.range 19).flatMap fun q => (List.range 10).filterMap (move z q)

theorem listed {g : Gate} {a b q l h : Nat} (s : g.good (radix a))
    (r : Cell (radix a) (gate a) g q h l) (e : b=h+l) :
    (⟨q,b,pack (radix a) g⟩ : Arc) ∈ arcs a := by
  obtain ⟨lim,hh,hl,high,low⟩ := r
  subst b
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr (by omega),List.mem_filterMap.mpr
    ⟨h,List.mem_range.mpr (by omega),?_⟩⟩
  have h₁ : q+10*(gate a).a - (radix a*h+9)=g.a := by omega
  have h₂ : (q+(gate a).c)/10=g.c := by omega
  have h₃ : (q+(gate a).c)%10=l := by omega
  have h₄ : radix a*h+9≤q+10*(gate a).a ∧ q+10*(gate a).a≤radix a*h+9+radix a := by
    have := s.1
    omega
  simp [move,h₄,h₁,h₂,h₃]

open DecimalExtension (Sheet cell)

def letter (S : Sheet) (t j z : Nat) := S.D t=radix z ∧ S.G t j=gate z

theorem cell_arc {S : Sheet} (c : cell S t j) (m : letter S t j i) :
    ∃ e ∈ arcs i, e.src=S.Q t j ∧ e.dst=S.Q (t+1) j ∧
      letter S t (j+1) e.inner := by
  obtain ⟨p,_,s,h,l,r,b⟩ := c
  dsimp only at p s r
  have z := unpack p s
  rw [m.1] at s z
  rw [m.1,m.2] at r
  exact ⟨⟨_,_,pack (radix i) (S.G t (j+1))⟩,listed s r b,rfl,rfl,m.1.trans z.1.symm,z.2.symm⟩

end DecimalSeam
