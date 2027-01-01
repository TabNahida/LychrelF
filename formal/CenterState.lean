import CenterRoot

/-! A mask stores all possible carry pairs at a centre.
Read a new pair from the centre outwards, high digit first. -/
namespace DecimalObstruction
open Coded ImagePairs DecimalAncestor
set_option maxHeartbeats 2300000
variable {u v w l r : W} {x y z b n : Nat} {s t : Cut} {a c : D}

abbrev Mask := Cut → Bool

def live (m : Mask) := m .a || m .b || m .c || m .d

def extend (m : Mask) (x y : Nat) : Mask
  | .a => (x == y && m .a) || (x == y+1 && m .c)
  | .b => (x == y && m .b) || (x+1 == y && m .d)
  | .c => (x == y && x != 9 && m .d) || (x == y+1 && m .b) ||
            (x == 0 && y == 9 && m .c)
  | .d => (x == y && x != 0 && m .c) || (x+1 == y && m .a) ||
            (x == 9 && y == 0 && m .d)

def Exact (m : Mask) (w : W) := ∀ s, m s=true ↔ Arrives s w

theorem include_pair (m : Mask) (e : Column s t n a.val c.val)
    (hit : m t=true) : extend m a.val c.val s=true := by
  cases s <;> cases t <;>
    simp only [Column,Cut.hi,Cut.lo,extend,hit,Bool.or_eq_true,Bool.and_eq_true,
      beq_iff_eq,bne_iff_ne,eq_self,and_true] at * <;> omega

theorem strip_pair (m : Mask) (e : extend m a.val c.val s=true) :
    ∃ t n, Column s t n a.val c.val ∧ m t=true := by
  cases s <;> simp only [extend,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at e
  · rcases e with ⟨eq,h⟩|⟨eq,h⟩
    · exact ⟨.a,a.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.c,c.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
  · rcases e with ⟨eq,h⟩|⟨eq,h⟩
    · exact ⟨.b,9+a.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.d,10+a.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
  · rcases e with (⟨⟨eq,b⟩,h⟩|⟨eq,h⟩)|⟨⟨z,u⟩,h⟩
    · exact ⟨.d,10+a.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.b,10+c.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.c,9,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
  · rcases e with (⟨⟨eq,b⟩,h⟩|⟨eq,h⟩)|⟨⟨z,u⟩,h⟩
    · exact ⟨.c,a.val-1,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.a,a.val,by simp [Column,Cut.hi,Cut.lo];omega,h⟩
    · exact ⟨.d,9,by simp [Column,Cut.hi,Cut.lo];omega,h⟩

variable {m : Mask}

theorem wrapped (exact : Exact m v) (a c : D) :
    Exact (extend m a.val c.val) (wrap a v c) := by
  intro s
  constructor
  · intro h
    obtain ⟨t,n,edge,ok⟩ := strip_pair (a:=a) (c:=c) m h
    obtain ⟨w,l,e,_⟩ := buildStep (x:=a) (y:=c) edge ((exact t).mp ok)
    exact ⟨w,l,e⟩
  · intro h
    obtain ⟨t,n,edge,g⟩ := peelStep h
    exact include_pair (a:=a) (c:=c) m edge ((exact t).mpr g)

theorem support (e : Exact m v) : Supports v ↔ live m=true := by
  simp only [live,Bool.or_eq_true]
  constructor
  · rintro ⟨s,h⟩
    have z := (e s).mpr h
    cases s <;> simp [z]
  · rintro (((h|h)|h)|h)
    · exact ⟨.a,(e .a).mp h⟩
    · exact ⟨.b,(e .b).mp h⟩
    · exact ⟨.c,(e .c).mp h⟩
    · exact ⟨.d,(e .d).mp h⟩

theorem start (z : Option D) : Exact (accepts z) (middle z) :=
  fun s => (fits s z).symm

#print axioms wrapped
end DecimalObstruction
