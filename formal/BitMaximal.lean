import BitEnds

/-! The maximal finite words for the four classes, including
a direct exclusion at the very next pair. -/
namespace Ribbon.Binary.Limit
open Overlap Four Loop
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
variable {n v i x s t r k : Nat} {Y : Word} {xs ys zs : List Nat}

variable {j : Shape}

theorem bounds (j : Shape) (k : Nat) :
    2≤width j k ∧ 2≤size j ∧ width j k+2≤high j k ∧
    (j=3 → high j k%6=3) ∧ (j≠3 → high j k%2=0) := by
  have h := shape j
  have a : ∀ j : Shape, j=3 ↔ (core j+size j)%6=3 := by decide
  specialize a j
  have f : (core j+6*k+size j)%6=(core j+size j)%6 := by
    rw [show core j+6*k+size j=core j+size j+6*k by omega,Nat.add_mul_mod_self_left]
  unfold high width
  refine ⟨by omega,by omega,by omega,fun e => f.trans (a.mp e),?_⟩
  intro ne
  have u : (core j+size j)%2=0 := h.2.2.2.2.2.resolve_right (fun e => ne (a.mpr e.1))
  omega

theorem strip (l : r≤high j k) (p : 0<r)
    (f : Finite (high j k) (2*high j k+r) xs) :
    ∃ y,y<2 ∧ (j=3 → y=0) ∧ xs.take r=stripe y r := by
  have z := bounds j k
  by_cases h : j=3
  · have := z.2.2.2.1 h
    exact ⟨0,by decide,fun _ => rfl,oddFront (by omega) (by omega) l f⟩
  obtain ⟨y,a,e⟩ := evenFront (by omega) (z.2.2.2.2 h) l p f
  exact ⟨y,a,fun u => (h u).elim,e⟩

theorem lastBits (w : ys ∈ endings j) :
    BinaryWord (size j) ys ∧ ys.take 1=[0] := by
  have a : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (show ∀ j : Shape,j=0 ∨ j=1 ∨ j=2 ∨ j=3 by decide) j
  rcases a with rfl|rfl|rfl|rfl <;>
    simp [endings,show (3 : Shape).val=3 by rfl] at w <;>
    first | subst ys;unfold BinaryWord;simp;decide | rcases w with rfl|rfl <;> unfold BinaryWord <;> simp <;> decide

theorem atPeak :
    Finite (high j k) (peak j k) xs ↔ Maximal j k xs := by
  have z := bounds j k
  have h := shape j
  have pos : 0<high j k := by omega
  constructor
  · intro a
    obtain ⟨y,b,u,e⟩ := strip (r:=width j k) (by omega) (by omega) a
    let w := xs.drop (width j k)
    have q : stripe y (width j k)++w=xs := by rw [←e];exact List.take_append_drop _ _
    obtain ⟨f,_⟩ := (fit pos (r:=width j k) (by omega)).mp a.1
    have g : BinaryWord (size j) w := by
      refine ⟨?_,fun x t => f.2 x (List.mem_of_mem_drop t)⟩
      rw [show w=xs.drop (width j k) from rfl,List.length_drop,f.1,high];omega
    rw [←q] at a
    obtain ⟨_,m⟩ := (filter (stripeLength _ _) (show width j k+w.length=high j k by
      rw [g.1];rfl) pos).mp a
    obtain ⟨r,l⟩ := (terminal j k b u g).mp m
    exact ⟨w,l,r ▸ q⟩
  rintro ⟨w,t,rfl⟩
  have a := (lastBits t).1
  apply (filter (stripeLength _ _) (show width j k+w.length=high j k by rw [a.1];rfl) pos).mpr
  refine ⟨⟨by rw [List.length_append,stripeLength,a.1];rfl,?_⟩,?_⟩
  · intro x y
    rcases List.mem_append.mp y with p|p
    · exact stripeDigits h.2.2.2.2.1 _ x p
    exact a.2 _ p
  exact (terminal j k h.2.2.2.2.1 (by intro d;rw [d];rfl) a).mpr ⟨rfl,t⟩

theorem stripeFirst (x n) (p : 0<n) : (stripe x n).take 1=[x] := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem tooFar (j : Shape) (k : Nat) (xs : List Nat) :
    ¬Finite (high j k) (peak j k+1) xs := by
  intro a
  have z := bounds j k
  obtain ⟨w,l,rfl⟩ := atPeak.mp (shorter (Nat.le_succ _) a)
  obtain ⟨y,d,_,t⟩ := strip (j:=j) (k:=k) (xs:=stripe (sign j) (width j k)++w) (r:=width j k+1) (by omega) (by omega)
    (by rw [←Nat.add_assoc];exact a)
  have u : sign j<2 := (shape j).2.2.2.2.1
  have e : (sign j+width j k)%2=1 := by
    have g : ∀ j : Shape,(sign j+core j)%2=1 := by decide
    have f := g j
    unfold width;omega
  rw [List.take_append,stripeLength,Nat.add_sub_cancel_left,(lastBits l).2,
    List.take_of_length_le (by rw [stripeLength];omega),stripeAppend d] at t
  have m := congrArg (List.take 1) t
  simp only [List.take_append,stripeLength,show 1-width j k=0 by omega,
    List.take_zero,List.append_nil,stripeFirst _ _ (by omega : 0<width j k),List.cons.injEq] at m
  have eq : sign j=y := m.1
  rw [←eq,e] at t
  have f := List.append_cancel_left t
  contradiction

#print axioms atPeak
#print axioms tooFar
end Ribbon.Binary.Limit
