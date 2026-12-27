import FareyWide

/-! Two full copies of an odd high word and a prefix of a third.
The state transition uses the digit complement of the low side. -/
namespace Ribbon.Farey.Alt
open Overlap
set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

variable {a b i j k n r s t x y u v m : Nat} {p q h P Q H f g : State}

def trial (y a : Nat) (r : Nat) (h : State) := if r=0 then some 0 else next y a h

def run : Nat → Nat → Nat → Nat → State → State → State → State → State → Bool
  | 0,_,_,_,p,q,_,f,g => p==f && q==g
  | k+1,r,a,b,p,q,h,f,g =>
    [0,1,2].any fun y =>
      match next y a p, next y b q, trial y a r h with
      | some P,some Q,some H => run k (r-1) b a P Q H f g
      | _,_,_ => false

def matchAt (v r : Nat) (a b : Nat) (p q h : State) := run v r a b p q h q h

def stop (v r : Nat) :=
  ∀ a b : Fin 3, a≠b → ∀ p q h : State, matchAt v r a.val b.val p q h=false


def win (v r : Nat) :=
  ∃ a b : Fin 3, a≠b ∧ ∃ p q h : State, matchAt v r a.val b.val p q h=true

/-- No third run is active, so the initial value of h is ignored. -/
theorem idle (k : Nat) : run k 0 a b p q h f g=run k 0 a b p q 0 f g := by
  cases k with
  | zero => rfl
  | succ k => rw [run,run];rfl

theorem cycle : ∀ a b : Fin 3, a≠b → ∀ p q f g : State,
    run 12 0 a.val b.val p q 0 f g=run 4 0 a.val b.val p q 0 f g := by decide +kernel

def extra (v : Nat) := if v%8=1 then 1 else 3

theorem win3 : win 3 (extra 3) := by unfold win;decide +kernel
theorem win5 : win 5 (extra 5) := by unfold win;decide +kernel
theorem win7 : win 7 (extra 7) := by unfold win;decide +kernel
theorem win9 : win 9 (extra 9) := by unfold win;decide +kernel
theorem win11 : win 11 (extra 11) := by unfold win;decide +kernel
theorem win13 : win 13 (extra 13) := by unfold win;decide +kernel
theorem win15 : win 15 (extra 15) := by unfold win;decide +kernel

theorem stop5 : stop 5 (extra 5+1) := by unfold stop;decide +kernel
theorem stop7 : stop 7 (extra 7+1) := by unfold stop;decide +kernel
theorem stop9 : stop 9 (extra 9+1) := by unfold stop;decide +kernel
theorem stop11 : stop 11 (extra 11+1) := by unfold stop;decide +kernel
theorem stop13 : stop 13 (extra 13+1) := by unfold stop;decide +kernel
theorem stop15 : stop 15 (extra 15+1) := by unfold stop;decide +kernel

theorem reduce (ha : a<3) (hb : b<3) (ne : a≠b) (le : r+4≤n) :
    run (n+8) r a b p q h f g=run n r a b p q h f g := by
  induction n using Nat.strongRecOn generalizing r a b p q h with
  | ind n ih =>
    by_cases l : n=4
    · subst n
      have : r=0 := by omega
      subst r
      rw [idle 12,idle 4]
      exact cycle ⟨a,ha⟩ ⟨b,hb⟩ (by intro e;exact ne (congrArg Fin.val e)) p q f g
    cases n with
    | zero => omega
    | succ n =>
      rw [show n+1+8=n+8+1 by omega,run,run]
      apply congrArg (List.any [0,1,2])
      funext y
      split
      · exact ih n (by omega) hb ha ne.symm (by omega)
      rfl

theorem outcome (hv : 3≤v) (odd : v%2=1) :
    win v (extra v) ∧ (v≠3 → stop v (extra v+1)) := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases l : v<17
    · rcases show v=3 ∨ v=5 ∨ v=7 ∨ v=9 ∨ v=11 ∨ v=13 ∨ v=15 by omega with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨win3,by simp⟩
      · exact ⟨win5,fun _ => stop5⟩
      · exact ⟨win7,fun _ => stop7⟩
      · exact ⟨win9,fun _ => stop9⟩
      · exact ⟨win11,fun _ => stop11⟩
      · exact ⟨win13,fun _ => stop13⟩
      · exact ⟨win15,fun _ => stop15⟩
    obtain ⟨z,t⟩ := ih (v-8) (by omega) (by omega) (by omega)
    have e : extra v=extra (v-8) := by unfold extra;rw [show v%8=(v-8)%8 by omega]
    have x (r) (hr : r≤4) (a b : Fin 3) (ne : a≠b) (p q h) :
        matchAt v r a.val b.val p q h=matchAt (v-8) r a.val b.val p q h := by
      unfold matchAt
      have s := reduce (n:=v-8) (r:=r) (p:=p) (q:=q) (h:=h) (f:=q) (g:=h)
        a.isLt b.isLt (by exact fun f => ne (Fin.ext f)) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 8≤v)] at s
    have y : extra (v-8)≤3 := by unfold extra;split <;> omega
    rw [e]
    constructor
    · obtain ⟨a,b,ne,p,q,h,g⟩ := z
      exact ⟨a,b,ne,p,q,h,(x _ (by omega) a b ne p q h).trans g⟩
    intro _ a b ne p q h
    exact (x _ (by omega) a b ne p q h).trans (t (by omega) a b ne p q h)

/-- Direct short checks. In the ten-column check, the third copy
of a three-letter word is followed by its first letter once more. -/
def follow (a b : Nat) (Y : Word) (p : State) : Nat → Bool
  | 0 => true
  | k+1 => match next (Y 0) a p with
    | none => false
    | some r => follow b a (Shift Y 1) r k

def three (x y z : Nat) : Word := fun i => if i%3=0 then x else if i%3=1 then y else z

theorem smallOne : ∀ a b : Fin 3, a≠b → ∀ x : Fin 3, ∀ p : State,
    follow a.val b.val (fun _ => x.val) p 4=false := by decide +kernel

theorem smallThree : ∀ a b : Fin 3, a≠b → ∀ x y z : Fin 3, ∀ p : State,
    follow a.val b.val (three x.val y.val z.val) p 10=false := by decide +kernel

#print axioms outcome
end Ribbon.Farey.Alt
