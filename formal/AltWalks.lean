import AltDistinct

/-! Enumerate the high words of the ternary double walk. No
identification of paths or words is made in this enumeration. -/
namespace Ribbon.Farey.Alt
open Overlap AltCount
set_option maxHeartbeats 60000000
set_option maxRecDepth 4096

variable {a b k n r y v : Nat} {p q h f g : State}

/-- All admissible words. The other full copy starts at q, and
a third copy checked only through r letters starts at h. -/
def walks : Nat → Nat → Nat → Nat → State → State → State → State → State → List (List Nat)
  | 0,_,_,_,p,q,_,f,g => if p=f ∧ q=g then [[]] else []
  | k+1,r,a,b,p,q,h,f,g =>
      [0,1,2].flatMap fun y =>
        match next y a p,next y b q,trial y a r h with
        | some P,some Q,some H => (walks k (r-1) b a P Q H f g).map (y :: ·)
        | _,_,_ => []

theorem zeroH (k : Nat) : walks k 0 a b p q h f g=walks k 0 a b p q 0 f g := by
  cases k <;> rw [walks,walks] <;> rfl

theorem pathCycle : ∀ a b : Fin 3,a≠b → ∀ p q f g : State,
    (walks 12 0 a.val b.val p q 0 f g).length=(walks 4 0 a.val b.val p q 0 f g).length := by
  decide +kernel

theorem appendCount {α β : Type} (xs : List α) {F G : α → List β}
    (e : ∀ x,(F x).length=(G x).length) :
    (xs.flatMap F).length=(xs.flatMap G).length := by
  induction xs <;> simp_all

theorem pathReduce (ha : a<3) (hb : b<3) (ne : a≠b) (le : r+4≤n) :
    (walks (n+8) r a b p q h f g).length=(walks n r a b p q h f g).length := by
  induction n using Nat.strongRecOn generalizing a b p q h r with
  | ind n ih =>
    by_cases l : n=4
    · subst n
      have : r=0 := by omega
      subst r
      rw [zeroH (4+8),zeroH 4]
      exact pathCycle ⟨a,ha⟩ ⟨b,hb⟩ (by intro e;exact ne (congrArg Fin.val e)) p q f g
    cases n with
    | zero => omega
    | succ n =>
      rw [show n+1+8=n+8+1 by omega,walks,walks]
      apply appendCount
      intro y
      split
      · rw [List.length_map,List.length_map]
        exact ih n (by omega) hb ha ne.symm (by omega)
      rfl

def first (w : List Nat) := w.headD 0

theorem sameFirst (ha : a<3) (hb : b<3) (ne : a≠b) (le : r+5≤n) :
    (walks (n+8) r a b p q h f g).map first=(walks n r a b p q h f g).map first := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show n+1+8=n+8+1 by omega,walks,walks,List.map_flatMap,List.map_flatMap]
    apply congrArg (List.flatMap · [0,1,2])
    funext y
    split
    · simp only [List.map_map,Function.comp_def,first,List.headD_cons,List.map_const']
      rw [pathReduce hb ha ne.symm (by omega)]
    rfl

#print axioms pathCycle
end Ribbon.Farey.Alt
