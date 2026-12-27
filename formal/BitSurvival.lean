import BitEffects

/-! Three laps suffice at even period. A surviving initial state
is fixed by three iterations of the effect, including a genuine
three-cycle for the opposite phase of the alternating high input. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def travel (s p : Nat) : Nat → Nat
  | 0 => p
  | n+1 => view s (travel s p n)

theorem bound : ∀ s : Fin 75,∀ p : Fin 5,view s p≤4 := by decide +kernel

theorem travelBound (h : s<75) (p : Fin 4) (n) : travel s p n≤4 := by
  induction n with
  | zero => rw [travel];omega
  | succ n ih => rw [travel];exact bound ⟨_,h⟩ ⟨_,by omega⟩

theorem triple : ∀ s : Fin 38,∀ p : Fin 4,travel s p 3<4 → travel s p 3=p.val := by
  decide +kernel

def passes (s : Nat) : Bool :=
  [0,1,2,3].any (fun p => travel s p 3<4)

theorem passRule : passes s=true ↔ ∃ p : Fin 4,travel s p 3<4 := by
  rw [passes,List.any_eq_true]
  constructor
  · rintro ⟨p,l,h⟩
    simp at l
    exact ⟨⟨p,by omega⟩,of_decide_eq_true h⟩
  rintro ⟨p,h⟩
  exact ⟨_,by simp;omega,decide_eq_true h⟩

theorem evenLap (even : v%2=0) (dy : Digits 2 Y) (q : Period Y v)
    (p : Fin 4) (i : Nat) :
    crawl Y p (v*i)=travel (run next 0 (sample Y 0 v)) p i := by
  obtain ⟨a,h⟩ := code (sampled dy) even
  induction i with
  | zero => rw [Nat.mul_zero];rfl
  | succ i ih =>
    rw [lap q,even,Nat.zero_mul,ih,travel,h _ (travelBound (by omega) p i)]

theorem survives (l : s<38) (p : Fin 4) (w : travel s p 3<4) (i : Nat) :
    travel s p i<4 := by
  have e := triple ⟨_,l⟩ p w
  by_cases h : travel s p 1<4
  · by_cases t : travel s p 2<4
    · have j (n) : travel s p (n+3)=travel s p n := by
        induction n with
        | zero => exact e
        | succ n ih => rw [Nat.succ_add,travel,ih];rfl
      induction i using Nat.strongRecOn with
      | ind i ih =>
        by_cases u : 3≤i
        · rw [show i=i-3+3 by omega,j];exact ih _ (by omega)
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
        · exact p.isLt
        · exact h
        exact t
    rw [travel,view,ite_eq_right t] at w;omega
  have u : travel s p 2=4 := by rw [travel,view,ite_eq_right h]
  rw [travel,u] at w;simp [view] at w

theorem evenCriterion (hv : 0<v) (even : v%2=0) (dy : Digits 2 Y) (q : Period Y v) :
    (∀ n,Located Four.first Y n) ↔ passes (run next 0 (sample Y 0 v))=true := by
  rw [passRule]
  constructor
  · intro h
    obtain ⟨s,t⟩ := (located dy).mp (h (v*3))
    have b : s<4 := alive t (Nat.zero_le _)
    refine ⟨⟨s,b⟩,?_⟩
    rwa [←evenLap even dy q]
  rintro ⟨p,h⟩
  apply longEnough (s:=p) hv dy
  intro n;rw [evenLap even dy q]
  exact survives (code (sampled dy) even).1 p h n

theorem evenTest (hv : 0<v) (even : v%2=0) :
    Allows v xs ↔ Good next passes v 0 xs := by
  constructor
  · rintro ⟨Y,dy,q,rfl,h⟩
    exact ⟨sampled dy,(evenCriterion hv even dy q).mp h⟩
  rintro ⟨a,b⟩
  obtain ⟨dy,q,e⟩ := spell hv a
  exact ⟨_,dy,q,e,(evenCriterion hv even dy q).mpr (by rwa [e])⟩

theorem evenWords (hv : 0<v) (even : v%2=0) :
    Card (Allows v) (ways next passes v 0) :=
  (accepted _ _ _ _).change (fun _ => (evenTest hv even).symm)

#print axioms evenWords
end Ribbon.Binary.Loop
