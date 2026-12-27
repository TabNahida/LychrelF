import BitLaps

/-! Follow both low phases in a single deterministic graph. Vertex
16 is a rejecting sink. Distinct simultaneous walks spelling one word
have a parity coloring, so two of them cannot both close at odd length. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 39000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

abbrev Machine := Nat → Nat → Nat

def run (g : Machine) (s : Nat) : List Nat → Nat
  | [] => s
  | x::w => run g (g s x) w

def pair (a b : Nat) := if a<4 ∧ b<4 then 4*a+b else 16

def move (s y : Nat) :=
  if s<16 then pair (go 1 y (s%4)) (go 0 y (s/4)) else 16

theorem swapped (a b y : Nat) : move (pair a b) y=pair (go 1 y b) (go 0 y a) := by
  by_cases u : a<4
  · by_cases v : b<4
    · rw [move,pair,ite_eq_left (show a<4 ∧ b<4 from ⟨u,v⟩),ite_eq_left (by omega),
        show (4*a+b)%4=b by omega,show (4*a+b)/4=a by omega]
    rw [dead 1 y (by omega : 4≤b)]
    simp [pair,move,v]
  rw [dead 0 y (by omega : 4≤a)]
  simp [pair,move,u]

theorem tracks (a b : Nat) :
    run move (pair a b) xs =
      if xs.length%2=0 then pair (feed 0 a xs) (feed 1 b xs)
      else pair (feed 1 b xs) (feed 0 a xs) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons y w ih =>
    rw [run,swapped,ih,feed,feed,List.length_cons]
    by_cases e : w.length%2=0
    · rw [ite_eq_left e,ite_eq_right (by omega)]
    rw [ite_eq_right e,ite_eq_left (by omega)]

def LoopAt (g : Machine) (v s : Nat) (xs : List Nat) :=
  BinaryWord v xs ∧ run g s xs=s

theorem oddLoop (odd : v%2=1) :
    Allows v xs ↔ ∃ s,s<16 ∧ LoopAt move v s xs := by
  rw [oddTest odd]
  constructor
  · rintro ⟨b,a,d,e,f⟩
    refine ⟨pair a d,by unfold pair;split <;> omega,b,?_⟩
    rw [tracks,ite_eq_right (by have := b.1;omega : ¬xs.length%2=0),e,f]
  rintro ⟨s,l,b,e⟩
  let a : State := ⟨s/4,by omega⟩
  let d : State := ⟨s%4,by omega⟩
  have h : pair a d=s := by unfold pair a d;dsimp;split <;> omega
  rw [←h,tracks,ite_eq_right (by have := b.1;omega : ¬xs.length%2=0)] at e
  refine ⟨b,a,d,?_⟩
  unfold pair at e
  split at e <;> split at e <;> omega

def tint (s t : Nat) :=
  let k := [16,57572,59625,58594,256,76,3226,3110,1,0,2444,76,0,16430,32846,8334][s]?.getD 0
  k.testBit t

theorem changed : ∀ s t : Fin 16,∀ x : Fin 2,s≠t →
    move s x<16 → move t x<16 →
    move s x≠move t x ∧ tint (move s x) (move t x) = !(tint s t) := by
  decide +kernel

theorem sink (g : Machine) (z : Nat) (a : ∀ s x,z≤s → z≤g s x)
    (endOk : run g s xs<z) : s<z := by
  induction xs generalizing s with
  | nil => exact endOk
  | cons x w ih =>
    have h := ih endOk
    by_cases p : s<z
    · exact p
    exact (Nat.not_le_of_lt h (a s x (by omega))).elim

theorem distinct (b : ∀ x ∈ xs,x<2) (ne : s≠t)
    (e : run move s xs<16) (f : run move t xs<16) :
    tint (run move s xs) (run move t xs)=
      if xs.length%2=0 then tint s t else !(tint s t) := by
  have bound (u x) (h : 16≤u) : 16≤move u x := by rw [move,ite_eq_right (by omega)];omega
  induction xs generalizing s t with
  | nil => rfl
  | cons x w ih =>
    have a := sink move 16 bound e
    have c := sink move 16 bound f
    rw [run] at e f
    have i := sink move 16 bound e
    have j := sink move 16 bound f
    have h := changed ⟨_,a⟩ ⟨_,c⟩ ⟨x,b _ (by simp)⟩ (fun eq => ne (congrArg Fin.val eq)) i j
    rw [run,run,ih (fun y p => b _ (by simp [p])) h.1 e f,h.2,List.length_cons]
    by_cases p : w.length%2=0
    · rw [ite_eq_left p,ite_eq_right (by omega)]
    rw [ite_eq_right p,ite_eq_left (by omega),Bool.not_not]

theorem unique (odd : v%2=1) (a : s<16) (b : t<16)
    (l : LoopAt move v s xs) (r : LoopAt move v t xs) : s=t := by
  by_cases d : s=t
  · exact d
  have e := distinct l.1.2 d (l.2.symm ▸ a : run move s xs<16)
    (r.2.symm ▸ b : run move t xs<16)
  rw [l.2,r.2,l.1.1,ite_eq_right (by omega)] at e
  cases h : tint s t <;> simp [h] at e

#print axioms oddLoop
#print axioms unique
end Ribbon.Binary.Loop
