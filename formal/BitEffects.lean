import BitWalks

/-! Encode all transformations of the four carries produced by
alternating a low zero and one. States 0 to 37 end in even phase.
Each first field holds four three-bit values, with four the dead value.
The remaining fields name the successors on high digits zero and one. -/
namespace Ribbon.Binary.Loop
open Overlap Farey Farey.AltCount Four
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096
variable {n v i x s t : Nat} {Y : Word} {xs : List Nat}

def machineRow (s : Nat) : Nat × Nat × Nat :=
  match s with
  | 0 => (1672,38,41)
  | 1 => (2184,39,41)
  | 2 => (1800,38,42)
  | 3 => (2312,39,42)
  | 4 => (2208,40,43)
  | 5 => (2336,40,44)
  | 6 => (2065,47,50)
  | 7 => (2321,49,51)
  | 8 => (2081,47,52)
  | 9 => (2273,48,53)
  | 10 => (2337,49,53)
  | 11 => (2114,54,45)
  | 12 => (2306,55,46)
  | 13 => (2146,68,48)
  | 14 => (2338,74,49)
  | 15 => (2315,51,65)
  | 16 => (2339,53,74)
  | 17 => (2116,54,56)
  | 18 => (1284,55,57)
  | 19 => (2308,55,58)
  | 20 => (2188,62,63)
  | 21 => (268,60,64)
  | 22 => (1804,61,65)
  | 23 => (2316,62,65)
  | 24 => (2068,66,59)
  | 25 => (788,72,61)
  | 26 => (2324,74,62)
  | 27 => (2140,63,69)
  | 28 => (2332,65,74)
  | 29 => (2084,66,67)
  | 30 => (2148,68,69)
  | 31 => (2212,74,68)
  | 32 => (2276,69,74)
  | 33 => (292,70,71)
  | 34 => (804,72,73)
  | 35 => (1316,74,72)
  | 36 => (1828,73,74)
  | 37 => (2340,74,74)
  | 38 => (1808,18,2)
  | 39 => (2320,19,3)
  | 40 => (2336,37,5)
  | 41 => (2201,6,27)
  | 42 => (2329,7,28)
  | 43 => (2209,8,30)
  | 44 => (2337,10,37)
  | 45 => (2250,1,9)
  | 46 => (2314,3,10)
  | 47 => (2082,5,8)
  | 48 => (2274,4,9)
  | 49 => (2338,5,10)
  | 50 => (2131,11,15)
  | 51 => (2323,12,15)
  | 52 => (2147,13,16)
  | 53 => (2339,14,16)
  | 54 => (2180,29,17)
  | 55 => (2308,37,19)
  | 56 => (2252,20,32)
  | 57 => (1292,21,34)
  | 58 => (2316,23,37)
  | 59 => (2132,17,23)
  | 60 => (276,19,21)
  | 61 => (1812,18,22)
  | 62 => (2324,19,23)
  | 63 => (2204,24,27)
  | 64 => (796,25,28)
  | 65 => (2332,26,28)
  | 66 => (2084,37,29)
  | 67 => (2148,30,37)
  | 68 => (2212,29,30)
  | 69 => (2276,31,32)
  | 70 => (292,37,33)
  | 71 => (804,34,37)
  | 72 => (1316,33,34)
  | 73 => (1828,35,36)
  | 74 => (2340,37,37)
  | _ => (0,0,0)

def phase (s : Nat) := if s<38 then 0 else 1

def next (s y : Nat) :=
  if y=0 then (machineRow s).2.1 else (machineRow s).2.2

def view (s p : Nat) :=
  if p<4 then ((machineRow s).1 >>> (3*p))%8 else 4

theorem init : ∀ p : Fin 4,view 0 p=p.val := by decide +kernel

theorem table : ∀ s : Fin 75,∀ y : Fin 2, next s y<75 ∧
    phase (next s y)=1-phase s ∧
    ∀ p : Fin 4,view (next s y) p=go (phase s) y (view s p) := by decide +kernel

theorem consume (l : s<75) (b : ∀ y ∈ xs,y<2) :
    run next s xs<75 ∧ phase (run next s xs)=(phase s+xs.length)%2 ∧
    ∀ p : Fin 4,view (run next s xs) p=feed (phase s) (view s p) xs := by
  induction xs generalizing s with
  | nil =>
    rw [run]
    refine ⟨l,?_,fun p => rfl⟩
    simp only [List.length_nil,Nat.add_zero]
    unfold phase;split <;> decide
  | cons x w ih =>
    obtain ⟨a,c,e⟩ := table ⟨_,l⟩ ⟨x,b _ (by simp)⟩
    dsimp only at a c e
    obtain ⟨u,d,h⟩ := ih a (fun y j => b _ (by simp [j]))
    rw [run,List.length_cons]
    refine ⟨u,?_,?_⟩
    · rw [d,c];unfold phase;split <;> omega
    intro p;rw [h,c,e,feed]

theorem code (b : BinaryWord v xs) (even : v%2=0) :
    run next 0 xs<38 ∧ ∀ p,p≤4 → view (run next 0 xs) p=feed 0 p xs := by
  obtain ⟨_,a,h⟩ := consume (by decide : 0<75) b.2
  rw [b.1,show phase 0=0 by rfl,Nat.zero_add,even] at a
  constructor
  · unfold phase at a;split at a <;> omega
  intro p le
  by_cases z : p<4
  · rw [h ⟨_,z⟩,init];rfl
  rw [view,ite_eq_right z]
  rw [show p=4 by omega]
  have f (w : List Nat) (x) : feed x 4 w=4 := by
    induction w generalizing x with
    | nil => rfl
    | cons t u ih => rw [feed,dead _ _ (by decide : 4≤4)];exact ih _
  exact (f xs 0).symm

#print axioms code
end Ribbon.Binary.Loop
