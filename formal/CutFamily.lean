import CutCarry

/-! The moving cuts generate strict Lychrel numbers in every power-of-two
base. One round takes r+2 additions in base 2^(r+1) and adds one digit. -/
namespace PowerCuts
open Coded PowerBases Ordinary
variable {b t r : Nat}
set_option maxHeartbeats 1800000

theorem canonical (hb : 1 < b) {xs : List Nat} (ok : allowed b xs)
    (h : 0 < xs.head?.getD 0) :
    0 < PowerBases.read b xs ∧ width b (PowerBases.read b xs) = xs.length ∧
    (digits hb (PowerBases.read b xs)).reverse.map Fin.val = xs ∧
    rev b (PowerBases.read b xs) = PowerBases.read b xs.reverse := by
  obtain ⟨lo,d⟩ := correct hb _ (leading_word hb ok h)
  rw [← read_word hb ok,width_eq hb,reversal hb,d,List.reverse_reverse,
    read_reverse hb ok,decode_word hb ok,List.length_reverse]
  have l : (asWord hb xs).length = xs.length := by simp [asWord]
  have p : 0 < xs.length := by cases xs <;> simp_all
  exact ⟨by omega,l,rfl,rfl⟩

theorem bridge (hb : 1 < b) {xs ys : List Nat} (ok : allowed b xs)
    (h : 0 < xs.head?.getD 0) (diff : xs ≠ xs.reverse)
    (f : num b xs + num b xs.reverse = num b ys) :
    segment hb (PowerBases.read b xs) 1 (PowerBases.read b ys) := by
  obtain ⟨_,_,ds,revx⟩ := canonical hb ok h
  constructor
  · change Coded.add hb (PowerBases.read b xs) = _
    rw [Coded.add,← reversal hb,revx]
    exact Int.ofNat_inj.mp (by rw [Int.natCast_add]; exact f)
  · intro i hi
    rw [show i = 0 by omega]
    change PowerBases.read b xs ≠ rev b (PowerBases.read b xs)
    intro pal
    have eq := (palindrome hb (PowerBases.read b xs)).mp pal
    apply diff
    rw [← ds,← List.map_reverse,List.reverse_reverse,← eq]

namespace Strip
variable {s : Strip} {hb : 1 < b}

def seed (b : Nat) (s : Strip) := PowerBases.read b (s.start b)
def during (b t : Nat) (s : Strip) := PowerBases.read b (s.stage b t)

theorem leadStart (s : Strip) (b : Nat) : 0 < (s.start b).head?.getD 0 := by
  cases s <;> simp [start,chunk]

theorem seedData (hb : 1 < b) (s : Strip) :
    0 < s.seed b ∧ width b (s.seed b) = s.span + 4 ∧
    (digits hb (s.seed b)).reverse.map Fin.val = s.start b := by
  obtain ⟨a,c,d,_⟩ := canonical hb (startOK hb s) (leadStart _ _)
  exact ⟨a,c.trans (lenStart _ _),d⟩

theorem different (hb : 1 < b) (v : s.Valid) : s.start b ≠ (s.start b).reverse := by
  rw [revStart hb v]
  intro eq
  have first := leadStart s b
  rw [eq] at first
  have z (k : Nat) : (bar b (chunk b k)).reverse = 0 :: (blank k ++ [b-1,b-1-1]) := by
    rw [chunk,barCat,barRun,List.reverse_append,show (blank (k+1)).reverse = 0::blank k by
      rw [blank,List.reverse_replicate,List.replicate_succ]; rfl]
    simp [bar]
  cases s <;> simp [back,z] at first

theorem leadStage (ht : 0 < t) (b : Nat) (s : Strip) :
    0 < (s.stage b t).head?.getD 0 := by simpa [stage] using ht

theorem asymmetric (ht : 0 < t) (b : Nat) (s : Strip) :
    s.stage b t ≠ (s.stage b t).reverse := by
  intro e
  have a := congrArg (fun l : List Nat => l[1]?) e
  simp [stage,List.reverse_append] at a
  omega

theorem travel (ht : 0 < t) (eq : t*2^(r+1)=b) (v : s.Valid) :
    segment hb (s.during b t) (r+1) ((s.advance 1 1).seed b) := by
  induction r generalizing t with
  | zero =>
    have x : 2*t=b := by rw [Nat.mul_comm]; exact eq
    exact bridge hb (stageOK ht (by omega) s) (leadStage ht _ _)
      (asymmetric ht _ _) (departure ht x v)
  | succ r ih =>
    have half : 2*t*2^(r+1)=b := by rw [Nat.pow_succ] at eq; rw [← eq]; ac_rfl
    have le : 2*(2*t) ≤ b := by
      rw [← half,Nat.pow_succ]
      have pos := Nat.two_pow_pos r
      have z := Nat.mul_le_mul_left (2*t) (Nat.succ_le_of_lt pos)
      simp only [Nat.mul_one] at z
      rw [← Nat.mul_assoc (2*t)]
      omega
    have path : segment hb (s.during b t) 1 (s.during b (2*t)) :=
      bridge hb (stageOK ht (by omega) s) (leadStage ht _ _)
        (asymmetric ht _ _) (interior ht le v)
    rw [Nat.add_comm (r+1) 1]
    exact path.join (ih (by omega) half)

theorem round (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) :
    segment hb (s.seed b) (r+2) ((s.advance 1 1).seed b) := by
  have path : segment hb (s.seed b) 1 (s.during b 1) :=
    bridge hb (startOK hb _) (leadStart s _) (different hb v) (entrance hb v)
  rw [show r+2=1+(r+1) by omega]
  exact path.join (travel (by decide : 0 < 1) (by rw [Nat.one_mul,power]) v)

theorem strict (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) :
    Lychrel hb (s.seed b) := by
  refine ⟨(seedData hb s).1,?_⟩
  intro i
  induction i using Nat.strongRecOn generalizing s with
  | ind i ih =>
    have path := round hb power v
    by_cases h : i < r+2
    · exact fun e => path.2 i h ((palindrome hb _).mpr e)
    rw [show i=r+2+(i-(r+2)) by omega,iterate_sum,path.1]
    exact ih _ (by omega) (next v)

def run (s : Strip) : Nat → Strip
  | 0 => s
  | i+1 => (s.run i).advance 1 1

theorem progress (hb : 1 < b) (power : 2^(r+1)=b) (v : s.Valid) (i : Nat) :
    (s.run i).Valid ∧ (s.run i).span = s.span+i ∧
    orbit b (s.seed b) (i*(r+2)) = (s.run i).seed b := by
  induction i with
  | zero => rw [Nat.zero_mul]; exact ⟨v,rfl,rfl⟩
  | succ i ih =>
    rw [run,Nat.succ_mul,orbit_eq hb,iterate_sum,← orbit_eq hb (s.seed b),ih.2.2,
        (round hb power ih.1).1,spanAdvance ih.1.ok,ih.2.1]
    exact ⟨next ih.1,rfl,rfl⟩

#print axioms strict
#print axioms progress
end Strip
end PowerCuts
