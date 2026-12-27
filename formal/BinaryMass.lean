import BinaryCost

namespace BinaryPeak
open Coded Ordinary PowerBases ImagePairs TwoWidths BinaryOverlap RunCertificate PalEntrance
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The pair sum 1 can be split in two ways, away from the leading pair.
A long string of these pairs has a closed, quadratic image. -/
def belt (u : Nat) (q : List Nat) := List.replicate u 1 ++ q

theorem extra (k : Nat) (m : Word 2) (q : List Nat) :
    span m (belt k q) = span m q + 2*k ∧
    count 2 (belt k q) 0 = 2^k*count 2 q 0 ∧
    2^span m (belt k q) = 2^span m q*2^k*2^k ∧
    image m (belt k q) + 1 + 2^k*2^span m q =
      2^k*(image m q+1)+2^span m q*2^k*2^k := by
  induction k with
  | zero => simp [belt]
  | succ k ih =>
    obtain ⟨l,c,p,e⟩ := ih
    have next : belt (k+1) q = 1::belt k q := by rw [belt,belt,List.replicate_succ,List.cons_append]
    rw [next,spanCons,count,image,layer,Nat.pow_succ 2 k,Nat.pow_add (2 : Nat) (span m (belt k q)),p,
        show ways 2 0 1 = 2 by rfl]
    constructor
    · omega
    constructor
    · rw [c]
      ac_rfl
    constructor <;> grind -verbose

def high (k : Nat) (qs : List Nat) := [1,0,0,1,2] ++ belt k qs
def low (k : Nat) := [1,2,1,2] ++ belt (k+1) [0]

theorem left (k : Nat) {m : Word 2} {q : List Nat} {a y : Nat}
    (tiny : m.length ≤ 1) (w : 2^span m q = 8*a)
    (i : image m q + 4 = 8*a) (one : count 2 q 0 = 1)
    (size : y + 96*2^k = 5376*a*2^k*2^k + 9) (safe : Lychrel hb y) :
    fiberAt hb (span m q + 2*k + 10) (2^(k+1)) y := by
  obtain ⟨len,how,p,z⟩ := extra k m q
  rw [w] at p z
  have code : lin [1,0,0,1,2] = (1024,640,41) := by decide +kernel
  have eq : image m (high k q) = y := by
    rw [high,(transform _ _ _).2,code,p]
    change 640 * (8*a*2^k*2^k) + 41 + 32 * image m (belt k q) = y
    grind -verbose
  have n : count 2 (high k q) 1 = 2^(k+1) := by
    rw [one] at how
    simp only [high,List.cons_append,List.nil_append,count,how]
    change 1*(1*(1*(2*(1*(2^k*1))))) = _
    rw [Nat.pow_succ]
    grind -verbose
  have l : span m (high k q) = span m q + 2*k + 10 := by
    simp only [high,List.cons_append,List.nil_append,spanCons,len]
  have h := fiber hb tiny (high k q) (by rw [n]; exact Nat.two_pow_pos _)
    (by simp [high,oddSum]) (by rw [eq]; exact safe)
  rw [n,eq,l] at h
  exact h

theorem right (k : Nat) {m : Word 2} {a y : Nat}
    (tiny : m.length ≤ 1) (w : 2^span m [0] = 4*a)
    (i : image m [0] + 4 = 4*a)
    (size : y + 96*2^k = 5376*a*2^k*2^k + 9) (safe : Lychrel hb y) :
    fiberAt hb (span m [0] + 2*(k+1) + 8) (2^(k+2)) y := by
  obtain ⟨len,how,p,z⟩ := extra (k+1) m [0]
  rw [w,Nat.pow_succ 2 k] at p z
  have code : lin [1,2,1,2] = (256,320,25) := by decide +kernel
  have eq : image m (low k) = y := by
    rw [low,(transform _ _ _).2,code,p]
    change 320 * (4*a*(2^k*2)*(2^k*2)) + 25 + 16 * image m (belt (k+1) [0]) = y
    grind -verbose
  have n : count 2 (low k) 1 = 2^(k+2) := by
    simp only [low,List.cons_append,List.nil_append,count,how]
    change 1*(1*(2*(1*(2^(k+1)*1)))) = _
    rw [Nat.pow_succ 2 (k+1)]
    grind -verbose
  have l : span m (low k) = span m [0] + 2*(k+1) + 8 := by
    simp only [low,List.cons_append,List.nil_append,spanCons,len]
  have h := fiber hb tiny (low k) (by rw [n]; exact Nat.two_pow_pos _)
    (by simp [low,oddSum]) (by rw [eq]; exact safe)
  rw [n,eq,l] at h
  exact h

def one : Word 2 := [⟨1,by decide⟩]

theorem oddCount (k y : Nat) (w : width 2 y = 13+2*k)
    (size : y + 96*2^k = 5376*1*2^k*2^k + 9) (safe : Lychrel hb y) :
    both hb (13+2*k) (2^(k+1)) (2^(k+2)) y := by
  apply cover w safe
  · have h := left (m:=one) (q:=[0]) k (by decide) (by decide) (by decide) (by decide) size safe
    rw [show span one [0] + 2*k + 10 = 13+2*k by change 3 + 2*k + 10 = _; omega] at h
    exact h
  · have h := right (m:=[]) k (by decide) (by decide) (by decide) size safe
    rw [show span ([] : Word 2) [0] + 2*(k+1) + 8 = 13+2*k-1 by change 2 + 2*(k+1) + 8 = _; omega] at h
    exact h

theorem evenCount (k y : Nat) (w : width 2 y = 14+2*k)
    (size : y + 96*2^k = 5376*2*2^k*2^k + 9) (safe : Lychrel hb y) :
    both hb (14+2*k) (2^(k+1)) (2^(k+2)) y := by
  apply cover w safe
  · have h := left (m:=[]) (q:=[0,2]) k (by decide) (by decide) (by decide) (by decide) size safe
    rw [show span ([] : Word 2) [0,2] + 2*k + 10 = 14+2*k by change 4 + 2*k + 10 = _; omega] at h
    exact h
  · have h := right (m:=one) k (by decide) (by decide) (by decide) size safe
    rw [show span one [0] + 2*(k+1) + 8 = 14+2*k-1 by change 3 + 2*(k+1) + 8 = _; omega] at h
    exact h

end BinaryPeak
