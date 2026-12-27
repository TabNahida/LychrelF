import VisitDigits

/-! Exactly j+1 consecutive palindromes before a delayed shift. -/
namespace Visit
open Ordinary PowerBases
set_option maxHeartbeats 4200000
variable {b n t j : Nat} {w : List Nat}

theorem join (hb : 1<b) (x a c : Nat) : orbit b x (a+c)=orbit b (orbit b x a) c := by
  rw [orbit_eq hb,Coded.iterate_sum,← orbit_eq hb,← orbit_eq hb]

theorem times (b t : Nat) (w : List Nat) :
    val b (w.map (t*·)) = t * val b w := by
  induction w with
  | nil => simp [val,PowerBases.read]
  | cons a w ih =>
    unfold val at *
    simp only [List.map_cons,List.length_map,PowerBases.read,ih]
    grind -verbose

theorem scale (n : Nat) : (first n).map ((n+1)*·)=top n := by
  simp [first,top]
  grind -verbose

theorem pal (small : t ≤ n+1) (p : 0<t) :
    rev (base n) (t * val (base n) (first n))=t*val (base n) (first n) := by
  rw [← times]
  have ok : allowed (base n) ((first n).map (t*·)) := by
    intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    have g := (topOk n).1 ((n+1)*a) (by rw [← scale]; exact List.mem_map.mpr ⟨_,ha,rfl⟩)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ small) g
  have head : 0<((first n).map (t*·)).head?.getD 0 := by
    simp only [first,List.map_cons,List.head?_cons,Option.getD_some]
    exact Nat.mul_pos p (by omega)
  rw [(PowerCuts.canonical (big n) ok head).2.2.2]
  simp [first,val]

theorem double (small : 2^t ≤ n+1) :
    orbit (base n) (val (base n) (seed n)) (t+1)=2^t*val (base n) (first n) := by
  induction t with
  | zero => simpa using turn1 n
  | succ t ih =>
    have ok : 2^t≤n+1 := by rw [Nat.pow_succ] at small; omega
    rw [join (big n) _ (t+1) 1,ih ok]
    change 2^t*val (base n) (first n) + rev (base n) (2^t*val (base n) (first n))=_
    rw [pal ok (Nat.two_pow_pos _),Nat.pow_succ]
    grind -verbose

theorem asymmetric (hb : 1<b) (good : Good b w) (p : 0<w.reverse.head?.getD 0)
    (ne : w ≠ w.reverse) : rev b (val b w)≠val b w := by
  intro hit
  obtain ⟨_,_,a,r⟩ := PowerCuts.canonical hb good.1 good.2
  rw [r] at hit
  have c := (PowerCuts.canonical hb (xs:=w.reverse)
    (by simpa [allowed] using good.1) p).2.2.1
  rw [hit,a] at c
  exact ne c

theorem chain (eq : n+1=2^j) :
    let b := base n
    let x := val b (seed n)
    0<x ∧ width b x=9 ∧ orbit b x (j+4)=b*x ∧
    ∀ i, i<j+4 → (rev b (orbit b x i)=orbit b x i ↔ 1≤i ∧ i≤j+1) := by
  dsimp only
  obtain ⟨pos,size,_⟩ := PowerCuts.canonical (big n) (seedOk n).1 (seedOk n).2
  have reach := double (n:=n) (t:=j) (by omega)
  rw [← eq,← times,scale] at reach
  have a := join (big n) (val (base n) (seed n)) (j+1) 1
  rw [reach,turn3] at a
  have c := join (big n) (val (base n) (seed n)) (j+2) 1
  rw [a,turn4] at c
  have d := join (big n) (val (base n) (seed n)) (j+3) 1
  rw [c,turn5] at d
  refine ⟨pos,size,d,?_⟩
  rintro (_|t) lim
  · have h := asymmetric (big n) (seedOk n) (by simp [seed] <;> omega) (by simp [seed] <;> omega)
    simpa [orbit] using h
  by_cases early : t≤j
  · have small : 2^t ≤ n+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide) early
    rw [double small]
    exact iff_of_true (pal small (Nat.two_pow_pos _)) (by omega)
  rcases show t+1=j+2 ∨ t+1=j+3 by omega with e|e
  · rw [e,a]
    exact iff_of_false (asymmetric (big n) (penultOk n)
      (by simp [penult] <;> omega) (by simp [penult] <;> omega)) (by omega)
  · rw [e,c]
    exact iff_of_false (asymmetric (big n) (lastOk n)
      (by simp [last] <;> omega) (by simp [last] <;> omega)) (by omega)

theorem anyLength (j : Nat) :
    ∃ b x, 1<b ∧ 0<x ∧ width b x=9 ∧ orbit b x (j+4)=b*x ∧
      ∀ i, i<j+4 → (rev b (orbit b x i)=orbit b x i ↔ 1≤i ∧ i≤j+1) :=
  ⟨_,_,big (2^j-1), chain (n:=2^j-1) (by have := Nat.two_pow_pos j; omega)⟩

#print axioms anyLength
end Visit
