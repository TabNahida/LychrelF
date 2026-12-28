import DecimalForecast

/-!
Non-vacuity and quantifiers. Every depth has genuine integer inputs.
Only the seven-step prediction is fictitious. The starting outer pair
has odd sum, so there is no palindrome at time zero either.
-/
namespace DecimalGap
open Guard.Budget (ten)
open Middle (width pair)
open DecimalDelay
open Ordinary (rev)
set_option maxHeartbeats 2000000

def big (d : Nat) : Fin 10 := ⟨min d 9, by omega⟩
def small (d : Nat) : Fin 10 := ⟨min (d-9) 9, by omega⟩

def realize (q : List Nat) (middle : Coded.Word 10) :=
  Coded.value (q.map big ++ (middle ++ (q.map small).reverse))

def digits_ok (q : List Nat) := ∀ a ∈ q, a ≤ 18

theorem actual {q : List Nat} (head : q.head? = some 1) (valid : digits_ok q)
    (middle : Coded.Word 10) :
    let x := realize q middle
    0 < x ∧ width ten x = 2*q.length+middle.length ∧ seen x q.length = q := by
  let w := q.map big ++ (middle ++ (q.map small).reverse)
  have start : 0 < Coded.lead w := by
    apply Coded.lead_append
    simp only [Coded.lead,List.head?_map,head]
    exact Nat.zero_lt_one
  have val := Coded.correct ten w start
  have len : w.length = 2*q.length + middle.length := by
    simp only [w,List.length_append,List.length_reverse,List.length_map]; omega
  have ne : q.length > 0 := by cases q <;> simp_all
  change 0 < Coded.value w ∧ width ten (Coded.value w) = _ ∧ seen (Coded.value w) q.length = q
  refine ⟨by have := val.1; omega,by rw [width,val.2,List.length_reverse,len],?_⟩
  apply List.ext_getElem?
  intro i
  by_cases h : i < q.length
  · have r := read_block (pair ten (Coded.value w)) q.length i 0 h
    rw [seen,r,Nat.zero_add,pair,Middle.low,Middle.high,val.2,List.reverse_reverse]
    have ok := valid q[i] (List.getElem_mem h)
    simp only [Middle.atPos,w,List.reverse_append,List.reverse_reverse,List.append_assoc,
      List.getElem?_append_left (show i < (q.map small).length by simpa),
      List.getElem?_append_left (show i < (q.map big).length by simpa),
      List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some,
      Option.some.injEq,small,big]
    omega
  · rw [List.getElem?_eq_none (by rw [seen,DecimalDelay.length]; omega),
        List.getElem?_eq_none (by omega)]

theorem legal {m n : Nat} : (look (write seed m) n).head? = some 1 ∧
    digits_ok (look (write seed m) n) := by
  have base : digits_ok (write seed m) := by
    have copy : digits_ok (copies seed.tile m) := by
      induction m with
      | zero => simp [digits_ok,copies]
      | succ m ih =>
        intro a ha
        rw [copies,List.mem_append] at ha
        rcases ha with ha | ha
        · simp [seed] at ha; omega
        exact ih a ha
    intro a ha
    rw [write,List.mem_cons,List.mem_append] at ha
    rcases ha with ha|ha|ha
    · rw [ha]; decide
    · exact copy a ha
    simp [seed] at ha; omega
  induction n with
  | zero => exact ⟨rfl,base⟩
  | succ n ih =>
    constructor
    · rw [look,List.head?_append,ih.1]; rfl
    intro a ha
    rw [look,List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|ha
    · exact ih.2 _ ha
    rw [ha]; split <;> decide

theorem prefix_ok {m n x : Nat} (p : 0 < x) (more : 0 < m)
    (h : seen x (look (write seed m) n).length = look (write seed m) n) :
    x ≠ rev 10 x ∧ guard x ((40*m+14)/3) := by
  have ok : fit seed := by decide
  have e := congrArg (List.take (write seed m).length) h
  rw [look_prefix,seen,look_length,take _ _ (by omega),write_len ok] at e
  refine ⟨?_, delay p more e⟩
  intro pal
  have digits := (Ordinary.palindrome ten x).mp pal
  have a := read_block (pair ten x) (size m) 0 0 (by unfold size; omega)
  rw [e,write,List.getElem?_cons_zero,pair,Middle.low,Middle.high,←digits] at a
  have v := Option.some.inj a
  change 1 = _ at v
  omega

/-- No uniform additive correction to the prediction works, even
after minimizing over extensions to any prescribed larger depth. -/
theorem unbounded (gap : Nat) :
    ∃ w : List Nat, ∀ n : Nat, ∃ q : List Nat,
      q.length = w.length+n ∧ q.take w.length = w ∧
      (∃ bits : List Nat, bits.length = 7 ∧ forecast q bits) ∧
      (∀ d : Nat, ∃ x, 0 < x ∧ width ten x = 2*q.length+d ∧ seen x q.length = q) ∧
      (∀ x, 0 < x → seen x q.length = q → x ≠ rev 10 x ∧ guard x (7+gap)) := by
  let m := gap+1
  have more : 0 < m := by unfold m; omega
  let w := write seed m
  refine ⟨w,fun n => ⟨look w n,look_length w n,look_prefix w n,?_,?_,?_⟩⟩
  · refine ⟨_,?_,forecast_seven more n⟩
    split <;> rfl
  · intro d
    have a := actual (legal (m:=m) (n:=n)).1 legal.2 (List.replicate d 0)
    simp only [List.length_replicate] at a
    exact ⟨_,a⟩
  · intro x p h
    have r := prefix_ok p more h
    exact ⟨r.1,fun t lo hi => r.2 t lo (by unfold m; omega)⟩

#print axioms DecimalGap.unbounded
end DecimalGap
