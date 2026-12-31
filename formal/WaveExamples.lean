import WaveBound

namespace DecimalRead.Wave
open Guard.Budget (ten)
open Middle (atPos pair low high)
open Coded (value digits lead correct)
set_option maxHeartbeats 3000000

variable {t d x : Nat}

def highWord (t d : Nat) : Coded.Word 10 :=
  List.ofFn fun i : Fin d => ⟨min 9 (q t i.val), by omega⟩

def lowWord (t d : Nat) : Coded.Word 10 :=
  List.ofFn fun i : Fin d => ⟨q t i.val - 9, by have := (good t i.val).1; omega⟩

def fill (t d : Nat) (z : Coded.Word 10) := highWord t d ++ z ++ (lowWord t d).reverse

theorem positive (t : Nat) : 0 < q t 0 := by
  have a : ∀ i : Fin 8, 0<q i.val 0 := by decide +kernel
  exact (q_phase (t:=t%8) (s:=t) (by omega) 0) ▸ a ⟨t%8,by omega⟩

theorem realization (l : 0<d) (t : Nat) (z : Coded.Word 10) :
    ∃ x, 0<x ∧ W x=2*d+z.length ∧ digits ten x=(fill t d z).reverse ∧ Known t d x := by
  have h : 0 < lead (fill t d z) := by
    apply Coded.lead_append
    apply Coded.lead_append
    have e : lead (highWord t d)=atPos (highWord t d) 0 := by
      cases highWord t d <;> rfl
    rw [e]
    simp [atPos,highWord,l]
    have := positive t
    omega
  obtain ⟨a,b⟩ := correct ten _ h
  have len : (fill t d z).length=2*d+z.length := by
    simp [fill,lowWord,highWord]
    omega
  refine ⟨value (fill t d z), by omega,?_,b,?_⟩
  · unfold W Middle.width
    rw [b,List.length_reverse,len]
  intro i s
  have ha : i<(highWord t d).length := by simpa [highWord]
  have hb : i<(lowWord t d).length := by simpa [lowWord]
  rw [pair,low,high,b,List.reverse_reverse,fill,List.reverse_append,List.reverse_reverse,
      atPos,atPos,List.getElem?_append_left hb,
      List.getElem?_append_left (by simp;omega),List.getElem?_append_left ha]
  simp [lowWord,highWord,s]
  omega

/-- Even allowing overlaps, a single finite start cannot fit arbitrarily
long prefixes by changing phases. -/
theorem bounded (v : Known t d x) : d ≤ W x + 63 := by
  let i := 53+64*((W x+10)/64)
  have a := Guard.Budget.zeros x i (by change W x≤i; unfold i; omega)
  have u : index i=index 53 := by unfold index i; (repeat' split) <;> omega
  have s : q t i=q t 53 := by simp only [q,cell,u]
  have b := (head t).2.2.2.2.2
  by_cases l : i<d
  · have e := (v i l).trans s
    rw [pair,a.1,a.2] at e
    omega
  unfold i at l
  omega

theorem example200 (c : Checks) (p : 0<x) (h : Known 1 200 x) : Avoid x 1378 := by
  have a : Fits ((entry 31).1+4*3) ((beginAt (73+31)).more 3) x := by
    refine ⟨fun _ => 0,True.intro,?_⟩
    intro j z
    change j<200 at z
    rw [Frame.word,ite_eq_left (show j<((beginAt (73+31)).more 3).m from z),h j z]
    exact q_phase (by decide +kernel) _
  obtain ⟨safe,_,v⟩ := (c.start 31 (by decide)).run 3 p a
  exact safe.append (recur c (at_pos p _) v)

end DecimalRead.Wave
