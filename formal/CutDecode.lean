import CutLabels

/-! A seed determines its strip. Reading a reversed chunk determines
the gap, then the corresponding forward chunk determines the height. -/
namespace PowerCuts.Strip
open PowerBases RadixShift
variable {p b t : Nat} {s u : Strip}
set_option maxHeartbeats 2200000

def streak (d : Nat) : List Nat → Nat
  | [] => 0
  | a::l => if a=d then streak d l + 1 else 0

theorem countStreak (d n : Nat) (l : List Nat) :
    streak d (List.replicate n d ++ l) = n + streak d l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,streak,ih]
    simp; omega

def gap : Strip → Nat
  | tip g => g
  | add g _ _ => g

def height : Strip → Nat
  | tip _ => 1
  | add _ h _ => h

theorem backGap (hb : 1 < b) (s : Strip) (p : Nat) :
    streak 0 (s.back b p) = s.gap + p + 1 := by
  have e (k : Nat) (l : List Nat) :
      streak 0 ((bar b (chunk b k)).reverse ++ l) = k+1 := by
    rw [chunk,barCat,barRun,List.reverse_append,List.append_assoc,blank,
        List.reverse_replicate,countStreak]
    have ne : b-1 ≠ 0 := by omega
    simp [bar,streak,ne]
  cases s with
  | tip g => simpa [gap,back] using e (g+p) []
  | add g h s => exact e _ _

theorem frontGap (hb : 1 < b) (s : Strip) :
    streak (b-1) ((s.start b).drop 2) = s.gap + s.height + 1 := by
  have emptyTail (s : Strip) : streak (b-1) (bar b (s.start b)) = 0 := by
    have ne : b-1-1 ≠ b-1 := by omega
    cases s <;> simp [start,chunk,bar,streak,ne]
  have e (k : Nat) (l : List Nat) :
      streak (b-1) ((chunk b k ++ l).drop 2) = k+1+streak (b-1) l := by
    rw [chunk,List.append_assoc]
    exact countStreak (b-1) (k+1) l
  cases s with
  | tip g => simpa [gap,height,start,streak] using e (g+1) []
  | add g h s => rw [start,e,emptyTail]; rfl

theorem unbar {x y : List Nat} (a : allowed b x) (c : allowed b y)
    (e : bar b x = bar b y) : x=y := by
  rw [← twice a,e,twice c]

theorem identify (hb : 1 < b) (a : s.start b = u.start b) (c : s.back b p = u.back b p) :
    s=u := by
  induction s generalizing p u with
  | tip g =>
    cases u with
    | tip j =>
      have e := backGap hb (.tip g) p
      rw [c,backGap hb,gap,gap] at e
      rw [show g=j by omega]
    | add j k u =>
      have e := frontGap hb (.tip g)
      rw [a,frontGap hb,gap,gap,height,height] at e
      have l := congrArg List.length a
      simp only [start,List.length_append,lenBar,chunkSize,lenStart] at l
      omega
  | add g h s ih =>
    cases u with
    | tip j =>
      have e := frontGap hb (.tip j)
      rw [← a,frontGap hb,gap,gap,height,height] at e
      have l := congrArg List.length a
      simp only [start,List.length_append,lenBar,chunkSize,lenStart] at l
      omega
    | add j k u =>
      have e := frontGap hb (.add g h s)
      have f := backGap hb (.add g h s) p
      rw [a,frontGap hb,gap,gap,height,height] at e
      rw [c,backGap hb,gap,gap] at f
      obtain ⟨rfl,rfl⟩ : g=j ∧ h=k := by omega
      rw [start,start] at a
      rw [back,back] at c
      have d := ih (unbar (startOK hb s) (startOK hb u) (List.append_cancel_left a))
        (unbar (backOK hb s h) (backOK hb u h) (List.append_cancel_left c))
      rw [d]

theorem seedInj (hb : 1 < b) (v : s.Valid) (w : u.Valid) :
    s.seed b = u.seed b ↔ s=u := by
  constructor
  · intro eq
    have x := (seedData hb s).2.2
    rw [eq,(seedData hb u).2.2] at x
    exact identify (p:=1) hb x.symm (by rw [← revStart hb v,← revStart hb w,x])
  · rintro rfl; rfl

theorem midRun (ht : 0 < t) (lt : 2*t ≤ b) (g h : Nat) (s : Strip) :
    g ≤ streak 0 ((add g h s).mid b t) ∧
    (0 < h → streak 0 ((add g h s).mid b t) = g) := by
  rw [mid,List.append_assoc,blank,countStreak]
  refine ⟨by omega,?_⟩
  intro hpos
  cases h with
  | zero => omega
  | succ h =>
    have ne : b-t ≠ 0 := by omega
    simp [mark,streak,ne]

theorem peel (ht : 0 < t) (lt : 2*t ≤ b) {g h a j : Nat}
    (eq : weight p g h = weight p a j)
    (x : (add g h s).mid b t = (add a j u).mid b t) :
    g=a ∧ h=j ∧ s.mid b t = u.mid b t := by
  obtain ⟨l,o⟩ := midRun ht lt g h s
  obtain ⟨r,z⟩ := midRun ht lt a j u
  rw [x] at l o
  unfold weight at eq
  obtain ⟨rfl,rfl⟩ : g=a ∧ h=j := by
    by_cases high : 0 < h
    · specialize o high
      by_cases more : 0 < j
      · specialize z more; omega
      · omega
    by_cases more : 0 < j
    · specialize z more; omega
    · omega
  rw [mid,mid] at x
  exact ⟨rfl,rfl,unbar (midOK ht lt _) (midOK ht lt _) (List.append_cancel_left x)⟩

theorem midTail (ht : 0 < t) (lt : 2*t ≤ b)
    (label : s.inner p = u.inner p) (e : s.mid b t = u.mid b t) : s=u := by
  induction s generalizing p u with
  | tip g =>
    cases u with
    | tip a =>
      have := congrArg List.length e
      simp only [lenMid,span] at this
      rw [this]
    | add => simp [inner] at label
  | add g h s ih =>
    cases u with
    | tip => simp [inner] at label
    | add a j u =>
      rw [inner,inner,List.cons.injEq] at label
      obtain ⟨rfl,rfl,x⟩ := peel ht lt label.1 e
      rw [ih label.2 x]

theorem midInj (ht : 0 < t) (lt : 2*t ≤ b)
    (v : s.Valid) (w : u.Valid) (label : s.key=u.key)
    (e : s.mid b t = u.mid b t) : s=u := by
  have size := congrArg List.length e
  rw [lenMid,lenMid] at size
  cases s with
  | tip => have := v.pairs; simp [even] at this
  | add g h s =>
    cases u with
    | tip => have := w.pairs; simp [even] at this
    | add a j u =>
      obtain ⟨rfl,rfl,x⟩ := peel ht lt (sameHead v w size label) e
      rw [midTail ht lt (s:=s) (u:=u) (p:=h) label x]

end PowerCuts.Strip
