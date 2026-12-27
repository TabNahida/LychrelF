import CutDigits

/-! The two readings of an arbitrary strip. On a symmetric strip with
an even number of chunks the second reading is the actual reversal. -/
namespace PowerCuts.Strip
open PowerBases RadixShift
variable {b t : Nat}
set_option maxHeartbeats 1200000

def start (b : Nat) : Strip → List Nat
  | tip g => chunk b (g+1)
  | add g h s => chunk b (g+h) ++ bar b (s.start b)

def back (b p : Nat) : Strip → List Nat
  | tip g => (bar b (chunk b (g+p))).reverse
  | add g h s => (bar b (chunk b (g+p))).reverse ++ bar b (s.back b h)

def mid (b t : Nat) : Strip → List Nat
  | tip g => blank g
  | add g h s => blank g ++ mark b t h ++ bar b (s.mid b t)

def other (b t : Nat) : Strip → List Nat
  | tip g => run b g
  | add g h s => run b g ++ (mark b t h).reverse ++ bar b (s.other b t)

def stage (b t : Nat) (s : Strip) := [t,t] ++ s.mid b t ++ [t-1,t]

theorem lenStart (s : Strip) (b : Nat) : (s.start b).length = s.span + 4 := by
  induction s <;> simp_all [start,span,chunkSize] <;> omega

theorem lenBack (s : Strip) (b p : Nat) : (s.back b p).length = s.span + 3 + p := by
  induction s generalizing p <;> simp_all [back,span,chunkSize] <;> omega

theorem lenMid (s : Strip) (b t : Nat) : (s.mid b t).length = s.span := by
  induction s <;> simp_all [mid,span,markSize] <;> omega

theorem lenOther (s : Strip) (b t : Nat) : (s.other b t).length = s.span := by
  induction s <;> simp_all [other,span,markSize,size] <;> omega

theorem lenStage (s : Strip) (b t : Nat) : (s.stage b t).length = s.span + 4 := by
  simp [stage,lenMid]

theorem startOK (hb : 1 < b) (s : Strip) : allowed b (s.start b) := by
  cases s with
  | tip g => exact chunkOK hb _
  | add g h s => rw [start,joint]; exact ⟨chunkOK hb _,validBar hb _⟩

theorem backOK (hb : 1 < b) (s : Strip) (p : Nat) : allowed b (s.back b p) := by
  have e (k : Nat) : allowed b (bar b (chunk b k)).reverse :=
    by simpa [allowed] using validBar hb (chunk b k)
  cases s with
  | tip g => exact e _
  | add g h s => rw [back,joint]; exact ⟨e _,validBar hb _⟩

theorem midOK (ht : 0 < t) (lt : 2*t ≤ b) (s : Strip) : allowed b (s.mid b t) := by
  cases s with
  | tip g => exact validBlank (by omega) g
  | add g h s =>
    rw [mid,joint,joint]
    exact ⟨⟨validBlank (by omega) _,markOK ht lt _⟩,validBar (by omega) _⟩

theorem otherOK (ht : 0 < t) (lt : 2*t ≤ b) (s : Strip) : allowed b (s.other b t) := by
  cases s with
  | tip g => exact validRun (by omega) g
  | add g h s =>
    rw [other,joint,joint]
    have u : allowed b (mark b t h).reverse := by simpa [allowed] using markOK ht lt h
    exact ⟨⟨validRun (by omega) _,u⟩,validBar (by omega) _⟩

theorem stageOK (ht : 0 < t) (lt : 2*t ≤ b) (s : Strip) : allowed b (s.stage b t) := by
  rw [stage,joint,joint]
  exact ⟨⟨by simp [allowed]; omega,midOK ht lt _⟩,by simp [allowed]; omega⟩

theorem backPut (hb : 1 < b) (s : Strip) (p h g : Nat) :
    (s.put h g).back b p = s.back b p ++
      (if s.even then (bar b (chunk b (g+h))).reverse else (chunk b (g+h)).reverse) := by
  have e := twiceTurn (chunkOK hb (g+h))
  induction s generalizing p with
  | tip a => simp [put,back,even,turnBar,e]
  | add a d s ih =>
    cases u : s.even <;> simp [put,back,even,ih,u,barCat,turnBar,e]

theorem backFlip (hb : 1 < b) (s : Strip) :
    s.flip.back b 1 =
      if s.even then (s.start b).reverse else bar b (s.start b).reverse := by
  induction s with
  | tip g => simp [flip,back,start,even,turnBar]
  | add g h s ih =>
    have e := twiceTurn (startOK hb s)
    cases u : s.even <;> simp [flip,backPut hb,flipEven,even,start,ih,u,barCat,turnBar,e]

theorem otherPut (ht : 0 < t) (lt : 2*t ≤ b) (s : Strip) (h g : Nat) :
    (s.put h g).other b t = s.other b t ++
      (if s.even then bar b (mark b t h).reverse ++ run b g
       else (mark b t h).reverse ++ blank g) := by
  have e := twiceTurn (markOK ht lt h)
  induction s with
  | tip a => simp [put,other,even,barRun]
  | add a d s ih =>
    cases u : s.even <;> simp [put,other,even,ih,u,barCat,barRun,barBlank,e]

theorem otherFlip (ht : 0 < t) (lt : 2*t ≤ b) (s : Strip) :
    s.flip.other b t =
      if s.even then (s.mid b t).reverse else bar b (s.mid b t).reverse := by
  have bk (g : Nat) : (blank g).reverse = blank g := by simp [blank]
  induction s with
  | tip g => simp [flip,other,mid,even,bk,barBlank]
  | add g h s ih =>
    have e := twiceTurn (midOK ht lt s)
    cases u : s.even <;>
      simp [flip,otherPut ht lt,flipEven,even,mid,ih,u,barCat,turnBar,e,bk,barBlank]

theorem revStart (hb : 1 < b) {s : Strip} (v : s.Valid) :
    (s.start b).reverse = s.back b 1 := by
  have u := backFlip hb s
  simp only [v.mirror,v.pairs,↓reduceIte] at u
  exact u.symm

theorem revMid (ht : 0 < t) (lt : 2*t ≤ b) {s : Strip} (v : s.Valid) :
    (s.mid b t).reverse = s.other b t := by
  have u := otherFlip ht lt s
  simp only [v.mirror,v.pairs,↓reduceIte] at u
  exact u.symm

end PowerCuts.Strip
