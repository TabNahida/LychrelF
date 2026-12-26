import SevenEnds

/-!
A temporal graph of cuts. Its vertices follow a finite interval of time. Adding one pair of digits on the outside appends
the current digit sum to a vertex. A mark records any change of cut in
the first such layer. The same mark is kept at all subsequent layers.
-/
namespace Seven

structure Label where
  g : Nat
  c : Nat
  w : Nat
deriving DecidableEq

structure Arc where
  u : Nat
  v : Nat
  label : Label
  mark : Bool

/-- At the outside the pair sum is s and f is the incoming high carry.
For s ≥ 7 both choices of f have the same effect. -/
def root (i s f : Nat) : Arc :=
  let g := (s+f)/7
  let u := 13*i + s
  let v := 13*(1-i) + s%7 + (if g = 0 then s+f else 1)
  let w := if g = 0 then i else 5-3*i
  ⟨u,v,⟨g,i,w⟩,false⟩

def initial : List Arc :=
  [0,1].flatMap fun i => (List.range 13).flatMap fun s =>
    if s = 0 then [] else if s < 7 then [root i s 0,root i s 1] else [root i s 0]

def make (first : Bool) (e : Arc) (q c y w : Nat) : Arc :=
  let z : Label := ⟨e.label.g,c,w⟩
  ⟨13*e.u+q,13*e.v+((q+c)%7+y),z,if first then decide (z ≠ e.label) else e.mark⟩

def options (first : Bool) (e : Arc) (q c : Nat) : List Arc :=
  if (q+c)/7 = e.label.c then
    if e.label.g = 0 then
      [make first e q c ((q+e.label.w)%7) ((q+e.label.w)/7)]
    else if (q+1 = e.label.w ∨ q+1 = 7+e.label.w) then
      (List.range 7).map (fun y => make first e q c y (y+1-(q+1-e.label.w)/7))
    else []
  else []

def expand (first : Bool) (es : List Arc) : List Arc :=
  es.flatMap fun e => (List.range 13).flatMap fun q =>
    (options first e q 0 ++ options first e q 1)

namespace Frame
variable (r : Frame) (t : Nat)

/-- In a growth phase w is one plus the offset of the displaced column.
The extra one includes offset -1 without signed arithmetic. -/
def cut (t : Nat) (j : Nat) : Label :=
  ⟨r.bit t,r.c t j,
    if r.bit t = 0 then r.h t j else r.y (t+1) j + 1 - r.h t j⟩

def fixed (t : Nat) : Label :=
  let c := (2*r.d t)/7
  ⟨r.bit t,c,if r.bit t = 0 then c else r.d (t+1)+1-c⟩

theorem bottom (u : 0 < t) (v : t < r.N) : r.cut t r.W = r.fixed t := by
  obtain ⟨e,f,_⟩ := r.advance t u v
  simp only [cut,fixed,e,f,phase,(r.middle (t+1) v r.W (by omega) (by omega)).2]

theorem outside (ht : t < r.N) : (r.cut t 0).c = 0 ∧ (r.cut t 0).w = (r.cut t 0).g := by
  have := r.bits t 0
  have := r.inserted t ht
  simp only [cut,bit,(r.first t (by omega)).1,true_and]
  rcases (show r.h t 0 = 0 ∨ r.h t 0 = 1 by omega) with u|u
  · simp [u]
  · simp [u,this u]

def start (t : Nat) := 13*r.phase t + r.q t 0

theorem flip (z : r.Alternating) (u : 0 < t) (ht : t < r.N) : r.phase (t+1) = 1-r.phase t ∧
    r.d (t+1)+1-r.phase t = 5-3*r.phase t ∧ r.phase t ≤ 1 := by
  have := r.advance t u ht
  have := z t u (by omega)
  have := z (t+1) (by omega) ht
  unfold phase
  omega

theorem at_root (z : r.Alternating) (u : 0 < t) (ht : t < r.N) :
    (⟨r.start t,r.start (t+1),r.fixed t,false⟩ : Arc) ∈ initial := by
  let s := r.q t 0
  let f := if s < 7 then r.h t 1 else 0
  have lo : s = 7*r.c t 1 + r.x (t+1) 0 := by
    simpa [s,q,(r.first t (by omega)).1] using r.low t ht 0 (by omega)
  have hi : s+r.h t 1 = 7*r.bit t + r.y (t+1) (r.bit t) := by
    simpa [s,q,bit] using r.high t ht 0 (by omega)
  have h := r.bits t 0
  have h' := r.bits t 1
  have b := r.digits t (by omega) 0 (by omega)
  have hb := r.digits (t+1) ht 0 (by omega)
  have hq := r.digits (t+1) ht (r.bit t) (by unfold bit;omega)
  have hs : 0 < s ∧ s < 13 := by have := r.first t (by omega); unfold s q; omega
  have first : r.bit t ≤ 1 := h.2
  have dx : s%7 = r.x (t+1) 0 := by omega
  have g0 : (s+f)/7 = r.bit t := by unfold f; split <;> omega
  have dy : (if r.bit t = 0 then s+f else 1) = r.y (t+1) 0 := by
    split
    next e => rw [e] at hi; unfold f; split <;> omega
    next e => exact (r.inserted t ht (show r.bit t = 1 by omega)).symm
  obtain ⟨e,k,w⟩ := r.flip t z u ht
  have same : root (r.phase t) s f = ⟨r.start t,r.start (t+1),r.fixed t,false⟩ := by
    unfold root start fixed
    dsimp only
    rw [g0,dx,dy,← e,← k,Nat.add_assoc]
    rfl
  rw [← same]
  refine List.mem_flatMap.mpr ⟨r.phase t,by simp;omega,?_⟩
  refine List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs.2,?_⟩
  simp only [ite_eq_right (Nat.ne_of_gt hs.1)]
  unfold f
  split
  · rcases (show r.h t 1 = 0 ∨ r.h t 1 = 1 by omega) with e|e <;> simp [e]
  · simp

theorem lift {j a b : Nat} {es : List Arc} {mark first : Bool} (ht : t < r.N) (hj : j < r.W)
    (member : (⟨a,b,r.cut t (j+1),mark⟩ : Arc) ∈ es) :
    (⟨13*a+r.q t j,13*b+r.q (t+1) j,r.cut t j,
      if first then decide (r.cut t j ≠ r.cut t (j+1)) else mark⟩ : Arc) ∈ expand first es := by
  let e : Arc := ⟨a,b,r.cut t (j+1),mark⟩
  let s := r.q t j
  have hs : s < 13 := by have := r.digits t (by omega) j (by omega); unfold s q;omega
  have lo : s+r.c t j = 7*r.c t (j+1) + r.x (t+1) j := r.low t ht j (by omega)
  have hi : s+r.h t (j+1) = 7*r.h t j + r.y (t+1) (j+r.bit t) := r.high t ht j (by omega)
  have hc := r.bits t j
  have f := r.bits t (j+1)
  have h := r.digits (t+1) ht j (by omega)
  have h' := r.digits (t+1) ht (j+1) (by omega)
  have grow := (r.bits t 0).2
  have bs : r.bit t ≤ 1 := grow
  have low : (s+r.c t j)/7 = e.label.c := by change _ = r.c t (j+1);omega
  have low' : (s+r.c t j)%7 = r.x (t+1) j := by omega
  let y := r.y (t+1) j
  let w := (r.cut t j).w
  have actual : make first e s (r.c t j) y w =
      ⟨13*a+r.q t j,13*b+r.q (t+1) j,r.cut t j,if first then decide (r.cut t j ≠ r.cut t (j+1)) else mark⟩ := by
    unfold make
    dsimp only
    rw [low']
    rfl
  refine List.mem_flatMap.mpr ⟨e,member,?_⟩
  refine List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs,?_⟩
  rw [← actual]
  suffices make first e s (r.c t j) y w ∈ options first e s (r.c t j) by
    rcases (show r.c t j = 0 ∨ r.c t j = 1 by omega) with h|h
    · exact List.mem_append_left _ (h ▸ this)
    · exact List.mem_append_right _ (h ▸ this)
  unfold options
  rw [ite_eq_left low]
  by_cases m : r.bit t = 0
  · rw [ite_eq_left (show e.label.g = 0 from m)]
    simp only [m,Nat.add_zero] at hi
    have ew : e.label.w = r.h t (j+1) := by simp [e,cut,m]
    have ww : w = r.h t j := by simp [w,cut,m]
    have dy : (s+e.label.w)%7 = y := by unfold y; omega
    have dw : (s+e.label.w)/7 = w := by omega
    rw [dy,dw]
    exact List.mem_singleton_self _
  · rw [ite_eq_right (show ¬ e.label.g = 0 from m)]
    rw [show r.bit t = 1 by omega] at hi
    have ew : e.label.w = r.y (t+1) (j+1)+1-r.h t (j+1) := by simp [e,cut,m]
    have ww : w = y+1-r.h t j := by simp [w,y,cut,m]
    have a : s+1 = 7*r.h t j + e.label.w := by omega
    rw [ite_eq_left (show s+1 = e.label.w ∨ s+1 = 7+e.label.w by omega)]
    refine List.mem_map.mpr ⟨y,List.mem_range.mpr h.2,?_⟩
    rw [show (s+1-e.label.w)/7 = r.h t j by omega,← ww]
end Frame
end Seven
