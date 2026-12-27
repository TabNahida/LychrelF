import CutFamily

/-!
The inner sums of the widths of reflected chunks are invariants. At equal
widths, a second invariant of a pair of strips decreases to zero, one unit
per round, and gives an exact test for equality of the updated strips.
-/
namespace PowerCuts.Strip
variable {s t : Strip} {p q : Nat}

def weight (p g h : Nat) := 6+p+2*g+h

def inner (p : Nat) : Strip → List Nat
  | tip _ => []
  | add g h s => weight p g h :: s.inner h

def key : Strip → List Nat
  | tip _ => []
  | add _ h s => s.inner h

theorem weightMove (p g h : Nat) (ok : 0 < p+h+g) :
    weight (fall p) (move p h g) (fall h) = weight p g h := by
  cases p <;> cases h <;> simp [weight,fall,move,gain] <;> omega

theorem innerAdvance (ok : s.good p 1) :
    (s.advance p 1).inner (fall p) = s.inner p := by
  induction s generalizing p with
  | tip => rfl
  | add g h s ih => rw [advance,inner,inner,weightMove _ _ _ ok.1,ih ok.2]

theorem preserve (v : s.Valid) : (s.advance 1 1).key = s.key := by
  cases s with
  | tip => rfl
  | add g h s => exact innerAdvance v.ok.2

theorem floors (v : s.Valid) : ∀ n ∈ s.key, 7 ≤ n := by
  have aux {t : Strip} {p : Nat} (ok : t.good p 1) : ∀ n ∈ t.inner p, 7 ≤ n := by
    induction t generalizing p with
    | tip => simp [inner]
    | add g h t ih =>
      simp only [inner,List.mem_cons]
      intro n u
      rcases u with rfl|u
      · have := ok.1; unfold weight; omega
      · exact ih ok.2 n u
  cases s with
  | tip => simp [key]
  | add g h s => exact aux v.ok.2

def last (p : Nat) : Strip → Nat
  | tip g => weight p g 1
  | add _ h s => s.last h

theorem lastPut (s : Strip) (p h g : Nat) : (s.put h g).last p = weight 1 g h := by
  induction s generalizing p with
  | tip => simp [put,last,weight]; omega
  | add a d s ih => exact ih _

theorem ends {g h : Nat} (v : (add g h s).Valid) : s.last h = weight 1 g h := by
  have u := congrArg (last 1) v.mirror
  rw [flip,lastPut,last] at u
  exact u.symm

theorem total (p : Nat) (s : Strip) :
    (s.inner p).sum + s.last p = 2*s.span+p+7 := by
  induction s generalizing p with
  | tip g => simp [inner,last,weight,span]; omega
  | add g h s ih =>
    have := ih h
    simp only [inner,last,List.sum_cons,weight,span]
    omega

theorem balance {g h : Nat} (v : (add g h s).Valid) :
    (add g h s).key.sum + 2*weight 1 g h = 2*((add g h s).span+4) := by
  have u := total h s
  rw [ends v] at u
  simp only [weight,key,span] at u ⊢
  omega

theorem sameHead {a g h j : Nat} (v : (add g h s).Valid) (w : (add a j t).Valid)
    (equal : (add g h s).span = (add a j t).span)
    (label : (add g h s).key = (add a j t).key) :
    weight 1 g h = weight 1 a j := by
  have u := balance v
  rw [label,equal] at u
  have := balance w
  omega

def waitFor (i j : Nat) := if i = j then 0 else max i j - 1

def lag : Strip → Strip → Nat
  | add _ h s, add _ j t => max (waitFor h j) (s.lag t)
  | _, _ => 0

theorem waitFall (h j : Nat) : waitFor (fall h) (fall j) = waitFor h j - 1 := by
  cases h <;> cases j <;> simp only [waitFor,fall] <;> grind -verbose

theorem lagAdvance (s t : Strip) (p q : Nat) :
    (s.advance p 1).lag (t.advance q 1) = s.lag t - 1 := by
  induction s generalizing t p q with
  | tip => cases t <;> rfl
  | add g h s ih =>
    cases t with
    | tip => rfl
    | add a j t => rw [advance,advance,lag,lag,ih,waitFall]; omega

theorem lagSelf (s : Strip) : s.lag s = 0 := by
  induction s <;> simp_all [lag,waitFor]

theorem recover {g h a j : Nat} (eq : weight p g h = weight p a j)
    (zero : waitFor h j = 0) : g=a ∧ h=j := by
  unfold weight at eq
  unfold waitFor at zero
  split at zero <;> omega

theorem tailEq (spanEq : s.span = t.span) (u : s.inner p = t.inner p)
    (l : s.lag t = 0) : s = t := by
  induction s generalizing t p with
  | tip g =>
    cases t with
    | tip a => simp only [span] at spanEq; rw [spanEq]
    | add => simp [inner] at u
  | add g h s ih =>
    cases t with
    | tip => simp [inner] at u
    | add a j t =>
      rw [inner,inner,List.cons.injEq] at u
      rw [lag] at l
      obtain ⟨rfl,rfl⟩ := recover u.1 (by omega)
      simp only [span] at spanEq
      rw [ih (by omega : s.span = t.span) u.2 (by omega)]

theorem equalIff (v : s.Valid) (w : t.Valid) (size : s.span=t.span) (label : s.key=t.key) :
    s=t ↔ s.lag t=0 := by
  constructor
  · rintro rfl; exact lagSelf _
  intro l
  cases s with
  | tip g => have := v.pairs; simp [even] at this
  | add g h s =>
    cases t with
    | tip a => have := w.pairs; simp [even] at this
    | add a j t =>
      have eq := sameHead v w size label
      rw [lag] at l
      obtain ⟨rfl,rfl⟩ := recover eq (by omega)
      simp only [span] at size
      rw [tailEq (s:=s) (t:=t) (p:=h) (by omega) label (by omega)]

theorem invariants (v : s.Valid) (i : Nat) :
    (s.run i).Valid ∧ (s.run i).span = s.span+i ∧ (s.run i).key = s.key := by
  induction i with
  | zero => exact ⟨v,rfl,rfl⟩
  | succ i ih =>
    rw [run,spanAdvance ih.1.ok,ih.2.1,preserve ih.1,ih.2.2]
    exact ⟨next ih.1,rfl,rfl⟩

theorem aligned (v : s.Valid) (w : t.Valid) (size : s.span=t.span) (i : Nat) :
    s.run i = t.run i ↔ s.key=t.key ∧ s.lag t ≤ i := by
  have drop : (s.run i).lag (t.run i) = s.lag t - i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run,run,lagAdvance,ih]; omega
  obtain ⟨a,b,c⟩ := invariants v i
  obtain ⟨d,e,f⟩ := invariants w i
  constructor
  · intro eq
    rw [eq,lagSelf] at drop
    exact ⟨by rw [← c,← f,eq],by omega⟩
  · rintro ⟨l,u⟩
    exact (equalIff a d (by omega) (by rw [c,f,l])).mpr (by omega)

end PowerCuts.Strip
