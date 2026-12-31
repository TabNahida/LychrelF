import QuarterExamples

namespace DecimalRead.Quarter
open Guard.Budget (ten highEq lowEq qBound hiBound)
open Middle (pair high low upper lower width next)
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192
variable {a b c d g h x y i j k m n p q r s t u v w : Nat}

/-- List of charges still required by an interrupted excursion. -/
def rest (a i j : Nat) : List Nat :=
  match i,j with
  | 1,2 => if a=3 then [0,0,1,0,0,1] else if a=6 then [0,1,0,0,1] else [1,0,0,1]
  | 2,1 => if a=3 then [0,0,1] else if a=7 then [0,1] else [1]
  | 2,3 => [3]
  | _,_ => []

def shape (w : List Nat) : Bool := w==[] || w==[3] || w==[1,0,0,1,0,0,1] || w==[2,3]

def link (a b i j u : Nat) : Bool :=
  let v := rest b (i+u) (j-u)
  if i=0 then u==0 || shape (u::v)
  else j==0 || rest a i j == u::v

def verifyLink (a i j h : Nat) :=
  let b := one a h
  let u := cost a b (up a h)
  !allow a i j || j<u || !allow b (i+u) (j-u) || link a b i j u

theorem links : (each 18 fun a => each 6 fun i => each (6-i) fun j =>
    each 2 (verifyLink (a+1) i j))=true := by decide +kernel

theorem valid (hx : 0<x) (small : i+j<6) (le : fee x≤j)
    (u : allow (A x) i j=true) (v : allow (A (T x)) (i+fee x) (j-fee x)=true) :
    link (A x) (A (T x)) i j (fee x)=true := by
  have e := Deficit.eachA (f:=fun a => each 6 fun i => each (6-i) fun j =>
    each 2 (verifyLink a i j)) links hx
  have r := extract (extract (extract e (show i<6 by omega))
    (show j<6-i by omega)) (hiBound x 1)
  dsimp only [verifyLink] at r
  rw [←stepA hx,←Deficit.gate hx] at r
  change (!allow (A x) i j || decide (j<fee x) ||
    !allow (A (T x)) (i+fee x) (j-fee x) || link (A x) (A (T x)) i j (fee x))=true at r
  simpa [u,v,show ¬ j<fee x by omega] using r

def whole (w : List Nat) : Prop :=
  ∃ l r z, shape z=true ∧ w=List.replicate l 0 ++ z ++ List.replicate r 0

def follows (a i j : Nat) (w : List Nat) : Prop :=
  if i=0 then whole w else ∃ r, w=rest a i j ++ List.replicate r 0

theorem precede {w : List Nat} (le : u≤j) (e : link a b i j u=true)
    (h : follows b (i+u) (j-u) w) : follows a i j (u::w) := by
  unfold follows at h ⊢
  unfold link at e
  by_cases p : i=0
  · subst i
    rw [ite_eq_left rfl] at e ⊢
    by_cases z : u=0
    · subst u
      rw [ite_eq_left rfl] at h
      obtain ⟨l,r,t,a,b⟩ := h
      exact ⟨l+1,r,t,a,by simp [List.replicate_succ,b]⟩
    · rw [ite_eq_right (by omega)] at h
      obtain ⟨r,g⟩ := h
      exact ⟨0,r,u::rest b (0+u) (j-u),by simpa [z] using e,by simp [g]⟩
  · rw [ite_eq_right p] at e ⊢
    rw [ite_eq_right (by omega)] at h
    obtain ⟨r,g⟩ := h
    by_cases z : j=0
    · have v : u=0 := by omega
      subst j u
      exact ⟨r+1,by simp [g,rest,List.replicate_succ]⟩
    have eq : rest a i j=u::rest b (i+u) (j-u) := by simpa [z] using e
    exact ⟨r, by rw [g,eq]; rfl⟩

/-- Read a suffix, carrying the amount already spent. No assumption
on the length of the middle interval is required. -/
theorem suffix (hx : 0<x) (l : run x 9=0) (r : run (O (O x 9) (i+n)) 9=0)
    (s : run (O x 9) (i+n)<6) :
    let y := O x 9
    let z := O y i
    follows (A z) (run y i) (run z n) (track z n) := by
  induction n generalizing i with
  | zero =>
    dsimp only
    rw [run,track]
    unfold follows
    split
    · exact ⟨0,0,[],rfl,rfl⟩
    · exact ⟨0,by simp [rest]⟩
  | succ n ih =>
    let y := O x 9
    let z := O y i
    have a := atCut (i:=i) (j:=n+1) hx l r s
    rw [show i+(n+1)=i+1+n by omega] at r s
    have b := atCut (i:=i+1) (j:=n) hx l r s
    have d := ih r s
    dsimp only at a b d ⊢
    rw [last] at b d
    have sm : run y i+run z (n+1)<6 := by
      unfold z; rw [←plus,show i+(n+1)=i+1+n by omega];exact s
    have le : fee z≤run z (n+1) := by rw [run];omega
    have h : run z (n+1)-fee z=run (T z) n := by rw [run];omega
    have u := valid (at_pos (at_pos hx 9) i) sm le a (by rw [h];exact b)
    exact precede le u (by rw [h];exact d)

/-- Trim all the zero charges on the two ends. Only the empty
word, 3, 1001001 and 23 can remain below six units. -/
theorem shapes (hx : 0<x) (l : run x 9=0) (r : run (O (O x 9) n) 9=0)
    (s : run (O x 9) n<6) : whole (track (O x 9) n) := by
  have h := suffix (i:=0) (n:=n) hx l (by rw [Nat.zero_add];exact r)
    (by rw [Nat.zero_add];exact s)
  exact h

end DecimalRead.Quarter
