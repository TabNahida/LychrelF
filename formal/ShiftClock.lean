import ShiftGraph

/-! A return to b*x has just one overflow. The units column forces it
at the last step. Read the entire orbit as a path through cuts. -/
namespace Shift
open Coded Middle PowerRoots
set_option maxHeartbeats 2400000
variable {b x r t j : Nat} (hb : 1 < b)

theorem timesBase (p : 0 < x) :
    digits hb (b*x) = ⟨0,by omega⟩ :: digits hb x := by
  have pos : 0 < b*x := Nat.mul_pos (by omega) p
  rw [digits,dite_eq_right (by omega)]
  simp [Nat.mul_div_cancel_left _ (by omega : 0 < b)]

theorem widthTimes (p : 0 < x) : width hb (b*x) = width hb x + 1 := by
  simp [width,timesBase hb p]

theorem lowMore (p : 0 < x) (j : Nat) :
    low hb (b*x) (j+1) = low hb x j := by
  simp [low,atPos,timesBase hb p]

theorem zeroLast (p : 0 < x) : low hb (b*x) 0 = 0 := by
  simp [low,atPos,timesBase hb p]

theorem highMore (p : 0 < x) (j : Nat) :
    high hb (b*x) j = high hb x j := by
  simp only [high,timesBase hb p,List.reverse_cons,atPos]
  by_cases ok : j < (digits hb x).reverse.length
  · rw [List.getElem?_append_left ok]
  · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega :
      (digits hb x).reverse.length ≤ j)]
    cases j-(digits hb x).reverse.length <;> simp

theorem nonempty (p : 0 < x) : 0 < width hb x := by
  rw [width,digits,dite_eq_right (show x≠0 by omega),List.length_cons]
  omega

theorem firstLast (p : 0 < x) :
    low hb (b*x) (width hb x) = high hb x 0 := by
  rw [high,reflected _ (nonempty hb p),Nat.sub_zero]
  have l : width hb x=(width hb x-1)+1 := by have := nonempty hb p; omega
  conv => lhs; rw [l,lowMore hb p]
  rfl

theorem finalCarry (p : 0 < x) (zero : low hb (next b x) 0=0) :
    upper hb x 0=1 := by
  have c := col hb (nonempty hb p)
  have l : lower hb x 0 = 0 := rfl
  have h := leading hb p
  unfold Col pair at c
  omega

abbrev atTime (b x t : Nat) := Ordinary.orbit b x t

theorem monotone (x t : Nat) (e : t ≤ r) : atTime b x t ≤ atTime b x r := by
  induction r with
  | zero => rw [show t=0 by omega]; omega
  | succ r ih =>
    by_cases eq : t=r+1
    · rw [eq]; omega
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

structure Schedule (hb : 1 < b) (x r : Nat) : Prop where
  pos : 0 < x
  hit : next b (atTime b x r) = b*x
  first : high hb x 0 = 1
  last : upper hb (atTime b x r) 0 = 1
  widths : ∀ t, t≤r → width hb (atTime b x t) = width hb x
  earlier : ∀ t, t<r → upper hb (atTime b x t) 0 = 0

theorem schedule (p : 0 < x) (hit : atTime b x (r+1)=b*x) : Schedule hb x r := by
  change next b (atTime b x r)=_ at hit
  have pos (t : Nat) : 0 < atTime b x t := Nat.lt_of_lt_of_le p (monotone x 0 (Nat.zero_le t))
  have last := finalCarry hb (pos r) (by rw [hit,zeroLast hb p])
  obtain ⟨w,d⟩ := grows hb _ (pos r)
  rw [hit,last,widthTimes hb p] at w
  have f := d last
  rw [hit,highMore hb p] at f
  have mono (i j : Nat) (e : i≤j) :
      width hb (atTime b x i) ≤ width hb (atTime b x j) := by
    unfold width
    rw [← Ordinary.width_eq,← Ordinary.width_eq]
    exact PowerBases.width_mono hb (monotone x i e)
  have same (t : Nat) (lt : t≤r) : width hb (atTime b x t) = width hb x := by
    have a : width hb x ≤ width hb (atTime b x t) := mono 0 t (by omega)
    have c := mono t r lt
    omega
  refine ⟨p,hit,f,last,same,?_⟩
  intro t lt
  have g : width hb (atTime b x (t+1)) =
      width hb (atTime b x t)+upper hb (atTime b x t) 0 := (grows hb _ (pos t)).1
  rw [same _ lt,same _ (by omega)] at g
  omega

def code (bit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 2 * code bit t + bit t

def up (x j t : Nat) := upper hb (atTime b x t) j
def down (x j t : Nat) := lower hb (atTime b x t) j

def here (x r j : Nat) : Cut :=
  ⟨high hb x j, low hb (b*x) j, code (up hb x j) r, code (down hb x j) r,
   up hb x j r, down hb x j r⟩

variable {hb : 1 < b}

theorem history (s : Schedule hb x r) (ok : j<width hb x) (lt : t≤r) :
    Pre b (2^t) (high hb x j + low hb x j) (pair hb (atTime b x t) j)
      (code (up hb x j) t) (code (down hb x j) t)
      (code (up hb x (j+1)) t) (code (down hb x (j+1)) t) := by
  induction t with
  | zero =>
    rw [Nat.add_comm]
    exact .beginAt _
  | succ t ih =>
    have c := col hb (n:=atTime b x t) (j:=j) (by rw [s.widths _ (by omega)]; exact ok)
    conv at c => arg 7; rw [s.earlier t lt,Nat.add_zero]
    rw [Nat.pow_succ,Nat.mul_comm]
    conv => arg 4; unfold pair; rw [Nat.add_comm]
    have z := (ih (by omega))
    exact z.more c

theorem step (s : Schedule hb x r) (pow : 2^r=b) (ok : j<width hb x) :
    Edge b (here hb x r j) (here hb x r (j+1)) := by
  have p := history s ok (Nat.le_refl r)
  rw [pow] at p
  have d := col hb (n:=atTime b x r) (j:=j) (by rw [s.widths _ (by omega)]; exact ok)
  conv at d => arg 7; rw [s.last,s.hit,highMore hb s.pos]
  conv at d => arg 8; rw [s.hit]
  simp only [Edge,here,lowMore hb s.pos]
  exact ⟨small hb _ _,small hb _ _,_,p,d⟩


theorem codeZero {bit : Nat → Nat} (h : ∀ j, j<r → bit j=0) : code bit r=0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [code,ih (by intro j lt; exact h j (by omega)),h _ (by omega)]

theorem leftEnd (s : Schedule hb x r) : here hb x r 0=A := by
  have a : code (up hb x 0) r=0 := codeZero s.earlier
  have d : code (down hb x 0) r=0 := codeZero (by intros; rfl)
  rw [here,s.first,zeroLast hb s.pos,a,d,up,s.last]
  rfl

theorem rightEnd (s : Schedule hb x r) : here hb x r (width hb x)=E := by
  have a (t : Nat) (lt : t≤r) : up hb x (width hb x) t=0 := by
    rw [up,upper,s.widths _ lt,Nat.sub_self]
    rfl
  have d (t : Nat) (lt : t≤r) :
      down hb x (width hb x) t=upper hb (atTime b x t) 0 := by
    rw [down,lower,upper,Nat.sub_zero,s.widths _ lt]
  have v : high hb x (width hb x)=0 := by
    unfold high atPos width; simp
  rw [here,v,firstLast hb s.pos,s.first,codeZero (by intro t lt; exact a t (by omega)),
      codeZero (by intro t lt; rw [d _ (by omega),s.earlier _ lt]),
      a _ (by omega),d _ (by omega),s.last]
  rfl

theorem dropOne (w : Word b) (p : j<w.length) :
    (w.drop j).map Fin.val=atPos w j :: ((w.drop (j+1)).map Fin.val) := by
  rw [List.drop_eq_getElem_cons p]
  simp only [List.map_cons,atPos,List.getElem?_eq_getElem p,Option.map_some,Option.getD_some]

theorem readPath (s : Schedule hb x r) (pow : 2^r=b) :
    Walk b A ((digits hb x).reverse.map Fin.val) ((digits hb x).map Fin.val) E := by
  have follow (n j : Nat) (e : j+n=width hb x) :
      Walk b (here hb x r j) (((digits hb x).reverse.drop j).map Fin.val)
        (((digits hb x).drop j).map Fin.val) (here hb x r (width hb x)) := by
    induction n generalizing j with
    | zero =>
      rw [Nat.add_zero] at e
      rw [e,List.drop_eq_nil_of_le (by simp [width]),List.drop_eq_nil_of_le (by simp [width])]
      exact .stop _
    | succ n ih =>
      have lt : j < width hb x := by omega
      rw [dropOne _ (by simpa [width] using lt),dropOne _ lt]
      have q := Walk.go (step s pow lt) (ih (j+1) (by omega))
      rw [show (here hb x r (j+1)).l=low hb x j from lowMore hb s.pos _] at q
      exact q
  simpa only [List.drop_zero,leftEnd s,rightEnd s] using follow (width hb x) 0 (by omega)

end Shift
