import StripBounds

/-! Sweep one time layer in each direction. The first sweep records
the high digit before the optional leading insertion. The second
sweep reads both outputs and computes the next pair sums. -/
namespace FourPhase.Strip
open Middle

structure Upper where
  high : Box
  row : List (Box × Box)

def backwardRow : List Box → Box → Upper
  | [], e => ⟨e,[]⟩
  | x::xs, e =>
    let r := backwardRow xs e
    let a := plus x r.high
    ⟨quotient a, (x,digit a)::r.row⟩

structure Output where
  low : Box
  held : Box
  row : List Box

def writeDigit (t : Nat) (v : Box) : Box := if t/2=0 then point 0 else v
def readDigit (t : Nat) (v z : Box) : Box := if t/2=0 then v else z

def forwardRow (t : Nat) : List (Box × Box) → Box → Box → Output
  | [], c, y => ⟨c,y,[]⟩
  | (x,v)::xs, c, y =>
    let a := plus x c
    let r := forwardRow t xs (quotient a) (writeDigit t v)
    ⟨r.low,r.held,join t (digit a) (readDigit t v y) :: r.row⟩

def Chain (w : Plan) (a : Nat) : List Nat → Nat → Prop
  | [], b => a=b
  | x::xs, b => ∃ v ∈ advance w a x, Chain w v xs b

def Small (s : List Nat) := ∀ i ∈ s, i ≤ 18

variable {t a b : Nat} {w : Plan} {xs : List Nat} {bs : List Box} {e : Box}

theorem high_bound (q : Chain (t::w) a xs b) (s : Small xs)
    (h : Fits bs xs) (u : has e (top b)) :
    has (backwardRow bs e).high (top a) := by
  induction xs generalizing a bs with
  | nil =>
    rw [Chain] at q
    cases bs
    · rw [q]; exact u
    · contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons d bs =>
      obtain ⟨z,m,r⟩ := q
      have v := ((arc (s x (by simp))).mp m).1.1
      have j := ih r (fun i b => s i (List.mem_cons_of_mem _ b)) h.2
      rw [← v]
      exact (divide (addition h.1 j)).1

theorem shifted {x z v : Nat} {u y : Box}
    (h : has u ((x+v)%10)) (l : has y (hold z)) (t : Nat) :
    has (writeDigit t u) (store t x v) ∧ has (readDigit t u y) (hi t z x v) := by
  unfold writeDigit store readDigit hi
  split
  · exact ⟨single _,h⟩
  · exact ⟨h,l⟩

theorem row_bound {c y : Box} (q : Chain (t::w) a xs b) (s : Small xs)
    (h : Fits bs xs) (u : has e (top b)) (l : has c (bot a)) (m : has y (hold a))
    (digits : hold a < 10) :
    let r := forwardRow t (backwardRow bs e).row c y
    has r.low (bot b) ∧ has r.held (hold b) ∧ hold b < 10 ∧
      ∃ ys, Small ys ∧ Fits r.row ys ∧ Chain w (a/64) ys (b/64) := by
  induction xs generalizing a bs c y with
  | nil =>
    rw [Chain] at q
    subst b
    cases bs with
    | nil => exact ⟨l,m,digits,[],fun i b => by contradiction,trivial,rfl⟩
    | cons => contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons d bs =>
      obtain ⟨z,mz,r⟩ := q
      obtain ⟨g,p,k,j⟩ := (arc (s x (by simp))).mp mz
      have small : Small xs := fun i b => s i (List.mem_cons_of_mem _ b)
      have v := high_bound r small h.2 u
      have hh := (divide (addition h.1 v)).2
      obtain ⟨hh',hv⟩ := shifted hh m t
      obtain ⟨c',cv⟩ := divide (addition h.1 l)
      rw [← k] at hh'
      rw [← p] at c'
      have z0 : hold z < 10 := by rw [k]; unfold store; split <;> omega
      obtain ⟨f,b,i,ys,e',u',r'⟩ := ih r small h.2 c' hh' z0
      refine ⟨f,b,i,(lo a x + hi t a x (top z))::ys,?_,⟨joined cv hv g.2,u'⟩,z/64,j,r'⟩
      intro y u
      rcases List.mem_cons.mp u with rfl|h
      · unfold lo hi; split <;> omega
      · exact e' _ h

#print axioms FourPhase.Strip.high_bound
#print axioms FourPhase.Strip.row_bound
end FourPhase.Strip
