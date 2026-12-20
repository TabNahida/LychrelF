import AffineAudit

/-! At v = b-u, w = 2*u-b, the step m+1 word is affine in v,w.
All indices in the check are counted from this word. Label 7 is a
sentinel meaning clear through index 6. -/
namespace Offsets
open AffineAudit PowerBases

variable {v w : Form} {s t k : Nat}

def initialIndex (v w : Nat) :=
  if w+2 ≤ 2*v ∧ v ≤ w then 2
  else if v = 1 ∧ w = 3 then 4
  else if 2*v = 3*w+3 then 5 else 6

def tag (v w : Form) (k : Nat) :=
  let p := v.plus v
  let q := w.plus (K 2)
  let r := ((w.plus w).plus w).plus (K 3)
  (decide (k = 2) && q.le p && v.le w) ||
  (decide (k = 4) && decide (v = K 1) && decide (w = K 3)) ||
  (decide (k = 5) && decide (p = r)) ||
  (decide (k = 6) && (p.lt q || w.lt v) &&
    (v.apart (K 1) || w.apart (K 3)) && p.apart r)

def digits (v w : Form) :=
  let u := v.plus w
  [u,u,v.minus (K 1),(v.plus v).minus (K 1),v.minus (K 1),u.minus (K 1),u]


theorem correct_tag (ok : tag v w k) : initialIndex (v.eval s t) (w.eval s t) = k := by
  simp only [tag,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (((⟨⟨rfl,p⟩,q⟩|⟨⟨rfl,rfl⟩,rfl⟩)|⟨rfl,p⟩)|⟨⟨⟨rfl,p⟩,q⟩,r⟩)
  · have h := le_eval (s:=s) (t:=t) p
    simp only [add,constant] at h
    exact ite_eq_left ⟨by omega,le_eval q⟩
  · simp [initialIndex]
  · have h := congrArg (fun a : Form => a.eval s t) p
    simp only [add,constant] at h
    unfold initialIndex
    repeat' first | omega | split
  · have a : 2*v.eval s t < w.eval s t + 2 ∨ w.eval s t < v.eval s t := by
      rcases p with p|p
      · have h := lt_eval (s:=s) (t:=t) p
        simp only [add,constant] at h; omega
      · exact Or.inr (lt_eval p)
    have d : v.eval s t ≠ 1 ∨ w.eval s t ≠ 3 := by
      rcases q with q|q
      · exact Or.inl (by simpa using apart_eval (s:=s) (t:=t) q)
      · exact Or.inr (by simpa using apart_eval (s:=s) (t:=t) q)
    have e := apart_eval (s:=s) (t:=t) r
    simp only [add,constant] at e
    unfold initialIndex
    repeat' first | omega | split


def scaled (f : Form) (a : Nat) : Form := ⟨a*f.n,a*f.x,a*f.y⟩

theorem sc (f : Form) (a s t : Nat) : (scaled f a).eval s t = a*f.eval s t := by
  simp [scaled,Form.eval]; grind

/-- A test can also be inconclusive. Only a certified outcome is used. -/
structure Test where
  yes : Bool
  no : Bool

def same (a b : Form) : Test := ⟨decide (a=b),a.apart b⟩
def small (a b : Form) : Test := ⟨a.le b,b.lt a⟩
def either (a b : Test) : Test := ⟨a.yes || b.yes,a.no && b.no⟩
def both (a b : Test) : Test := ⟨a.yes && b.yes,a.no || b.no⟩
def cert (a : Test) (p : Prop) := (a.yes → p) ∧ (a.no → ¬p)
variable {a d : Test} {p q : Prop}

theorem check_same (v w : Form) :
    cert (same v w) (v.eval s t = w.eval s t) := by
  constructor
  · intro h
    have eq : v = w := of_decide_eq_true h
    rw [eq]
  · exact fun h => apart_eval h

theorem check_small (v w : Form) :
    cert (small v w) (v.eval s t ≤ w.eval s t) :=
  ⟨fun h => le_eval h,fun h => Nat.not_le.mpr (lt_eval h)⟩

theorem check_either (ap : cert a p) (dq : cert d q) : cert (either a d) (p ∨ q) := by
  simp only [cert,either,Bool.or_eq_true,Bool.and_eq_true] at *
  grind

theorem check_both (ap : cert a p) (dq : cert d q) : cert (both a d) (p ∧ q) := by
  simp only [cert,both,Bool.or_eq_true,Bool.and_eq_true] at *
  grind

def lastRule (v w : Form) :=
  either (same (scaled v 2) ((scaled w 7).plus (K 5))) <|
  either (same (scaled v 2) ((scaled w 7).plus (K 6))) <|
  either (both (same v (K 3)) (same w (K 11))) <|
  either (both (same v (K 2)) (same w (K 6))) <|
  both (small (K 3) v) <|
  both (small (scaled v 7) (w.plus (K 4))) (small ((scaled w 5).plus (K 26)) (scaled v 38))

abbrev lastCase (v w : Nat) : Prop :=
  2*v = 7*w+5 ∨ 2*v = 7*w+6 ∨ v = 3 ∧ w = 11 ∨ v = 2 ∧ w = 6 ∨
    3 ≤ v ∧ 7*v ≤ w+4 ∧ 5*w+26 ≤ 38*v

theorem last_correct : cert (lastRule v w) (lastCase (v.eval s t) (w.eval s t)) := by
  have val := check_either (check_same (s:=s) (t:=t) (scaled v 2) ((scaled w 7).plus (K 5))) <|
    check_either (check_same (s:=s) (t:=t) (scaled v 2) ((scaled w 7).plus (K 6))) <|
    check_either (check_both (check_same (s:=s) (t:=t) v (K 3)) (check_same (s:=s) (t:=t) w (K 11))) <|
    check_either (check_both (check_same (s:=s) (t:=t) v (K 2)) (check_same (s:=s) (t:=t) w (K 6))) <|
    check_both (check_small (s:=s) (t:=t) (K 3) v) <|
    check_both (check_small (s:=s) (t:=t) (scaled v 7) (w.plus (K 4)))
      (check_small (s:=s) (t:=t) ((scaled w 5).plus (K 26)) (scaled v 38))
  simpa only [lastCase,lastRule,sc,add,constant] using val

def index (v w : Nat) :=
  let i := initialIndex v w
  if i < 6 then i else if lastCase v w then 6 else 7

def guardLabel (v w : Form) (k : Nat) :=
  if k < 6 then tag v w k else
    tag v w 6 && ((decide (k = 6) && (lastRule v w).yes) ||
      (decide (k = 7) && (lastRule v w).no))

theorem predict (ok : guardLabel v w k) : index (v.eval s t) (w.eval s t) = k := by
  unfold guardLabel at ok
  unfold index
  dsimp only
  split at ok
  · rw [correct_tag ok,ite_eq_left (by assumption)]
  · rw [Bool.and_eq_true] at ok
    rw [correct_tag ok.1,ite_eq_right (by decide : ¬6 < 6)]
    have chk := last_correct (v:=v) (w:=w) (s:=s) (t:=t)
    have h := ok.2
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨rfl,yes⟩|⟨rfl,no⟩
    · exact ite_eq_left (chk.1 yes)
    · exact ite_eq_right (chk.2 no)

def verify (v w : Form) (k : Nat) :=
  decide (0 < v.n ∧ 0 < w.n) && guardLabel v w k &&
  AffineAudit.compare ((v.plus w).plus v) (digits v w) k 6
def claim (v w : Nat) :=
  let u := v+w
  let b := u+v
  through b (read b (Earliest.shoulder b u)) (index v w) 6

theorem leaf (v w : Form) (k : Nat) (ok : verify v w k) (s t : Nat) :
    claim (v.eval s t) (w.eval s t) := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pv,pw⟩,label⟩,test⟩ := ok
  have pos : 0 < v.eval s t := by unfold Form.eval; omega
  have pw' : 0 < w.eval s t := by unfold Form.eval; omega
  have hb : 1 < ((v.plus w).plus v).eval s t := by simp; omega
  have run := sound hb test
  have co (f : Form) (hf : 0 < f.n) :
      (f.minus (K 1)).eval s t = f.eval s t - 1 := by
    simp [Form.minus,Form.eval,K]
    omega
  have sum := co (v.plus w) (by simp [Form.plus]; omega)
  have twice := co (v.plus v) (by simp [Form.plus]; omega)
  have same : word s t (digits v w) =
      Earliest.shoulder (v.eval s t + w.eval s t + v.eval s t) (v.eval s t+w.eval s t) := by
    simp [word,digits,atPoint,co v pv,sum,twice,Earliest.shoulder]; omega
  rw [same] at run
  simp only [add] at run
  unfold claim
  dsimp only
  rw [predict label]
  exact run

#print axioms Offsets.leaf
end Offsets
