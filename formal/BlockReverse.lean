import RunCertificate

/-! Checking a long fixed-width reversal in independent power-of-two blocks.
A leaf proof only reduces on its own digits. Concatenation requires no
conversion of the combined numeral to or from a list. -/
namespace BlockReverse
open RunCertificate

structure Block where
  val : Nat
  back : Nat

def Good (b d : Nat) (x : Block) : Prop :=
  x.val < b^(2^d) ∧ splitReverse b d x.val = x.back

instance (b d : Nat) (x : Block) : Decidable (Good b d x) := by
  unfold Good
  infer_instance

theorem zero {b : Nat} (hb : 1 < b) (d : Nat) : Good b d ⟨0,0⟩ := by
  constructor
  · exact Nat.pow_pos (by omega)
  · change splitReverse b d 0 = 0
    induction d with
    | zero => rfl
    | succ d ih => simp [splitReverse, ih]

def join (b d : Nat) (x y : Block) : Block :=
  let t := b^(2^d)
  ⟨x.val*t + y.val, y.back*t + x.back⟩

theorem Good.joinGood {b d : Nat} (hb : 1 < b) {x y : Block}
    (hx : Good b d x) (hy : Good b d y) : Good b (d+1) (join b d x y) := by
  obtain ⟨lx,rx⟩ := hx
  obtain ⟨ly,ry⟩ := hy
  have hp := Nat.pow_pos (n:=2^d) (by omega : 0 < b)
  constructor
  · change x.val * b^(2^d) + y.val < b^(2^(d+1))
    rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
    calc
      _ < x.val * b^(2^d) + b^(2^d) := Nat.add_lt_add_left ly _
      _ = (x.val+1) * b^(2^d) := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ lx
  · change splitReverse b (d+1) (x.val * b^(2^d) + y.val) =
      y.back * b^(2^d) + x.back
    rw [splitReverse, Nat.mul_comm x.val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ly,
        Nat.mul_add_div hp, Nat.div_eq_of_lt ly, Nat.add_zero, rx, ry]

/-- The large ends have been padded on the left to a common power of two. -/
structure Phase where
  w : Nat
  d : Nat
  x : Block
  y : Block
  r : Nat
  l : Nat
  e : Nat
  z : Nat
  s : Nat

def Phase.row (p : Phase) : Row :=
  ⟨p.w,p.d,p.l,p.e,p.x.val,p.r,p.z,p.s,p.y.val⟩

def Phase.turn (p : Phase) (b : Nat) : Row :=
  let t := b^(2^p.d-p.w)
  ⟨p.w,p.d,p.l,p.e,p.y.back/t,p.s,fixedReverse b p.e p.l p.z,p.r,p.x.back/t⟩

def Test (b h : Nat) (p : Phase) (q : Row) : Prop :=
  0 < p.w ∧ p.w ≤ 2^p.d ∧ p.l ≤ 2^p.e ∧
  b^(p.w-1) ≤ p.x.val ∧ p.x.val < b^p.w ∧ p.z < b^p.l ∧ p.y.val < b^p.w ∧
  p.r < b ∧ p.s < b ∧ p.x.val ≠ (p.turn b).x ∧
  (p.row.poly b).plus ((p.turn b).poly b) = (q.poly b).shift b h

instance (b h : Nat) (p : Phase) (q : Row) : Decidable (Test b h p q) := by
  unfold Test
  infer_instance

theorem edge {b h : Nat} {p : Phase} {q : Row}
    (x : Good b p.d p.x) (y : Good b p.d p.y) (ok : Test b h p q) :
    p.row.legal b ∧ Follows b h p.row q := by
  have turn : p.row.turn b = p.turn b := by
    simp only [Row.turn,Phase.row,Phase.turn,fixedReverse,x.2,y.2]
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11⟩ := ok
  rw [← turn] at p10 p11
  exact ⟨⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩,p11⟩

theorem checkFour {b : Nat} (hb : 1 < b) (a c d f : Phase)
    (h1 : a.row.legal b ∧ Follows b 0 a.row c.row)
    (h2 : c.row.legal b ∧ Follows b 0 c.row d.row)
    (h3 : d.row.legal b ∧ Follows b 0 d.row f.row)
    (h4 : f.row.legal b ∧ Follows b 1 f.row a.row) (k : Nat) :
    Coded.Lychrel hb (a.row.num b k) := by
  apply checked (xs:=[c.row,d.row,f.row]) (h:=1) hb _ k
  simp only [chain,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h1,h2,h3,h4⟩

end BlockReverse
