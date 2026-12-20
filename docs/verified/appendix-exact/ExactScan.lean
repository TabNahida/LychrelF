import DecimalGlue

/-! Simultaneous comparison of twelve unsigned seven-bit values.
Each occupies the low six bits of a separate byte. Inserting a high
bit before subtraction prevents borrows between the bytes. -/
namespace FourPhase.Prefix.Exacts
open Numeric

def covers (amount x y : Nat) : Bool :=
  Nat.beq ((((x &&& 39458731918868905389725810559) + amount) - (y &&& 39458731918868905389725810559)) &&&
    39769430595395432203818139776) 39769430595395432203818139776

def below (x y : Nat) := covers 39769430595395432203818139776 x y
def signal (i : Nat) :=
  ((4503599627538223 >>> i)%2) + 2*((2975988565234000 >>> i)%2)

def step (x y e : Nat) := y ≤ x+2 ∧ (x%2=0 → y=x+2 → signal (x/2) = e)
instance (x y e : Nat) : Decidable (step x y e) := by unfold step; infer_instance

def lane (x : Nat) : Nat → Nat
  | 0 => x%128
  | i+1 => lane (x/256) i

def fast (x y : Nat) := covers 40390827948448485832002798210 x (y ||| 310698676526526814092329217)

def paid (x z g : Nat) : Bool :=
  let y := z/2
  fast x y || (List.range 12).all fun j =>
    decide (step (lane x j) (lane y j) (z%2+2*g))

def growth (k r : Nat) := if r < 10^k then 0 else 1

def raised (p : Nat) (marked : Bool) : Nat :=
  bif marked then 256*p + 106 else p

def advance (p : Nat) (marked : Bool) : Nat :=
  2*raised p marked + marked.toNat

def move : Nat → Tree → Nat → Nat → Nat → Bool → Nat
  | 0, t, _, _, _, b => advance t.cap b
  | k+1, t, l, r, u, b =>
    let x := l%10
    let y := r/(u/10)
    move k (go t (x+y)) (l/10) (r%(u/10)) (u/10) (b && (x == y))

def target (root : Tree) (k l r : Nat) : Nat :=
  let v := 10^k
  move k root l r (if r < v then v else 10*v) true

def scan (root : Tree) : Nat → Tree → Nat → Nat → Nat → Bool
  | _, .leaf p, k, l, r =>
    paid p (target root k l r) (growth k r) && paid p (target root k l (r+1)) (growth k (r+1))
  | 0, .fork _ _, _, _, _ => false
  | d+1, .fork p f, k, l, r => (List.range 19).all fun i =>
      below p (f i).cap && scan root d (f i) (k+1) (l+10^k*i) (10*r+i)

def initial : Nat := 86189447908096294133262185

def Valid (d : Nat) (f : Nat → Tree) : Prop :=
  lead.all (fun i => below initial (f i).cap && scan (.fork initial f) d (f i) 1 i i) = true

def slot (data i : Nat) := Tree.leaf ((data >>> (96*i))%79228162514264337593543950336)
def block (m data : Nat) := Tree.fork m (slot data)

def cell (root : Tree) (d p : Nat) (f : Nat → Tree) (k l r : Nat) (i : Nat) :=
  below p (f i).cap && scan root d (f i) (k+1) (l+10^k*i) (10*r+i)

theorem takeCell {root : Tree} {d p : Nat} {f : Nat → Tree} {k l r : Nat} {i : Nat}
    (u : below p (f i).cap = true) (v : scan root d (f i) (k+1) (l+10^k*i) (10*r+i) = true) :
    cell root d p f k l r i = true := Bool.and_eq_true_iff.mpr ⟨u,v⟩

theorem attach {root : Tree} {d p : Nat} {f : Nat → Tree} {k l r : Nat}
    (e : checkSet (cell root d p f k l r) (List.range 19)) :
    scan root (d+1) (.fork p f) k l r = true := e

theorem allLead {d : Nat} {f : Nat → Tree}
    (h1 : cell (.fork initial f) d initial f 0 0 0 1 = true)
    (h2 : cell (.fork initial f) d initial f 0 0 0 2 = true)
    (h3 : cell (.fork initial f) d initial f 0 0 0 3 = true)
    (h4 : cell (.fork initial f) d initial f 0 0 0 4 = true)
    (h5 : cell (.fork initial f) d initial f 0 0 0 5 = true)
    (h6 : cell (.fork initial f) d initial f 0 0 0 6 = true)
    (h7 : cell (.fork initial f) d initial f 0 0 0 7 = true)
    (h8 : cell (.fork initial f) d initial f 0 0 0 8 = true)
    (h9 : cell (.fork initial f) d initial f 0 0 0 9 = true)
    (h10 : cell (.fork initial f) d initial f 0 0 0 10 = true)
    (h11 : cell (.fork initial f) d initial f 0 0 0 11 = true)
    (h12 : cell (.fork initial f) d initial f 0 0 0 12 = true)
    (h13 : cell (.fork initial f) d initial f 0 0 0 13 = true)
    (h14 : cell (.fork initial f) d initial f 0 0 0 14 = true)
    (h15 : cell (.fork initial f) d initial f 0 0 0 15 = true)
    (h16 : cell (.fork initial f) d initial f 0 0 0 16 = true)
    (h17 : cell (.fork initial f) d initial f 0 0 0 17 = true)
    (h18 : cell (.fork initial f) d initial f 0 0 0 18 = true)
    : Valid d f := by
  have s : checkSet (cell (.fork initial f) d initial f 0 0 0) lead :=
    (cons h1 (cons h2 (cons h3 (cons h4 (cons h5 (cons h6 (cons h7 (cons h8 (cons h9 (cons h10 (cons h11 (cons h12 (cons h13 (cons h14 (cons h15 (cons h16 (cons h17 (cons h18 (show checkSet _ [] from rfl)))))))))))))))))))
  exact s

end FourPhase.Prefix.Exacts
