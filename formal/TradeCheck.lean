import Init

namespace DecimalTrade
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

inductive Bank where
| row (n : Nat)
| fork (k : Nat) (left right : Bank)

def fetch : Bank → Nat → Nat
| .row k, _ => k
| .fork j l r, i => if i<j then fetch l i else fetch r i

def read (t : Bank) (id q : Nat) : Nat :=
  if id<8 then id else
    (fetch t (id/8) >>> (361 * ((id/8)%64)+19*q))%524288

def every : Nat → (Nat → Bool) → Bool
| 0, _ => true
| k+1, f => f k && every k f

/-- x and y are cursors in the input and output trees. A nonzero d
delays the high digit d-1 by one position after a width gain.
c and h are low and high carries. m records agreement so far. -/
structure Point where
  x : Nat
  y : Nat
  d : Nat
  c : Nat
  m : Nat
  h : Nat

def Point.final (s : Point) : Bool :=
  (if s.d=0 then 0 else 2)+s.m+s.y%8 ≤ 1+s.x%8

def push (t : Bank) (s : Point) (q a : Nat) : Point :=
  let l := (q+s.c)%10
  let u := (q+a)%10
  let b := if s.d=0 then u else s.d-1
  ⟨read t s.x q,read t s.y (l+b),if s.d=0 then 0 else u+1,
   (q+s.c)/10,if b=l then s.m else 0,a⟩

/-- For high carry h before a column the nineteen possible inputs
and next carries have 2*q+a = 19*h+v, where v ranges from 0 to 18. -/
def step (t : Bank) (s : Point) (v : Nat) : Point :=
  let e := 19*s.h+v
  push t s (e/2) (e%2)

def verify (t : Bank) : Nat → Point → Bool
  | 0, s => s.final
  | n+1, s =>
    if s.x<8 then s.final else
      every 19 fun v =>
        let z := step t s v
        (z.x%8 ≤ s.x%8) && verify t n z

def start (t : Bank) (r q a : Nat) : Point :=
  let g := (q+a)/10
  push t ⟨r,r,2*g,0,1,g⟩ q a

def good (t : Bank) (r q a : Nat) :=
  let s := start t r q a
  (s.x%8 ≤ 5) && verify t 13 s

def accepts (t : Bank) (r : Nat) :=
  every 18 fun q => good t r (q+1) 0 && good t r (q+1) 1

theorem every_ok {f : Nat → Bool} {n i : Nat}
    (v : every n f=true) (lt : i<n) : f i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at v
    by_cases e : i=n
    · rw [e];exact v.1
    exact ih v.2 (by omega)

/-- Combine small checks without a single large kernel reduction. -/
theorem combine (t : Bank) (n : Nat) (s : Point)
    (active : 8≤s.x)
    (bounds : (every 19 fun v => (step t s v).x%8 ≤ s.x%8)=true)
    (h0 : verify t n (step t s 0)=true)
    (h1 : verify t n (step t s 1)=true)
    (h2 : verify t n (step t s 2)=true)
    (h3 : verify t n (step t s 3)=true)
    (h4 : verify t n (step t s 4)=true)
    (h5 : verify t n (step t s 5)=true)
    (h6 : verify t n (step t s 6)=true)
    (h7 : verify t n (step t s 7)=true)
    (h8 : verify t n (step t s 8)=true)
    (h9 : verify t n (step t s 9)=true)
    (h10 : verify t n (step t s 10)=true)
    (h11 : verify t n (step t s 11)=true)
    (h12 : verify t n (step t s 12)=true)
    (h13 : verify t n (step t s 13)=true)
    (h14 : verify t n (step t s 14)=true)
    (h15 : verify t n (step t s 15)=true)
    (h16 : verify t n (step t s 16)=true)
    (h17 : verify t n (step t s 17)=true)
    (h18 : verify t n (step t s 18)=true) :
    verify t (n+1) s=true := by
  rw [verify,ite_eq_right (by omega)]
  simp only [every,Bool.and_eq_true,and_true] at bounds ⊢
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,and_true]
  exact bounds

end DecimalTrade
