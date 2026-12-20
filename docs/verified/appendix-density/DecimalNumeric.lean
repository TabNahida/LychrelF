import DecimalTree

/-! Weighted checks on packed low and high decimal blocks. The witness
tree is independent of the coefficient on the number of steps. -/
namespace FourPhase.Prefix.Numeric

def go : Tree → Nat → Tree
  | .leaf p, _ => .leaf p
  | .fork _ f, i => f i

def eval : Nat → Tree → Nat → Nat → Nat → Nat → Nat
  | 0, t, _, _, _, b => b + t.cap
  | k+1, t, l, r, u, b =>
    let x := l%10
    let y := r/(u/10)
    eval k (go t (x+y)) (l/10) (r%(u/10)) (u/10) (if x == y then b else 0)

def chargeAt (root : Tree) (b k l r : Nat) :=
  let v := 10^k
  eval k root l r (if r < v then v else 10*v) b

def scan (root : Tree) (a b : Nat) : Nat → Tree → Nat → Nat → Nat → Bool
  | _, .leaf p, k, l, r =>
    Nat.ble (chargeAt root b k l r) (a+p) && Nat.ble (chargeAt root b k l (r+1)) (a+p)
  | 0, .fork _ _, _, _, _ => false
  | d+1, .fork p f, k, l, r => (List.range 19).all fun i =>
      Nat.ble (f i).cap p && scan root a b d (f i) (k+1) (l+10^k*i) (10*r+i)

def Valid (a b d m : Nat) (f : Nat → Tree) : Prop :=
  lead.all (fun i => Nat.ble (f i).cap m && scan (.fork m f) a b d (f i) 1 i i) = true

end FourPhase.Prefix.Numeric
