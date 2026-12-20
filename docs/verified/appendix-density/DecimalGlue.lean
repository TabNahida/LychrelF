import DecimalNumeric

/-! Group adjacent cells into small kernel checks. The structural lemmas
only replace a single large conjunction by its individual conjuncts. -/
namespace FourPhase.Prefix.Numeric

def cell (root : Tree) (a b d p : Nat) (f : Nat → Tree) (k l r : Nat) (i : Nat) :=
  Nat.ble (f i).cap p && scan root a b d (f i) (k+1) (l+10^k*i) (10*r+i)

theorem takeCell {root : Tree} {a b d p : Nat} {f : Nat → Tree} {k l r : Nat} {i : Nat}
    (u : Nat.ble (f i).cap p = true) (v : scan root a b d (f i) (k+1) (l+10^k*i) (10*r+i) = true) :
    cell root a b d p f k l r i = true := Bool.and_eq_true_iff.mpr ⟨u,v⟩

def checkSet (f : Nat → Bool) (a : List Nat) := a.all f = true
theorem cons {f : Nat → Bool} {a : Nat} {w : List Nat} (u : f a = true)
    (v : checkSet f w) : checkSet f (a::w) := Bool.and_eq_true_iff.mpr ⟨u,v⟩

theorem all19 {f : Nat → Bool}
    (h0 : f 0 = true)
    (h1 : f 1 = true)
    (h2 : f 2 = true)
    (h3 : f 3 = true)
    (h4 : f 4 = true)
    (h5 : f 5 = true)
    (h6 : f 6 = true)
    (h7 : f 7 = true)
    (h8 : f 8 = true)
    (h9 : f 9 = true)
    (h10 : f 10 = true)
    (h11 : f 11 = true)
    (h12 : f 12 = true)
    (h13 : f 13 = true)
    (h14 : f 14 = true)
    (h15 : f 15 = true)
    (h16 : f 16 = true)
    (h17 : f 17 = true)
    (h18 : f 18 = true)
    : checkSet f (List.range 19) :=
  (cons h0 (cons h1 (cons h2 (cons h3 (cons h4 (cons h5 (cons h6 (cons h7 (cons h8 (cons h9 (cons h10 (cons h11 (cons h12 (cons h13 (cons h14 (cons h15 (cons h16 (cons h17 (cons h18 (show checkSet _ [] from rfl))))))))))))))))))))

theorem attach {root : Tree} {a b d p : Nat} {f : Nat → Tree} {k l r : Nat}
    (e : checkSet (cell root a b d p f k l r) (List.range 19)) :
    scan root a b (d+1) (.fork p f) k l r = true := e

theorem all18 {a b d m : Nat} {f : Nat → Tree}
    (h1 : cell (.fork m f) a b d m f 0 0 0 1 = true)
    (h2 : cell (.fork m f) a b d m f 0 0 0 2 = true)
    (h3 : cell (.fork m f) a b d m f 0 0 0 3 = true)
    (h4 : cell (.fork m f) a b d m f 0 0 0 4 = true)
    (h5 : cell (.fork m f) a b d m f 0 0 0 5 = true)
    (h6 : cell (.fork m f) a b d m f 0 0 0 6 = true)
    (h7 : cell (.fork m f) a b d m f 0 0 0 7 = true)
    (h8 : cell (.fork m f) a b d m f 0 0 0 8 = true)
    (h9 : cell (.fork m f) a b d m f 0 0 0 9 = true)
    (h10 : cell (.fork m f) a b d m f 0 0 0 10 = true)
    (h11 : cell (.fork m f) a b d m f 0 0 0 11 = true)
    (h12 : cell (.fork m f) a b d m f 0 0 0 12 = true)
    (h13 : cell (.fork m f) a b d m f 0 0 0 13 = true)
    (h14 : cell (.fork m f) a b d m f 0 0 0 14 = true)
    (h15 : cell (.fork m f) a b d m f 0 0 0 15 = true)
    (h16 : cell (.fork m f) a b d m f 0 0 0 16 = true)
    (h17 : cell (.fork m f) a b d m f 0 0 0 17 = true)
    (h18 : cell (.fork m f) a b d m f 0 0 0 18 = true)
    : Valid a b d m f := by
  have s : checkSet (cell (.fork m f) a b d m f 0 0 0) lead :=
    (cons h1 (cons h2 (cons h3 (cons h4 (cons h5 (cons h6 (cons h7 (cons h8 (cons h9 (cons h10 (cons h11 (cons h12 (cons h13 (cons h14 (cons h15 (cons h16 (cons h17 (cons h18 (show checkSet _ [] from rfl)))))))))))))))))))
  exact s

def choose (k : Nat) (left right : Nat → Tree) (i : Nat) : Tree :=
  bif Nat.ble k i then right i else left i

def item (k : Nat) (t : Tree) (rest : Nat → Tree) (i : Nat) : Tree :=
  bif Nat.beq k i then t else rest i

def fan (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 : Tree) (i : Nat) : Tree :=
  (bif Nat.ble 9 i then (bif Nat.ble 14 i then (bif Nat.ble 16 i then (bif Nat.ble 17 i then (bif Nat.ble 18 i then x18 else x17) else x16) else (bif Nat.ble 15 i then x15 else x14)) else (bif Nat.ble 11 i then (bif Nat.ble 12 i then (bif Nat.ble 13 i then x13 else x12) else x11) else (bif Nat.ble 10 i then x10 else x9))) else (bif Nat.ble 4 i then (bif Nat.ble 6 i then (bif Nat.ble 7 i then (bif Nat.ble 8 i then x8 else x7) else x6) else (bif Nat.ble 5 i then x5 else x4)) else (bif Nat.ble 2 i then (bif Nat.ble 3 i then x3 else x2) else (bif Nat.ble 1 i then x1 else x0))))

end FourPhase.Prefix.Numeric
