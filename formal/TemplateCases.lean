import TemplateRun

namespace DecimalRead.Template
open Guard.Budget (ten hiBound qBound)
open Middle (upper)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
variable {x y i j k n r t : Nat}

-- The three flags remember correct growth, no aligned addition and no missing label.
def point (p : Four) (i : Nat) (g a m : Bool) (r : Nat) :=
  let z := locate p
  z == 125 || (z == i && g && (r == 0 || a) && (r < 2 || m))

def scan (p : Four) (i : Nat) (g a m : Bool) : Nat → Bool
  | 0 => point p i g a m 0
  | r+1 => point p i g a m (r+1) && each 2 fun h =>
    let q := move p h
    scan q (advance i) (g && p.bit h == gainBit i)
      (a && !decide (aligned p q)) (m && locate q < 125) r

def probe (i : Nat) :=
  !decide (safe i) ||
  each (if i<8 then 19 else 1) fun d => scan (row i d) i true true true 7

-- Split the eight wildcard cases to bound peak memory in the kernel.
theorem small0 : probe 0 = true := by decide +kernel
theorem small1 : probe 1 = true := by decide +kernel
theorem small2 : probe 2 = true := by decide +kernel
theorem small3 : probe 3 = true := by decide +kernel
theorem small4 : probe 4 = true := by decide +kernel
theorem small5 : probe 5 = true := by decide +kernel
theorem small6 : probe 6 = true := by decide +kernel
theorem small7 : probe 7 = true := by decide +kernel

theorem rest : each 125 (fun i => i<8 || probe i) = true := by decide +kernel

theorem probed {i : Nat} (h : i<125) : probe i = true := by
  have w := extract rest h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at w
  rcases w with l|r
  · have f : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases f with e|e|e|e|e|e|e|e <;> subst i
    · exact small0
    · exact small1
    · exact small2
    · exact small3
    · exact small4
    · exact small5
    · exact small6
    · exact small7
  exact r

theorem five_sharp :
    idAt 100299264 = 38 ∧ idAt (O 100299264 1) = 125 ∧
    idAt (O 100299264 6) = 44 ∧ O 100299264 6 = 10592452959 := by decide +kernel

theorem six_sharp :
    idAt 100119553 = 45 ∧ idAt (O 100119553 7) = 52 ∧
    O 100119553 4 = 8944444498 ∧ O 100119553 4 = Ordinary.rev 10 (O 100119553 4) :=
  by decide +kernel

theorem seven_sharp :
    idAt 130080997 = 0 ∧ idAt (O 130080997 8) = 117 ∧
    tick 0 8 = 0 ∧ O 130080997 8 = 1822421224327 := by decide +kernel

end DecimalRead.Template
