import SeamRead

namespace DecimalSeam
open DecimalStrip (Gate Cell ten W O cut factor)
open Middle (next)
set_option maxRecDepth 32768
set_option maxHeartbeats 0
variable {x y j k i n m p t u v d r : Nat}

/-- Two compact decimal inputs. The 237-digit input copies the observed
pair of histories. The 253-digit input realises the maximal prefix. -/
def source : Nat :=
  447303366942403974204579199179648289090470369017642891390854489144202056169518406043264587093007043308969105242281592858296083241510979792351700291686462240603924871561202440884459083198246819972965091882746982891875402480393348674302644

def witness : Nat :=
  1741871475202595587918372745496931206704688070873175472156451602138872001351500640114327682073511596085017551091149990179199894207000000509000690165621579605015381285624401047094163001269920206263551275671279070787396711139695536272720785506192565178156

/-- Phase zero is the start of the long return, not the start of
the block in the integer projection. -/
def left : List Nat :=
  [0,9,3,8,2,22,1,1,8,2,9,3,0,2,23,1,0,0,23,1,22,1,25,0,3,14,0,3,22,23,15,0,3,2,0,4,19,24,1,1,1,6,16,0,1,3,3,24,0,4,3,18,3,2,7,1,6,2,18,1,2,11,2,13,0,2,1,23,1,1,1,21,3,10,1,6,2,2,15,2,1,17,7,6,2,3,1,2,8,12,14,3,0,0,18,22,1,1,0,1,18,3,20,0,17,2,1,13,0,9,2,15,1,2,14,1,14,2,1,1,23,1,3,1,19,1,7,2,13,2,1,23,1,1,6,10,12,2,1,2,0,18,17,16,1,2,3,20,20,0,1,3,3]

def right : List Nat :=
  [3,11,2,9,2,18,1,3,8,2,14,0,3,0,21,3,1,3,10,3,12,1,14,1,3,24,1,0,19,17,17,1,0,2,3,11,10,24,1,1,1,23,4,3,3,2,0,22,1,17,0,11,3,2,23,1,10,2,14,1,2,14,2,15,0,2,3,21,1,1,3,25,0,19,1,6,2,0,8,2,3,16,9,12,2,0,3,2,23,7,14,0,3,3,11,24,1,1,1,1,6,2,13,1,12,2,3,21,1,16,0,17,3,0,20,3,12,0,3,3,12,1,2,3,20,1,7,2,14,2,1,15,1,3,8,8,12,0,1,2,3,11,25,16,1,2,2,24,19,1,1,2,2]

def code (t : Nat) := left[t%53]?.getD 0

def sample (t : Nat) : Request :=
  ⟨left[t]?.getD 0,some (right[t]?.getD 0),false⟩

def aim (t : Nat) : Request :=
  ⟨if t<135 then code (48+t) else 1,none,true⟩

def copies (x j p n : Nat) :=
  ∀ t, t<n → atCut (O x t) j (code (p+t))

theorem reference : traces source 112 sample 153 :=
  Read.certify (by decide +kernel)

theorem attained : traces witness 110 aim 136 :=
  Read.certify (by decide +kernel)

end DecimalSeam
