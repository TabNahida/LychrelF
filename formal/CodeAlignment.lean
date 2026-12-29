import CodeTour

namespace DecimalCoding.Alignment
set_option maxHeartbeats 175000000
set_option maxRecDepth 131072

/-- Read the high bits at flats only. A block has 53 rows and 32 flats. -/
def five : Modes := cycle ++ cycle ++ cycle ++ cycle ++ cycle
def two : Modes := cycle ++ cycle

def six : Nat := 332686879915250474446599700679657455511927301591

theorem six_closes :
    Span five [12,12,4,12,9,6] [12,12,4,12,9,6]
      23898138720304568365884441466623029213884452483988131517257570930918457479083373 six :=
  inspect_ok (m:=17311822225748888098154931474103581208996505337250591767625776302461316992413772) (by decide +kernel)

def sevenA : Nat := 995368474689448131219358422211856603249861318100

theorem sevenA_closes :
    Span five [12,16,12,4,11,10,6] [12,16,12,4,11,10,6]
      23803958016623379400289733208389092865020368452022537022836774093414370352740948 sevenA :=
  inspect_ok (m:=5248084388783796128558636574976391567829302455401866292310835006810794275500615) (by decide +kernel)

def sevenB : Nat := 1265778257482779406808419450374334279674152398425

theorem sevenB_closes :
    Span five [15,7,7,5,4,9,13] [15,7,7,5,4,9,13]
      20659189109436217370090934600430526998117505751050612629161313909067498617379434 sevenB :=
  inspect_ok (m:=926632081415634216477362981374449089569970692794285877091904184148678499488011) (by decide +kernel)

def eightA : Nat := 5936073778728457305

theorem eightA_closes :
    Span two [12,14,9,6,11,18,9,4] [12,14,9,6,11,18,9,4]
      32698132652764112089004004005267 eightA :=
  inspect_ok (m:=37094055566708985563623688548363) (by decide +kernel)

def eightB : Nat := 12872627315147488680

theorem eightB_closes :
    Span two [6,17,10,15,8,17,3,9] [6,17,10,15,8,17,3,9]
      48431186572406177179206538304146 eightB :=
  inspect_ok (m:=41521018229802424466611573395719) (by decide +kernel)

def altA : Nat := 15760124975648393685

theorem altA_closes :
    Span two [18,12,17,8,18,8,16] [18,12,17,8,18,8,16]
      26841762267005951998507954664725 altA :=
  inspect_ok (m:=3803223469463466033823696826446) (by decide +kernel)

def altB : Nat := 11339407948853171340

theorem altB_closes :
    Span two [13,15,14,11,16,9,6] [13,15,14,11,16,9,6]
      32064626504490808571275209512425 altB :=
  inspect_ok (m:=25521847312504465687833217634752) (by decide +kernel)

/-- Rotate the expansion of a point h / (2^n - 1) by r flat steps. -/
def rot (n h r : Nat) := (h*2^r) % (2^n-1)

def Least (n h p : Nat) : Prop :=
  0<p ∧ rot n h p=h ∧ ∀ i, 0<i → i<p → rot n h i≠h

theorem certify {n h p : Nat} (a : 0<p) (b : rot n h p=h)
    (c : (List.range p).all (fun i => decide (i=0 ∨ rot n h i≠h))=true) :
    Least n h p := by
  refine ⟨a,b,fun i hi hip => ?_⟩
  have t := List.all_eq_true.mp c i (List.mem_range.mpr hip)
  exact (of_decide_eq_true t).resolve_left (Nat.ne_of_gt hi)

theorem six_order : Least 160 six 80 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem seven_order : Least 160 sevenA 160 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem eight_order : Least 64 eightB 64 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem alt_order : Least 64 altB 64 :=
  certify (by decide) (by decide +kernel) (by decide +kernel)

theorem phases :
    rot 160 sevenA 16=sevenB ∧
    rot 64 eightB 7=eightA ∧
    rot 64 altB 12=altA := by decide +kernel

theorem denominators :
    (2^160-1)/Nat.gcd sevenA (2^160-1) = 2^80+1 ∧
    (2^64-1)/Nat.gcd eightB (2^64-1) = 2^32+1 ∧
    (2^64-1)/Nat.gcd altB (2^64-1) = 2^32+1 ∧
    Nat.gcd (2^80+1) (2^32+1) = 1 := by decide +kernel

end DecimalCoding.Alignment
