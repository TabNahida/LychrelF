import MarkCount

namespace DecimalMark
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def left (p : Nat) : Nat :=
  [0,0,0,0,0,22,2,0,0,0,391,0,0,320,0,37,0,472,0,0,6,31,18,472,0,0,0,
   380,0,0,0,0,0,2,0,0,1,0,2,0,36,0,0,1,0,140,0,0,1,18,15,8,115][p]?.getD 0

def right (p : Nat) : Nat :=
  [2,8,2,9,5,61,22,2,8,2,391,5,6,320,2,18,6,472,5,10,0,50,83,472,2,11,2,
   380,8,23,5,5,4,19,1,1,0,34,33,4,77,1,1,0,27,136,3,1,0,30,29,20,129][p]?.getD 0

def loads (d : Nat) := total (slot left right 472 d) 945

theorem radii : ∀ p, p<53 → left p≤472 ∧ right p≤472 := by decide +kernel

private theorem check0 : loads 0 ≤ 110 := by decide +kernel
private theorem check1 : loads 1 ≤ 110 := by decide +kernel
private theorem check2 : loads 2 ≤ 110 := by decide +kernel
private theorem check3 : loads 3 ≤ 110 := by decide +kernel
private theorem check4 : loads 4 ≤ 110 := by decide +kernel
private theorem check5 : loads 5 ≤ 110 := by decide +kernel
private theorem check6 : loads 6 ≤ 110 := by decide +kernel
private theorem check7 : loads 7 ≤ 110 := by decide +kernel
private theorem check8 : loads 8 ≤ 110 := by decide +kernel
private theorem check9 : loads 9 ≤ 110 := by decide +kernel
private theorem check10 : loads 10 ≤ 110 := by decide +kernel
private theorem check11 : loads 11 ≤ 110 := by decide +kernel
private theorem check12 : loads 12 ≤ 110 := by decide +kernel
private theorem check13 : loads 13 ≤ 110 := by decide +kernel
private theorem check14 : loads 14 ≤ 110 := by decide +kernel
private theorem check15 : loads 15 ≤ 110 := by decide +kernel
private theorem check16 : loads 16 ≤ 110 := by decide +kernel
private theorem check17 : loads 17 ≤ 110 := by decide +kernel
private theorem check18 : loads 18 ≤ 110 := by decide +kernel
private theorem check19 : loads 19 ≤ 110 := by decide +kernel
private theorem check20 : loads 20 ≤ 110 := by decide +kernel
private theorem check21 : loads 21 ≤ 110 := by decide +kernel
private theorem check22 : loads 22 ≤ 110 := by decide +kernel
private theorem check23 : loads 23 ≤ 110 := by decide +kernel
private theorem check24 : loads 24 ≤ 110 := by decide +kernel
private theorem check25 : loads 25 ≤ 110 := by decide +kernel
private theorem check26 : loads 26 ≤ 110 := by decide +kernel
private theorem check27 : loads 27 ≤ 110 := by decide +kernel
private theorem check28 : loads 28 ≤ 110 := by decide +kernel
private theorem check29 : loads 29 ≤ 110 := by decide +kernel
private theorem check30 : loads 30 ≤ 110 := by decide +kernel
private theorem check31 : loads 31 ≤ 110 := by decide +kernel
private theorem check32 : loads 32 ≤ 110 := by decide +kernel
private theorem check33 : loads 33 ≤ 110 := by decide +kernel
private theorem check34 : loads 34 ≤ 110 := by decide +kernel
private theorem check35 : loads 35 ≤ 110 := by decide +kernel
private theorem check36 : loads 36 ≤ 110 := by decide +kernel
private theorem check37 : loads 37 ≤ 110 := by decide +kernel
private theorem check38 : loads 38 ≤ 110 := by decide +kernel
private theorem check39 : loads 39 ≤ 110 := by decide +kernel
private theorem check40 : loads 40 ≤ 110 := by decide +kernel
private theorem check41 : loads 41 ≤ 110 := by decide +kernel
private theorem check42 : loads 42 ≤ 110 := by decide +kernel
private theorem check43 : loads 43 ≤ 110 := by decide +kernel
private theorem check44 : loads 44 ≤ 110 := by decide +kernel
private theorem check45 : loads 45 ≤ 110 := by decide +kernel
private theorem check46 : loads 46 ≤ 110 := by decide +kernel
private theorem check47 : loads 47 ≤ 110 := by decide +kernel
private theorem check48 : loads 48 ≤ 110 := by decide +kernel
private theorem check49 : loads 49 ≤ 110 := by decide +kernel
private theorem check50 : loads 50 ≤ 110 := by decide +kernel
private theorem check51 : loads 51 ≤ 110 := by decide +kernel
private theorem check52 : loads 52 ≤ 110 := by decide +kernel

theorem costs : ∀ d, d<53 → loads d ≤ 110 := by
  intro d h
  by_cases u0 : d=0
  · rw [u0]
    exact check0
  by_cases u1 : d=1
  · rw [u1]
    exact check1
  by_cases u2 : d=2
  · rw [u2]
    exact check2
  by_cases u3 : d=3
  · rw [u3]
    exact check3
  by_cases u4 : d=4
  · rw [u4]
    exact check4
  by_cases u5 : d=5
  · rw [u5]
    exact check5
  by_cases u6 : d=6
  · rw [u6]
    exact check6
  by_cases u7 : d=7
  · rw [u7]
    exact check7
  by_cases u8 : d=8
  · rw [u8]
    exact check8
  by_cases u9 : d=9
  · rw [u9]
    exact check9
  by_cases u10 : d=10
  · rw [u10]
    exact check10
  by_cases u11 : d=11
  · rw [u11]
    exact check11
  by_cases u12 : d=12
  · rw [u12]
    exact check12
  by_cases u13 : d=13
  · rw [u13]
    exact check13
  by_cases u14 : d=14
  · rw [u14]
    exact check14
  by_cases u15 : d=15
  · rw [u15]
    exact check15
  by_cases u16 : d=16
  · rw [u16]
    exact check16
  by_cases u17 : d=17
  · rw [u17]
    exact check17
  by_cases u18 : d=18
  · rw [u18]
    exact check18
  by_cases u19 : d=19
  · rw [u19]
    exact check19
  by_cases u20 : d=20
  · rw [u20]
    exact check20
  by_cases u21 : d=21
  · rw [u21]
    exact check21
  by_cases u22 : d=22
  · rw [u22]
    exact check22
  by_cases u23 : d=23
  · rw [u23]
    exact check23
  by_cases u24 : d=24
  · rw [u24]
    exact check24
  by_cases u25 : d=25
  · rw [u25]
    exact check25
  by_cases u26 : d=26
  · rw [u26]
    exact check26
  by_cases u27 : d=27
  · rw [u27]
    exact check27
  by_cases u28 : d=28
  · rw [u28]
    exact check28
  by_cases u29 : d=29
  · rw [u29]
    exact check29
  by_cases u30 : d=30
  · rw [u30]
    exact check30
  by_cases u31 : d=31
  · rw [u31]
    exact check31
  by_cases u32 : d=32
  · rw [u32]
    exact check32
  by_cases u33 : d=33
  · rw [u33]
    exact check33
  by_cases u34 : d=34
  · rw [u34]
    exact check34
  by_cases u35 : d=35
  · rw [u35]
    exact check35
  by_cases u36 : d=36
  · rw [u36]
    exact check36
  by_cases u37 : d=37
  · rw [u37]
    exact check37
  by_cases u38 : d=38
  · rw [u38]
    exact check38
  by_cases u39 : d=39
  · rw [u39]
    exact check39
  by_cases u40 : d=40
  · rw [u40]
    exact check40
  by_cases u41 : d=41
  · rw [u41]
    exact check41
  by_cases u42 : d=42
  · rw [u42]
    exact check42
  by_cases u43 : d=43
  · rw [u43]
    exact check43
  by_cases u44 : d=44
  · rw [u44]
    exact check44
  by_cases u45 : d=45
  · rw [u45]
    exact check45
  by_cases u46 : d=46
  · rw [u46]
    exact check46
  by_cases u47 : d=47
  · rw [u47]
    exact check47
  by_cases u48 : d=48
  · rw [u48]
    exact check48
  by_cases u49 : d=49
  · rw [u49]
    exact check49
  by_cases u50 : d=50
  · rw [u50]
    exact check50
  by_cases u51 : d=51
  · rw [u51]
    exact check51
  by_cases u52 : d=52
  · rw [u52]
    exact check52
  omega

theorem peak : loads 9=110 ∧ loads 11=110 := by decide +kernel

/-- Only this predicate is left for the finite independent replays. -/
def Table := ∀ p, p<53 → Free p (left p) (right p)

theorem windows (checks : Table) : Windows left right 472 := by
  intro p h
  exact ⟨(radii _ h).1,(radii _ h).2,checks p h⟩

theorem cleared (checks : Table) : Clear 472 := by
  intro p h
  exact ⟨_,_,windows checks p h⟩

theorem visits (checks : Table) {x : Nat} (pos : 0<x) (k n : Nat) :
    total (fun t => seen x (t+472)) n ≤ 110*total (miss x k) (n+944) :=
  bound_visits (windows checks) pos costs k n

theorem infinite_tail (checks : Table) {x k a : Nat} (pos : 0<x)
    (w : ∀ t, a≤t → DecimalStrip.factor (DecimalStrip.O x t)=Cycle k t) :
    VanLandingham.Lychrel 10 (DecimalStrip.O x (a+472)) ∧
    Coded.Lychrel DecimalStrip.ten (DecimalStrip.O x (a+473)) :=
  tail (cleared checks) pos w

end DecimalMark
