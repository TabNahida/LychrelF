import BinaryOverlap

/-! Existence at the exceptional width 10 and at every width from 12 on. -/
namespace BinaryOverlap
open Coded Ordinary RunCertificate PalEntrance PowerBases RadixShift TwoWidths ImagePairs

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def f0 (k : Nat) : Frame :=
  ⟨[1,0,1], [0,0] ++ run 2 k ++ [1,1,1,1,1,1,1,0,1,0,0,1], [0,0,1], true⟩
def f1 (k : Nat) : Frame :=
  ⟨[1,0,0], [1,1,1,0,1,0] ++ run 2 k ++ [1,1,1,1,0,0,1,0,1], [1,1,0], true⟩
def f2 (k : Nat) : Frame :=
  ⟨[1,0,0], [0,1,0,0,1,0,0] ++ run 2 k ++ [1,1,0,1,1,1,1,0,0], [1,1,1], true⟩
def f3 (k : Nat) : Frame :=
  ⟨[1,0,1], [1,1,0,0,0,0] ++ run 2 k ++ [1,1,1,0,1,0,0,1,1,1,1], [0,0,0], true⟩
def f4 (k : Nat) : Frame :=
  ⟨[1,1,0], [1,0,1,1,0,1,1,0] ++ run 2 k ++ [1,0,0,0,1,0,0,1,0], [1,0,1], true⟩

local macro "frames" : tactic =>
  `(tactic| (simp [Frame.ok,f0,f1,f2,f3,f4,run,allowed,PowerBases.read]
             try grind -verbose))

local macro "expand_frames" : tactic =>
  `(tactic| (simp [f0,f1,f2,f3,f4,base,Frame.num,Frame.calc,Frame.turn,Frame.run,PowerBases.read,
                   readAppend,readRun hb,size,symmRun,Nat.pow_add] <;> omega))

theorem travel (k : Nat) :
    segment hb ((f0 k).num 2 0) 5 ((base 2 k).num 2 8) := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have t0 : segment hb ((f0 k).num 2 0) 1 ((f1 k).num 2 0) := one (by frames) 0 (by expand_frames)
  have t1 : segment hb ((f1 k).num 2 0) 1 ((f2 k).num 2 0) := one (by frames) 0 (by expand_frames)
  have t2 : segment hb ((f2 k).num 2 0) 1 ((f3 k).num 2 0) := one (by frames) 0 (by expand_frames)
  have t3 : segment hb ((f3 k).num 2 0) 1 ((f4 k).num 2 0) := one (by frames) 0 (by expand_frames)
  have t4 : segment hb ((f4 k).num 2 0) 1 ((base 2 k).num 2 8) :=
    one (by frames) 0 (by expand_frames)
  exact (((t0.join t1).join t2).join t3).join t4

def upper (k : Nat) := [1,0,0,1,2,1,0] ++ constant 2 (k+6)
def lower (k : Nat) := [1,2,1,2,1,1,0] ++ constant 2 (k+5)

def lin : List Nat → Nat × Nat × Nat
  | [] => (1,0,0)
  | t :: xs =>
    let (p,u,v) := lin xs
    (p*4,2*(t*p+u),t+2*v)

theorem transform (m : Word 2) (q l : List Nat) :
    2^span m (l++q) = (lin l).1*2^span m q ∧
    image m (l++q) = (lin l).2.1*2^span m q + (lin l).2.2 + 2^l.length*image m q := by
  induction l with
  | nil => simp [lin]
  | cons t xs ih =>
    rw [List.cons_append,spanCons,image,layer,lin,List.length_cons,Nat.pow_add,Nat.pow_succ _ xs.length,
      ih.1,ih.2]
    grind -verbose

theorem runValue (k : Nat) :
    (f0 k).num 2 0 = 688128*2^k-183 := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  expand_frames

theorem upperEq (k : Nat) :
    image (middle hb (k+6)) (upper k) = (f0 k).num 2 0 := by
  have p : lin [1,0,0,1,2,1,0] = (16384,10496,73) := by decide +kernel
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have bnd := band hb (k+6)
  rw [upper,(transform _ _ _).2,p,bnd.2.1,bnd.2.2.2,runValue,Nat.pow_add]
  change 10496*(2^k*2^6) + 73 + 128*(2*(2^k*2^6-1)) = _
  omega

theorem lowerEq (k : Nat) :
    image (middle hb (k+5)) (lower k) = (f0 k).num 2 0 := by
  have p : lin [1,2,1,2,1,1,0] = (16384,21248,73) := by decide +kernel
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  have bnd := band hb (k+5)
  rw [lower,(transform _ _ _).2,p,bnd.2.1,bnd.2.2.2,runValue,Nat.pow_add]
  change 21248*(2^k*2^5) + 73 + 128*(2*(2^k*2^5-1)) = _
  omega

theorem many (k : Nat) :
    both hb (20+k) 4 8 ((f0 k).num 2 0) := by
  have good := lift_segment (travel k) (safe (r:=0) rfl 8 k)
  have wd : width 2 ((f0 k).num 2 0) = 20+k := by
    rw [(actual hb (show (f0 k).ok 2 by frames) 0).2.2.2]
    simp [f0,size]
    omega
  apply cover wd good
  · have a : count 2 (upper k) 1 = 4 := by
      simp only [upper,List.cons_append,List.nil_append,count,(band hb (k+6)).2.2.1]
      rfl
    have u := fiber hb (band hb (k+6)).1 (upper k) (by rw [a]; decide)
      (by simp [upper,oddSum]) (by rw [upperEq]; exact good)
    have len : span (middle hb (k+6)) (upper k) = 20+k := by
      simp only [upper,List.cons_append,List.nil_append,spanCons,(band hb (k+6)).2.1]
      omega
    rw [a,len,upperEq] at u
    exact u
  · have a : count 2 (lower k) 1 = 8 := by
      simp only [lower,List.cons_append,List.nil_append,count,(band hb (k+5)).2.2.1]
      rfl
    have u := fiber hb (band hb (k+5)).1 (lower k) (by rw [a]; decide)
      (by simp [lower,oddSum]) (by rw [lowerEq]; exact good)
    have len : span (middle hb (k+5)) (lower k) = 20+k-1 := by
      simp only [lower,List.cons_append,List.nil_append,spanCons,(band hb (k+5)).2.1]
      omega
    rw [a,len,lowerEq] at u
    exact u

theorem allLarge (k : Nat) :
    ∃ y, parents (20+k) y ∧ Lychrel hb y := by
  obtain ⟨len,good,⟨f,_,p,m⟩,⟨g,_,q,n⟩,_⟩ := many k
  exact ⟨_,⟨len,⟨f 0,(p 0).1,(m _).mpr ⟨0,rfl⟩⟩,
    ⟨g 0,(q 0).1,(n _).mpr ⟨0,rfl⟩⟩⟩,good⟩

def adds (d x y : Nat) :=
  sized 2 5 d x && (x + fixedReverse 2 5 d x == y)

def inputs (d x z y : Nat) :=
  sized 2 5 d y && adds d x y && adds (d-1) z y

theorem identified {d x z y : Nat} (ok : inputs d x z y = true) : parents d y := by
  simp only [inputs,adds,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨a,b,c⟩,f,g⟩ := ok
  obtain ⟨px,dx,rx⟩ := sized_ok hb b
  obtain ⟨pz,dz,rz⟩ := sized_ok hb f
  exact ⟨(sized_ok hb a).2.1,⟨x,px,dx,by rw [rx,c]⟩,⟨z,pz,dz,by rw [rz,g]⟩⟩

def gate : Row := ⟨2,1,12,4,2,1,2605,0,0⟩
def cycle : List Row :=
  [⟨2,1,12,4,3,0,1394,1,1⟩,⟨2,1,13,4,2,1,6749,0,0⟩,⟨2,1,13,4,3,0,4520,1,1⟩]

theorem gateSafe : Lychrel hb 0b1010100010110100 := by
  have link : chain 2 1 gate gate cycle = true := by decide +kernel
  exact RunCertificate.checked hb link 0

def strictAt (d : Nat) := ∃ y, parents d y ∧ Lychrel hb y
def positiveAt (d : Nat) := ∃ y, parents d y ∧ VanLandingham.Lychrel 2 y

theorem atA {d x z y k : Nat} {ws : List Nat} (ok : inputs d x z y = true)
    (hit : route 2 5 ((a 2).num 2 k) ws y = true) : strictAt d :=
  ⟨y,identified ok,(route_ok hb hit (family (r:=0) rfl k)).2⟩

theorem firstStrict : parents 10 0b1010010001 ∧ Lychrel hb 0b1010010001 := by
  have ins : inputs 10 0b1001001000 0b110011110 0b1010010001 = true := by decide +kernel
  have h : route 2 5 ((a 2).num 2 3) [10,11,12] 0b1010010001 = true := by decide +kernel
  exact ⟨identified ins,(route_ok hb h (family (r:=0) rfl 3)).2⟩

theorem baseCases {d : Nat} (lo : 12 ≤ d) (hi : d ≤ 19) : strictAt d := by
  rcases (show d=12 ∨ d=13 ∨ d=14 ∨ d=15 ∨ d=16 ∨ d=17 ∨ d=18 ∨ d=19 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact atA (x:=0b100100101000) (z:=0b11001111110) (y:=0b101001110001)
      (k:=6) (ws:=[12,13,14,15,15,16,16,17,17,18,18]) (by decide +kernel) (by decide +kernel)
  · have e : inputs 13 0b1000011111000 0b110101101110 0b1010011011001 = true := by decide +kernel
    have h : route 2 5 0b1010100010110100 [13,14,15] 0b1010011011001 = true := by decide +kernel
    exact ⟨_,identified e,(route_ok hb h gateSafe).2⟩
  · exact atA (x:=0b10010001001000) (z:=0b1100100111110) (y:=0b10100011010001)
      (k:=5) (ws:=[14,15,16]) (by decide +kernel) (by decide +kernel)
  · exact atA (x:=0b100000011101100) (z:=0b11110100111110) (y:=0b101110001101101)
      (k:=6) (ws:=[15,16,17,18,18]) (by decide +kernel) (by decide +kernel)
  · exact atA (x:=0b1001000010101000) (z:=0b110011001111110) (y:=0b1010010110110001)
      (k:=7) (ws:=[16,17,18,19,19,20,20]) (by decide +kernel) (by decide +kernel)
  · exact atA (x:=0b10001010011011000) (z:=0b1101000110011110) (y:=0b10100101100101001)
      (k:=8) (ws:=[17,18,19,20,20,21,21,22,22]) (by decide +kernel) (by decide +kernel)
  · exact atA (x:=0b100010011110111000) (z:=0b11010001110111110) (y:=0b101001111101001001)
      (k:=8) (ws:=[18,19,20,21,21,22,22]) (by decide +kernel) (by decide +kernel)
  · exact atA (x:=0b1000100111110111000) (z:=0b110100011110111110) (y:=0b1010011111101001001)
      (k:=8) (ws:=[19,20,21,22,22]) (by decide +kernel) (by decide +kernel)

theorem strictRange (d : Nat) : strictAt d ↔ d = 10 ∨ 12 ≤ d := by
  constructor
  · rintro ⟨y,h,a⟩
    by_cases p : 12 ≤ d
    · exact Or.inr p
    obtain ⟨ok,neq⟩ := (VanLandingham.strict_iff hb).mp a
    exact Or.inl (((small (by omega) h ok).2.resolve_left neq).1)
  · rintro (rfl|wide)
    · exact ⟨_,firstStrict⟩
    by_cases q : d ≤ 19
    · exact baseCases wide q
    · simpa [Nat.add_sub_of_le (show 20 ≤ d by omega),strictAt] using allLarge (d-20)

theorem uniqueStrict (y : Nat) :
    parents 10 y ∧ Lychrel hb y ↔ y = 0b1010010001 := by
  constructor
  · rintro ⟨two,ok⟩
    obtain ⟨yes,no⟩ := (VanLandingham.strict_iff hb).mp ok
    exact ((small (by decide) two yes).2.resolve_left no).2
  · rintro rfl
    exact firstStrict

theorem six : positiveAt 6 := by
  have e : inputs 6 0b100100 0b11110 0b101101 = true := by decide +kernel
  have h : certify 2 5 0b101101 ((a 2).num 2 1) 6 [7,8] = true := by decide +kernel
  exact ⟨_,identified e,(arrival hb h (family (r:=0) rfl 1)).2.2.2.1⟩

theorem eight : positiveAt 8 := by
  have e : inputs 8 0b10001100 0b1111110 0b10111101 = true := by decide +kernel
  have h : certify 2 5 0b10111101 ((base 2 1).num 2 1) 8 [9,10] = true := by decide +kernel
  exact ⟨_,identified e,(arrival hb h (safe (r:=0) rfl 1 1)).2.2.2.1⟩

theorem positiveRange (d : Nat) : positiveAt d ↔ d = 6 ∨ d = 8 ∨ d = 10 ∨ 12 ≤ d := by
  constructor
  · rintro ⟨y,h,a⟩
    by_cases p : 12 ≤ d
    · omega
    · have := (small (by omega) h a).1
      omega
  · rintro (rfl|rfl|h)
    · exact six
    · exact eight
    obtain ⟨y,two,ok⟩ := (strictRange d).mpr h
    exact ⟨y,two,VanLandingham.of_strict ok⟩

#print axioms many
#print axioms strictRange
#print axioms uniqueStrict
#print axioms positiveRange

end BinaryOverlap
