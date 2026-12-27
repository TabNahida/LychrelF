import CutMirror

/-! Addition identities on an arbitrary strip, including nonsymmetric tails.
Each induction step removes one gap and the mark immediately after it. -/
namespace PowerCuts.Strip
open PowerBases RadixShift
variable {b t : Nat}
set_option maxHeartbeats 2600000

theorem readStart (hb : 1 < b) (g h : Nat) (s : Strip) :
    num b ((add g h s).start b) =
      ((b:Int)+1)*b^2*b^(add g h s).span - 1 - num b (s.start b) := by
  rw [start,cat,lenBar,complement (startOK hb _),chunkValue hb,lenStart,span]
  simp only [Int.pow_add]
  grind -verbose

theorem readBack (hb : 1 < b) (p g h : Nat) (s : Strip) :
    num b ((add g h s).back b p) =
      ((b:Int)^2-1)*b^(s.span+3+h) - 1 - num b (s.back b h) := by
  rw [back,cat,lenBar,complement (backOK hb _ _),chunkBack hb,lenBack]
  grind -verbose

theorem readMid (ht : 0 < t) (lt : 2*t ≤ b) (g h : Nat) (s : Strip) :
    num b ((add g h s).mid b t) =
      (num b (mark b t h)+1)*b^s.span - 1 - num b (s.mid b t) := by
  rw [mid,cat,cat,zeroValue,lenBar,complement (midOK ht lt _),lenMid]
  grind -verbose

theorem beginSum (hb : 1 < b) (p : Nat) (s : Strip) :
    num b (s.start b) + num b (s.back b p) =
    ((b:Int)+1)*b^2*b^s.span + b^2*num b (s.mid b 1) +
      (if s.even then 1 else (b:Int)^2-3) := by
  induction s generalizing p with
  | tip g =>
    rw [start,back,mid,span,even,zeroValue,chunkValue hb,chunkBack hb]
    simp only [Bool.false_eq_true,↓reduceIte,Int.pow_add]
    grind -verbose
  | add g h s ih =>
    rw [readStart hb,readBack hb,readMid (by decide : 0<1) (by omega),
        markValue (by decide : 0<1) (by omega),even]
    have u := ih h
    cases e : s.even <;> simp only [e,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,Int.pow_add] at u ⊢ <;> grind -verbose

def excess (b t : Nat) (s : Strip) :=
  num b (s.mid b t)+num b (s.other b t)-((b:Int)^s.span-1)

theorem excessTip (hb : 1 < b) (g t : Nat) : (tip g).excess b t = 0 := by
  rw [excess,mid,other,zeroValue,maxValue hb,span]
  grind -verbose

theorem excessAdd (ht : 0 < t) (lt : 2*t ≤ b) (g h : Nat) (s : Strip) :
    (add g h s).excess b t =
      (num b (mark b t h)+num b (mark b t h).reverse-((b:Int)^(h+3)-1))*b^s.span
        - s.excess b t := by
  rw [excess,readMid ht lt,other,cat,cat,maxValue (by omega),List.length_reverse,
    markSize,lenBar,complement (otherOK ht lt _),lenOther,span,excess]
  simp only [Int.pow_add]
  grind -verbose

theorem grow (ht : 0 < t) (lt : 2*(2*t) ≤ b) (s : Strip) :
    s.excess b t = num b (s.mid b (2*t)) + (if s.even then 1 else 0) := by
  induction s with
  | tip g => rw [excessTip (by omega),mid,zeroValue,even]; rfl
  | add g h s ih =>
    rw [excessAdd ht (by omega),delta ht (by omega),readMid (by omega) lt,
        markValue (by omega) lt,even,ih]
    have u : 2*t ≠ b := by omega
    cases e : s.even <;> simp [u] <;> grind -verbose

theorem finish {p : Nat} {s : Strip} (ht : 0 < t) (eq : 2*t = b) (ok : s.good p 1) :
    num b ((s.advance p 1).start b) =
      ((b:Int)+1)*b^2*b^(s.advance p 1).span + b^2*s.excess b t -
        (if s.even then 0 else 1) := by
  have hb : 1 < b := by omega
  induction s generalizing p with
  | tip g =>
    rw [excessTip hb,advance,span,start,chunkValue hb,even]
    simp only [Bool.false_eq_true,↓reduceIte,Int.pow_add]
    grind -verbose
  | add g h s ih =>
    rw [advance,readStart hb,ih ok.2,spanAdvance ok.2,excessAdd ht (by omega),
        delta ht (by omega),even]
    cases e : s.even <;> simp only [eq,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,Int.pow_add] <;> grind -verbose

theorem stageNum (ht : 0 < t) (s : Strip) (b : Nat) :
    num b (s.stage b t) = (t:Int)*(b+1)*b^2*b^s.span + b^2*num b (s.mid b t)
      + t*(b+1)-b := by
  rw [stage,cat,cat,lenMid]
  simp [num,PowerBases.read,Int.ofNat_sub (show 1 ≤ t by omega)]
  grind -verbose

theorem stageSum (ht : 0 < t) (lt : 2*t ≤ b) {s : Strip} (v : s.Valid) :
    num b (s.stage b t)+num b (s.stage b t).reverse =
      2*(t:Int)*(b+1)*b^2*b^s.span + b^2*(s.excess b t-1)+2*t*(b+1)-b := by
  rw [stageNum ht,stage,List.reverse_append,List.reverse_append,revMid ht lt v,
    cat,cat,List.length_append,lenOther,excess]
  simp [num,PowerBases.read,Int.ofNat_sub (show 1 ≤ t by omega),Int.pow_add]
  grind -verbose

theorem entrance (hb : 1 < b) {s : Strip} (v : s.Valid) :
    num b (s.start b) + num b (s.start b).reverse = num b (s.stage b 1) := by
  rw [revStart hb v,beginSum hb,stageNum (by decide : 0 < 1),v.pairs]
  simp
  grind -verbose

theorem interior (ht : 0 < t) (lt : 2*(2*t) ≤ b) {s : Strip} (v : s.Valid) :
    num b (s.stage b t)+num b (s.stage b t).reverse = num b (s.stage b (2*t)) := by
  rw [stageSum ht (by omega) v,grow ht lt,stageNum (by omega),v.pairs]
  simp

theorem departure (ht : 0 < t) (eq : 2*t=b) {s : Strip} (v : s.Valid) :
    num b (s.stage b t)+num b (s.stage b t).reverse =
    num b ((s.advance 1 1).start b) := by
  rw [stageSum ht (by omega) v,finish ht eq v.ok,spanAdvance v.ok,v.pairs,gain]
  subst b
  simp [Int.pow_add]
  grind -verbose

end PowerCuts.Strip
