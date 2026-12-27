import TenfoldWords

/-! On a symmetric list, each packet aligns with the reverse of a
packet of the same length. Work with integer values so carries
between consecutive packets need no special treatment. -/
namespace Tenfold
open PowerCuts PowerCuts.Strip PowerBases Ordinary
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {s : Strip} {a b c d : List Nat} {m : Nat}

theorem lengths (matchLen : a.length+b.length=c.length+d.length) (s : Strip) :
    (word a b s).length=(word c d s).length := by
  induction s <;> simp only [word,packet,List.length_append] at * <;> omega

theorem addPackets (matchLen : a.length+b.length=c.length+d.length)
    (each : ∀ k, num 10 (packet a b k)+num 10 (packet b.reverse a.reverse k) =
      m*num 10 (packet c d k)) (s : Strip) :
    num 10 (word a b s)+num 10 (word b.reverse a.reverse s)=m*num 10 (word c d s) := by
  induction s with
  | tip g => exact each g
  | add g h s ih =>
    have f := lengths (a:=b.reverse) (b:=a.reverse) (c:=c) (d:=d) (by simp; omega) s
    simp only [word,cat,zeroValue,f,lengths matchLen s]
    have step := each g
    grind -verbose

theorem legal (va : allowed 10 a) (vb : allowed 10 b) (s : Strip) :
    allowed 10 (word a b s) := by
  induction s <;> simp_all [word,packet,joint,validRun ten,validBlank ten]

theorem stage (matchLen : a.length+b.length=c.length+d.length)
    (each : ∀ k, num 10 (packet a b k)+num 10 (packet b.reverse a.reverse k) =
      m*num 10 (packet c d k)) (va : allowed 10 a) (vb : allowed 10 b)
    (top : 0 < a.head?.getD 0) (sym : s.flip=s) :
    orbit 10 (PowerBases.read 10 (word a b s)) 1=m*PowerBases.read 10 (word c d s) := by
  have lead (x : List Nat) : 0 < (a++x).head?.getD 0 := by
    cases a with
    | nil => simp at top
    | cons => exact top
  have first : 0 < (word a b s).head?.getD 0 := by
    cases s <;> simp only [word,packet,List.append_assoc] <;> apply lead
  have r := (canonical ten (legal va vb _) first).2.2.2
  have h := reverse a b s
  rw [sym] at h
  rw [orbit,orbit,r,← h]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,Int.natCast_mul]
  exact addPackets matchLen each s

def U := [5,7,2,9,7,3,4]
def V := [4,2,7,0,2,6,5]

namespace Mode

local macro "packets" : tactic =>
  `(tactic| (intro k
             simp only [packet,cat,maxValue ten,RadixShift.size]
             simp [H,L,U,V,num,PowerBases.read]
             grind -verbose))

theorem advance1 (sym : s.flip=s) : orbit 10 (once.seed s) 1=10*once.seed s := by
  exact stage (a:=once.H) (b:=once.L) (c:=once.H) (d:=once.L) (m:=10)
    rfl (by packets) (by simp [H,allowed]) (by simp [L,allowed]) (by decide) sym

theorem intermediate (sym : s.flip=s) :
    orbit 10 (Mode.twice.seed s) 1=PowerBases.read 10 (word U V s) := by
  have h := stage (a:=Mode.twice.H) (b:=Mode.twice.L) (c:=U) (d:=V) (m:=1)
    rfl (by packets) (by simp [H,allowed]) (by simp [L,allowed]) (by decide) sym
  rw [Nat.one_mul] at h
  exact h

theorem advance2 (sym : s.flip=s) : orbit 10 (Mode.twice.seed s) 2=10*Mode.twice.seed s := by
  rw [orbit,intermediate sym]
  exact stage (a:=U) (b:=V) (c:=Mode.twice.H) (d:=Mode.twice.L) (m:=10)
    rfl (by packets) (by simp [U,allowed]) (by simp [V,allowed]) (by decide) sym

theorem data (p : Mode) (s : Strip) : 0<p.seed s ∧ width 10 (p.seed s)=(p.input s).length ∧
    (Coded.digits ten (p.seed s)).reverse.map Fin.val=p.input s := by
  have v := legal (a:=p.H) (b:=p.L) (by cases p <;> simp [H,allowed])
    (by cases p <;> simp [L,allowed]) s
  have lead : 0 < (p.input s).head?.getD 0 := by cases p <;> cases s <;> exact Nat.zero_lt_one
  obtain ⟨a,b,c,_⟩ := canonical ten v lead
  exact ⟨a,b,c⟩

theorem fromDigits {p : Mode} {x : Nat}
    (e : (Coded.digits ten x).reverse.map Fin.val=p.input s) : x=p.seed s := by
  have same := e.trans (data p s).2.2.symm
  have f (u : Coded.Word 10) : asWord ten (u.map Fin.val)=u := by
    induction u with
    | nil => rfl
    | cons a u ih => simp only [asWord,List.map_cons,Nat.mod_eq_of_lt a.isLt] at *; rw [ih]
  have z := congrArg (asWord ten) same
  rw [f,f,List.reverse_inj] at z
  have q := (EndpointGrowth.standard_form ten x).1
  rw [z] at q
  exact q.symm.trans (EndpointGrowth.standard_form ten _).1

theorem inject (p : Mode) {s t : Strip} (e : p.seed s=p.seed t) : s=t := by
  have d := (data p s).2.2
  rw [e,(data p t).2.2] at d
  exact unique d.symm

theorem classify {x : Nat} (pos : 0 < x) (j : Nat) : orbit 10 x j=10*x ↔
    ∃ (p : Mode) (s : Strip), j=p.r+1 ∧ s.flip=s ∧ p.seed s=x := by
  constructor
  · intro hit
    cases j with
    | zero =>
      change x=10*x at hit
      omega
    | succ j =>
      have z := Shift.schedule ten pos hit
      rcases exclude z with rfl|rfl
      · obtain ⟨s,h,e⟩ := necessary (p:=once) z
        exact ⟨once,s,rfl,h,(fromDigits e).symm⟩
      · obtain ⟨s,h,e⟩ := necessary (p:=Mode.twice) z
        exact ⟨Mode.twice,s,rfl,h,(fromDigits e).symm⟩
  · rintro ⟨p,s,rfl,h,rfl⟩
    cases p
    · exact advance1 h
    · exact advance2 h

#print axioms classify
end Mode
end Tenfold
