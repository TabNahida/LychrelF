import DecimalFortySeven

/-! Every splitting of any of the ten given outer sum words joins the
same orbit after two additions, for each fixed central digit string. -/
namespace DecimalDelay.Merge
open Guard.Budget (ten)
open Coded (Word Pair lead value fromLow mirrorSum)
open Ordinary (rev orbit)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def aligned : Word 10 → Word 10 → List Nat
  | a::u, b::v => (a.val + b.val) :: aligned u v
  | _, _ => []

def high : List Nat → Nat
  | [] => 0
  | q::s => q*10^s.length + high s

def low : List Nat → Nat
  | [] => 0
  | q::s => q+10*low s

theorem columns (u v : Word 10) (h : u.length = v.length) :
    (aligned u v).length = u.length ∧
    high (aligned u v) = value u + value v ∧
    low (aligned u v) = fromLow u + fromLow v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      obtain ⟨l,r,s⟩ := ih v h
      have one (x : Fin 10) (w : Word 10) :
          value (x::w) = x.val*10^w.length + value w := by
        rw [show x::w = [x] ++ w by rfl, Coded.value_append]
        simp [value,fromLow]
      simp only [aligned,List.length_cons,high,low,one,l,r,s,fromLow,h,Nat.add_mul]
      grind

def sums (p : Pair 10) := aligned p.l p.r.reverse

theorem first (p : Pair 10) (w : Word 10) (eq : p.l.length=p.r.length)
    (pos : 0<lead p.l) :
    Middle.next 10 (value (p.wrap w)) =
      high (sums p)*10^p.l.length*10^w.length + mirrorSum w*10^p.l.length +
      low (sums p) := by
  have d := (Coded.correct ten _ (Coded.lead_append p.l (w++p.r) pos)).2
  change Coded.digits ten (value (p.wrap w)) = (p.wrap w).reverse at d
  have ⟨_,a,b⟩ := columns p.l p.r.reverse (by simpa using eq)
  rw [Middle.next,Ordinary.reversal ten,d]
  change mirrorSum (p.wrap w) = _
  rw [Coded.sum_wrap p w eq,sums,a,b]
  rw [show fromLow p.l = value p.l.reverse by simp [value],
      show fromLow p.r.reverse = value p.r by rfl]
  omega

def family : List (List Nat) := [
  [15,5,9,2,6,18,18],
  [15,5,9,2,15,18,18],
  [15,5,18,2,6,18,18],
  [15,5,18,2,15,18,18],
  [15,5,18,11,6,18,18],
  [15,5,18,11,15,18,18],
  [15,14,18,2,6,18,18],
  [15,14,18,2,15,18,18],
  [15,14,18,11,6,18,18],
  [15,14,18,11,15,18,18]]

theorem classify (q : List Nat) (h : q ∈ family) :
    ∃ p : Pair 10, p.l.length = 7 ∧ p.r.length = 7 ∧ 0 < lead p.l ∧
      high q = 10*value p.l+8 ∧ low q = 10^7 + value p.r ∧
      high (sums p) = 7251968 ∧ low (sums p) = 19592516 := by
  simp only [family,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨[1,5,5,9,2,7,9],[9,8,6,2,9,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,5,5,9,3,6,9],[9,9,5,2,9,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,5,6,8,2,7,9],[9,8,6,3,8,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,5,6,8,3,6,9],[9,9,5,3,8,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,5,6,9,1,7,9],[9,8,7,2,8,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,5,6,9,2,6,9],[9,9,6,2,8,6,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,6,5,8,2,7,9],[9,8,6,3,9,5,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,6,5,8,3,6,9],[9,9,5,3,9,5,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,6,5,9,1,7,9],[9,8,7,2,9,5,5]⟩,by decide +kernel⟩
  · exact ⟨⟨[1,6,5,9,2,6,9],[9,9,6,2,9,5,5]⟩,by decide +kernel⟩

theorem center (w : Word 10) :
    ∃ z : Word 10, z.length = w.length+1 ∧ value z = 8*10^w.length + mirrorSum w + 1 := by
  apply EndpointGrowth.fixed_width ten
  have a := EndpointGrowth.word_bound ten w
  have b := EndpointGrowth.word_bound ten w.reverse
  rw [List.length_reverse] at b
  rw [Nat.pow_succ,mirrorSum]
  omega

def Fits (p : Pair 10) :=
    p.l.length = 7 ∧ p.r.length = 7 ∧ 0 < lead p.l ∧ sums p ∈ family

theorem meet (w : Word 10) :
    ∃ n, ∀ p, Fits p → ∀ t,
      orbit 10 (value (p.wrap w)) (t+2) = orbit 10 n t := by
  obtain ⟨z,l,b⟩ := center w
  refine ⟨7251968*10^7*10^z.length + mirrorSum z*10^7 + 19592516,?_⟩
  rintro p ⟨a,c,x,h⟩ t
  obtain ⟨u,r,s,y,d,e,f,g⟩ := classify _ h
  have eq : Middle.next 10 (value (p.wrap w)) = value (u.wrap z) := by
    rw [first p w (by omega) x,a,d,e,Coded.val_wrap u z (by omega),r,b,l,Nat.pow_succ]
    grind
  rw [shift,eq,shift,first u z (by omega) y,r,f,g]

end DecimalDelay.Merge
