import BinaryFamilies

/-!
The number of binary parents at one width is a power of two.  We use
injections throughout, so the upper bound applies also to subsets.
-/
namespace BinaryPeak
open Coded Ordinary ImagePairs BinaryOverlap TwoWidths
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def manyAt (d y n : Nat) : Prop :=
  ∃ f : Fin n → Nat, Function.Injective f ∧
    ∀ i, width 2 (f i) = d ∧ f i + rev 2 (f i) = y

theorem pigeon {m n : Nat} (f : Fin m → Fin n) (inj : Function.Injective f) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    have h := (f 0).isLt
    let v (i : Fin m) := (f i.succ).val
    have miss (i : Fin m) : v i ≠ (f 0).val := by
      intro e
      have bad := inj (show f i.succ = f 0 from Fin.ext e)
      exact (Fin.succ_ne_zero i) bad
    let g (i : Fin m) : Fin (n-1) :=
      ⟨if v i < (f 0).val then v i else v i-1,by
        have hi : v i < n := (f i.succ).isLt
        have neq := miss i
        split <;> omega⟩
    have mono : Function.Injective g := by
      intro i j eq
      have same := congrArg Fin.val eq
      have a := miss i
      have b := miss j
      have ok : v i = v j := by
        simp only [g] at same
        split at same <;> split at same <;> omega
      exact Fin.succ_inj.mp (inj (Fin.ext ok))
    have := ih g mono
    omega

def dropBit (f q : Nat) : Nat := if f = 0 ∧ q = 1 then 0 else 1

def loss : List Nat → Nat → Nat
  | [], _ => 0
  | q::qs, f => dropBit f q + loss qs 0

theorem info {q f : Nat} {qs : List Nat} (c : 0 < count 2 (q::qs) f) :
    f ≤ q ∧ q ≤ 2 ∧ 0 < count 2 qs 0 := by
  rw [count] at c
  have a : 0 < ways 2 f q := Nat.pos_of_mul_pos_right c
  have r : 0 < count 2 qs 0 := Nat.pos_of_mul_pos_left c
  unfold ways ImagePairs.start at a
  omega

theorem powers {qs : List Nat} {f : Nat} (c : 0 < count 2 qs f) :
    count 2 qs f * 2^loss qs f = 2^qs.length := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    have z := ih (info c).2.2
    have p : 0 < ways 2 f q := Nat.pos_of_mul_pos_right (b:=count 2 qs 0) c
    have a : ways 2 f q * 2^dropBit f q = 2 := by
      unfold ways ImagePairs.start at p ⊢
      unfold dropBit
      split <;> simp <;> omega
    rw [count,loss,Nat.pow_add,List.length_cons,Nat.pow_succ]
    refine Eq.trans (b := (count 2 qs 0 * 2^loss qs 0) * (ways 2 f q * 2^dropBit f q)) ?_ ?_
    · ac_rfl
    · rw [z,a]

theorem profile {n f : Nat} (w : Word 2) (size : w.length = n)
    (first : f ≤ lead w) :
    ∃ (m : Word 2) (qs : List Nat), m.length ≤ 1 ∧ span m qs = n ∧
       image m qs = mirrorSum w ∧ 0 < count 2 qs f := by
  match n with
  | 0 | 1 => exact ⟨w,[],by omega,by simp [span,size],rfl,by simp [count]⟩
  | n+2 =>
    obtain ⟨a,c,u,rfl,len⟩ := peel size
    obtain ⟨m,qs,short,l,v,k⟩ := profile (f:=0) u len (by omega)
    have hi : f ≤ a.val := first
    have pos : 0 < ways 2 f (a.val+c.val) := by
      unfold ways ImagePairs.start
      omega
    refine ⟨m,(a.val+c.val)::qs,short,by rw [spanCons,l],?_,Nat.mul_pos pos k⟩
    rw [image,ImagePairs.sum,v,l,len]

theorem represents {m : Word 2} {qs : List Nat} {d y n : Nat}
    (wide : 2 ≤ d) (short : m.length ≤ 1) (length : span m qs = d)
    (valueEq : image m qs = y) (pos : 0 < count 2 qs 1)
    (many : manyAt d y n) : n ≤ count 2 qs 1 := by
  obtain ⟨f,injective,proof⟩ := many
  have edge : qs = [] → 1 = 0 := by
    rintro rfl
    simp [span] at length
    omega
  obtain ⟨g,_,_,onto⟩ := enumerate hb m short qs 1 pos edge
  have cover (i : Fin n) : ∃ j, value (g j) = f i := by
    obtain ⟨len,hit⟩ := proof i
    have gt : 0 < f i := by
      apply Middle.positive hb
      rw [width_eq hb] at len
      unfold Middle.width
      omega
    have r := EndpointGrowth.standard_form hb (f i)
    have x : value (digits hb (f i)).reverse = f i := by
      rw [value,List.reverse_reverse,r.1]
    rw [width_eq hb] at len
    have h : Fits m qs 1 (digits hb (f i)).reverse := by
      refine ⟨by rw [List.length_reverse,len,length],r.2 gt,?_⟩
      rw [mirrorSum,x,List.reverse_reverse,← reversal hb,hit,valueEq]
    obtain ⟨j,e⟩ := onto _ h
    exact ⟨j,(congrArg value e).trans x⟩
  apply pigeon (fun i => Classical.choose (cover i))
  intro i j eq
  apply injective
  dsimp only at eq
  rw [← Classical.choose_spec (cover i),← Classical.choose_spec (cover j),eq]

theorem describe {d y n : Nat} (wide : 2 ≤ d) (pos : 0 < n) (many : manyAt d y n) :
    ∃ (m : Word 2) (qs : List Nat), m.length ≤ 1 ∧ span m qs = d ∧
      image m qs = y ∧ 0 < count 2 qs 1 ∧ n ≤ count 2 qs 1 := by
  have ex := many
  obtain ⟨f,_,ok⟩ := ex
  let x := f ⟨0,pos⟩
  have dx : width 2 x = d := (ok _).1
  have tx : x + rev 2 x = y := (ok _).2
  rw [width_eq hb] at dx
  have px := Middle.positive hb (show 0 < Middle.width hb x by unfold Middle.width; omega)
  have r := EndpointGrowth.standard_form hb x
  obtain ⟨m,qs,s,h,e,k⟩ := profile (f:=1) (n:=d) (digits hb x).reverse
    (by rw [List.length_reverse,dx]) (r.2 px)
  rw [mirrorSum,value,List.reverse_reverse,r.1,← reversal hb,tx] at e
  exact ⟨m,qs,s,h,e,k,represents wide s h e k many⟩

theorem smallImage {m : Word 2} {qs : List Nat} {f : Nat}
    (s : m.length ≤ 1) (p : 0 < count 2 qs f) :
    image m qs + 2 ≤ 2*2^span m qs := by
  induction qs generalizing f with
  | nil =>
    match m with
    | [] => decide
    | [a] =>
      simp [image,span,mirrorSum,value,fromLow]
      omega
    | a::c::t => simp at s
  | cons q qs ih =>
    obtain ⟨_,lim,k⟩ := info p
    have prev := ih k
    rw [spanCons,image,layer,Nat.pow_add]
    have := Nat.mul_le_mul_right (2^span m qs) lim
    omega

#print axioms describe
end BinaryPeak
