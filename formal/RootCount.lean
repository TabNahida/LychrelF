import RootStrips
import PowerRoots
import ImagePairs

/-! The exact full inverse tree for every b = 2^(r+2) and every input
width from 23 onward. -/
namespace RootCount
open RootStrips PowerBases Coded ImagePairs Ordinary
variable {b h n r : Nat} {hb : 1 < b}
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Joined (w m : Word b) (qs : List Nat) :=
  w.length = span m qs ∧ mirrorSum w = image m qs

theorem grow {w m : Word b} {qs : List Nat} (endp : Joined w m qs)
    (l c : Fin b) : Joined (wrap l w c) m ((l.val+c.val)::qs) := by
  constructor
  · have := endp.1
    simp only [wrap,List.length_cons,List.length_append,List.length_nil,span] at *
    omega
  · rw [sum,endp.1,endp.2,image]

theorem nested {l s w m : Word b} {qs : List Nat} (len : l.length = s.length)
    (ok : Joined w m qs) :
    Joined (l ++ w ++ s.reverse) m (List.zipWith (· + ·) (l.map Fin.val) (s.map Fin.val) ++ qs) := by
  induction l generalizing s with
  | nil =>
    have := List.eq_nil_of_length_eq_zero len.symm
    simp [this,ok]
  | cons a l ih =>
    cases s with
    | nil => simp at len
    | cons c s =>
      have e := grow (ih (s:=s) (by simpa using len)) a c
      simpa [wrap,List.append_assoc] using e

theorem shell (hb : 1 < b) {l s : List Nat} {w m : Word b} {qs : List Nat}
    (x : allowed b l) (y : allowed b s) (len : l.length = s.length)
    (ok : Joined w m qs) :
    Joined (asWord hb l ++ w ++ (asWord hb s).reverse) m
      (List.zipWith (· + ·) l s ++ qs) := by
  have e := nested (l:=asWord hb l) (s:=asWord hb s) (by simp [asWord,len]) ok
  rw [decode_word hb x, decode_word hb y] at e
  exact e

theorem neutral (hb : 1 < b) {w m : Word b} {qs : List Nat}
    (ok : Joined w m qs) (n : Nat) :
    Joined (List.replicate n (digit hb true) ++ w ++ List.replicate n (digit hb false))
      m (List.replicate n (b-1) ++ qs) := by
  induction n with
  | zero => simpa using ok
  | succ n ih =>
    have e := grow ih (digit hb true) (digit hb false)
    simp only [wrap,show (digit hb true).val = b-1 from rfl,
      show (digit hb false).val = 0 from rfl,Nat.add_zero] at e
    rw [List.replicate_succ,List.replicate_succ' (a:=digit hb false),
      List.replicate_succ,List.cons_append,List.cons_append,List.cons_append]
    simpa only [List.append_assoc] using e

def mid (hb : 1 < b) (e : Bool) : Word b := if e then [] else asWord hb [b-2]
def interior (b : Nat) (e : Bool) : List Nat :=
  if e then [2*b-2,2*b-3] else [2*b-2]

theorem core (hb : 1 < b) (e : Bool) :
    Joined (asWord hb (if e then (d b).z else (a b).z)) (mid hb e) (interior b e) := by
  have empty : Joined (mid hb e) (mid hb e) [] := by simp [Joined,span,image]
  cases e
  · have g := shell hb (l:=[b-1]) (s:=[b-1]) (by simp [allowed]; omega)
      (by simp [allowed]; omega) rfl empty
    simpa [interior,a,mid,asWord,show b-1+(b-1)=2*b-2 by omega] using g
  · have g := shell hb (l:=[b-1,b-1]) (s:=[b-1,b-2]) (by simp [allowed]; omega)
      (by simp [allowed]; omega) rfl empty
    simpa [interior,d,mid,asWord,show b-1+(b-1)=2*b-2 by omega,
      show b-1+(b-2)=2*b-3 by omega] using g

def marker (b h : Nat) := [1,0,2*b-2,2*b-2,h-1,0,b,3*h-1,h-1,h-1]
def profile (b h n : Nat) (e : Bool) :=
  marker b h ++ List.replicate n (b-1) ++ interior b e

theorem matched (hb : 1 < b) (lo : 2 ≤ h) (eq : b = 2*h) (e : Bool) (n : Nat) :
    Joined ((initial b h e).word hb n) (mid hb e) (profile b h n e) := by
  let f := initial b h e
  have k : f.ok b := initial_ok e lo eq
  have u := shell hb (l:=f.x) (s:=f.y.reverse) k.1 (by simpa [allowed] using k.2.2.1)
    (by rw [List.length_reverse,k.2.2.2.2.1]) (neutral hb (core hb e) n)
  have rev : (asWord hb f.y.reverse).reverse = asWord hb f.y := by simp [asWord]
  rw [rev] at u
  have m : List.zipWith (· + ·) f.x f.y.reverse = marker b h := by
    cases e <;> simp [marker,f,initial,extend,a,d] <;> omega
  rw [m] at u
  cases e <;> simpa [profile,f,Frame.word,RunCertificate.word,initial,extend,a,d,
    List.append_assoc] using u
def amount (b h n : Nat) (e : Bool) := (if e then 2 else 1) * (b-1) * h^4 * b^n
def length (n : Nat) (e : Bool) := (if e then 24 else 23) + 2*n

theorem size (hb : 1 < b) (e : Bool) (h n : Nat) :
    span (mid hb e) (profile b h n e) = length n e := by
  cases e <;> simp [span,mid,profile,marker,interior,length,asWord] <;> omega

theorem multi (hb : 1 < b) (qs : List Nat) (n : Nat) :
    count b (List.replicate n (b-1) ++ qs) 0 = b^n * count b qs 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have k : ways b 0 (b-1) = b := by unfold ways start; omega
    rw [List.replicate_succ,List.cons_append,count,k,ih,Nat.pow_succ',Nat.mul_assoc]

theorem total (lo : 2 ≤ h) (eq : b = 2*h) (e : Bool) (n : Nat) :
    count b (profile b h n e) 1 = amount b h n e := by
  have hb : 1 < b := by omega
  have u : ways b 1 1 = 1 := by unfold ways start; omega
  have v : ways b 0 0 = 1 := by unfold ways start; omega
  have w : ways b 0 (2*b-2) = 1 := by unfold ways start; omega
  have x : ways b 0 (2*b-3) = 2 := by unfold ways start; omega
  have y : ways b 0 (h-1) = h := by unfold ways start; omega
  have z : ways b 0 b = b-1 := by unfold ways start; omega
  have high : ways b 0 (3*h-1) = h := by unfold ways start; omega
  rw [profile,List.append_assoc,marker]
  simp only [List.cons_append,List.nil_append,count,u,v,w,y,z,high,multi hb]
  cases e <;> simp [amount,interior,count,w,x] <;> grind

theorem form {f : Frame} (ok : f.ok b) (hb : 1 < b) (n : Nat) :
    digits hb (f.num b n) = (f.word hb n).reverse := by
  have first : 0 < lead (f.word hb n) :=
    lead_append _ _ (lead_append _ _ (lead_append _ _ (lead_append _ _
      (leading_word hb ok.1 ok.2.2.2.1))))
  rw [← PowerBases.evaluate hb ok.1 ok.2.1 ok.2.2.1 n]
  exact (correct hb _ first).2

theorem sumProfile (hb : 1 < b) (lo : 2 ≤ h) (eq : b = 2*h) (e : Bool) (n : Nat) :
    Middle.next b ((initial b h e).num b n) = image (mid hb e) (profile b h n e) := by
  have k := initial_ok e lo eq
  have z := (matched hb lo eq e n).2
  unfold Middle.next
  rw [reversal hb,form k,← z,mirrorSum,PowerBases.evaluate hb k.1 k.2.1 k.2.2.1]

theorem orientation (hb : 1 < b) (lo : 2 ≤ h) (eq : b = 2*h) (e : Bool) (n : Nat) :
    PowerRoots.pattern hb h ((initial b h e).num b n) := by
  have k := initial_ok e lo eq
  have wide := (matched hb lo eq e n).1
  rw [size] at wide
  refine ⟨?_,?_⟩
  · rw [Middle.width,form k,List.length_reverse,wide]
    unfold length
    split <;> omega
  · simp only [Middle.pair,Middle.high,Middle.low,form k,List.reverse_reverse,
      Middle.atPos,← List.getElem?_map]
    have x := decode_word hb k.1
    have y := decode_word hb k.2.2.1
    simp only [Frame.word,RunCertificate.word,List.map_reverse,List.map_append,x,y,
      List.reverse_append]
    cases e <;> simp [initial,extend,a,d] <;> omega
def target (b h n : Nat) (e : Bool) :=
  Middle.next b ((initial b h e).num b n)

theorem forward (hb : 1 < b) {x : Nat} (safe : Lychrel hb x) :
    Lychrel hb (Middle.next b x) := by
  rw [equivalence hb] at *
  refine ⟨(increasing hb safe.1 1).1,?_⟩
  intro t
  have same : orbit b (Middle.next b x) t = orbit b x (t+1) := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (Middle.next b) ih
  rw [same]
  exact safe.2 _

theorem all (hb : 1 < b) (eq : b = 2^(r+2)) (n : Nat) (e : Bool) :
    let h := 2^(r+1)
    let y := target b h n e
    width b y = length n e ∧ Lychrel hb y ∧
    ∃ g : Fin (amount b h n e) → Nat, Function.Injective g ∧
      (∀ i, width b (g i) = length n e ∧ Lychrel hb (g i) ∧
         ∀ x, x + rev b x ≠ g i) ∧
      (∀ x t, orbit b x t = y ↔ (t=0 ∧ x=y) ∨ (t=1 ∧ ∃ i, g i = x)) := by
  let h := 2^(r+1)
  have bh : b = 2*h := by rw [eq,Nat.pow_succ']
  have lo : 2 ≤ h := by
    unfold h
    rw [Nat.pow_succ']
    have := Nat.two_pow_pos r
    omega
  have hi : h < b := by omega
  let u := (initial b h e).num b n
  let y := Middle.next b u
  have good : Lychrel hb u := RootStrips.safe e eq n
  have safe : Lychrel hb y := forward hb good
  have ok : PowerRoots.pattern hb h u := orientation hb lo bh e n
  have base : Middle.width hb u = length n e := by
    unfold u
    rw [Middle.width,form (initial_ok e lo bh),List.length_reverse,
      (matched hb lo bh e n).1,size]
  have wy : width b y = length n e := by
    rw [width_eq hb]
    change Middle.width hb (Middle.next b u) = _
    rw [(Middle.grows hb u good.1).1,(PowerRoots.output hb lo hi ok).1,Nat.add_zero,base]
  have eqv : image (mid hb e) (profile b h n e) = y := (sumProfile hb lo bh e n).symm
  have pos : 0 < amount b h n e := by
    unfold amount
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by split <;> decide) (by omega))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have a := fiber hb (m:=mid hb e) (by cases e <;> simp [mid,asWord])
    (profile b h n e) (by rw [total lo bh]; exact pos)
    (by simp [profile,marker,oddSum]) (by rw [eqv]; exact safe)
  rw [total lo bh,size,eqv] at a
  obtain ⟨g,inj,sound,onto⟩ := a
  refine ⟨wy,safe,g,inj,?_,?_⟩
  · intro i
    obtain ⟨w,reach⟩ := (onto (g i)).mpr ⟨i,rfl⟩
    have f := PowerRoots.forced hb (n:=g i) lo hi ok reach
    exact ⟨w,sound i,PowerRoots.root hb lo hi f.2⟩
  · intro x t
    constructor
    · intro hit
      have := PowerRoots.depth hb (n:=x) (t:=t) lo hi ok hit
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact Or.inl ⟨rfl,hit⟩
      · have w := (PowerRoots.forced hb (n:=x) lo hi ok hit).1.trans base
        exact Or.inr ⟨rfl,(onto x).mp ⟨(width_eq hb _).trans w,hit⟩⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,hg⟩)
      · rfl
      · exact ((onto x).mpr hg).2

theorem every (hb : 1 < b) (eq : b = 2^(r+2)) {D : Nat} (wide : 23 ≤ D) :
    let h := 2^(r+1)
    let N := (if D%2 = 0 then 2 else 1)*(b-1)*h^4*b^((D-23)/2)
    ∃ y, width b y = D ∧ Lychrel hb y ∧
    ∃ g : Fin N → Nat, Function.Injective g ∧
      (∀ i, width b (g i) = D ∧ Lychrel hb (g i) ∧
        ∀ x, x + rev b x ≠ g i) ∧
      (∀ x t, orbit b x t = y ↔ (t=0 ∧ x=y) ∨ (t=1 ∧ ∃ i, g i = x)) := by
  let e := decide (D%2=0)
  have p := all hb eq ((D-23)/2) e
  have len : length ((D-23)/2) e = D := by
    simp only [length,e,decide_eq_true_eq]
    split <;> omega
  dsimp only at p
  rw [len] at p
  refine ⟨target b (2^(r+1)) ((D-23)/2) e,?_⟩
  have countEq : amount b (2^(r+1)) ((D-23)/2) e =
      (if D%2 = 0 then 2 else 1)*(b-1)*(2^(r+1))^4*b^((D-23)/2) := by
    by_cases parity : D%2 = 0 <;> simp [amount,e,parity]
  rw [countEq] at p
  exact p

#print axioms all
#print axioms every
end RootCount
