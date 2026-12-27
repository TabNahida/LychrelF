import RibbonTriples

/-! If one factor alternates between zero and one, align both of its
phases with the same other factor. Fifteen columns force period eight. -/
namespace Ribbon
open Overlap
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
variable {X Y : Word} {u v i k : Nat}

theorem rotating4 (dx : Digits 3 X) (h : Within X rotating) : Period X 4 := by
  have f : ∀ i : Fin 27, rotating.testBit i.val=true → i.val/9+i.val%3=2 := by decide
  have w (i) : X i+X (i+2)=2 := by
    have e : tag X i/9+tag X i%3=2 := f ⟨_,tag_lt dx i⟩ (h i)
    rwa [(decode dx i).1,(decode dx i).2.2] at e
  intro i
  have e : X (i+2)+X (i+4)=2 := w (i+2)
  have := w i
  omega

theorem alternates (dx : Digits 3 X) (h : Within X alternating) :
    ∀ i, X i+X (i+1)=1 := by
  have f : ∀ i : Fin 27, alternating.testBit i.val=true → i.val/9+i.val/3%3=1 := by decide
  intro i
  have e : tag X i/9+tag X i/3%3=1 := f ⟨_,tag_lt dx i⟩ (h i)
  rwa [(decode dx i).1,(decode dx i).2.1] at e

def play (side : Bool) (x d : Nat) (p : State) := if side then next x d p else next d x p

def compareEight (side : Bool) : Nat → State → State → Nat → Bool → Bool
  | 0,_,_,_,ok => ok
  | n+1,p,q,d,ok =>
    [0,1,2].all fun x =>
      match play side 0 x p, play side 1 x q with
      | some a,some b =>
        compareEight side n b a (if n=11 then x else d) (ok && (n != 3 || x==d))
      | _,_ => true

theorem fifteen : ∀ s : Bool, ∀ p q : State, compareEight s 15 p q 0 true=true :=
  by decide +kernel

theorem measured (s : Bool) (dy : Digits 3 Y) {p q : Nat → State}
    (g : ∀ i, play s 0 (Y i) (p i)=some (q (i+1)) ∧
            play s 1 (Y i) (q i)=some (p (i+1))) {d : Nat} {ok : Bool}
    (h : compareEight s k (p i) (q i) d ok=true) :
    ok=true ∧ (4≤k → Y (i+(k-4))=if 12≤k then Y (i+(k-12)) else d) := by
  induction k generalizing i d ok with
  | zero => exact ⟨h,fun e => by omega⟩
  | succ k ih =>
    rw [compareEight] at h
    have mem : Y i∈[0,1,2] := by have := dy i; simp; omega
    have e := List.all_eq_true.mp h _ mem
    rw [(g i).1,(g i).2] at e
    obtain ⟨a,b⟩ := ih (i:=i+1) (d:=if k=11 then Y i else d)
      (ok:=ok && (k != 3 || Y i==d)) e
    simp at a
    refine ⟨a.1,fun l => ?_⟩
    by_cases t : k=3
    · subst k
      simpa using a.2
    have f := b (by omega)
    rw [show i+(k+1-4)=i+1+(k-4) by omega,f]
    by_cases w : k=11
    · simp [w]
    by_cases z : 12≤k
    · rw [ite_eq_left z,ite_eq_left (by omega),show i+1+(k-12)=i+(k+1-12) by omega]
    · rw [ite_eq_right z,ite_eq_right w,ite_eq_right (by omega)]

theorem sameEight (s : Bool) (dx : Digits 3 X) (dy : Digits 3 Y)
    (shape : Within X alternating) (hv : 0<v) (py : Period Y v)
    (h : if s then Free 3 X Y else Free 3 Y X) : Period Y 8 := by
  have aux (j) : ∃ p : Nat → State, ∀ i, play s (X (j+i)) (Y i) (p i)=some (p (i+1)) := by
    cases s with
    | true =>
      change Free 3 X Y at h
      obtain ⟨p,g⟩ := h j 0
      exact ⟨p,fun i => by simpa [play,Shift] using (g i).next⟩
    | false =>
      change Free 3 Y X at h
      obtain ⟨p,g⟩ := h 0 j
      exact ⟨p,fun i => by simpa [play,Shift] using (g i).next⟩
  obtain ⟨p,a⟩ := aux 0
  obtain ⟨q,b⟩ := aux 1
  let l (i) := if X i=0 then p i else q i
  let r (i) := if X i=0 then q i else p i
  have f (i) : play s 0 (Y i) (l i)=some (r (i+1)) ∧
            play s 1 (Y i) (r i)=some (l (i+1)) := by
    have c := alternates dx shape i
    rcases show (X i=0 ∧ X (i+1)=1) ∨ (X i=1 ∧ X (i+1)=0) by omega with ⟨e,d⟩|⟨e,d⟩
    · simpa [l,r,e,d,show 1+i=i+1 by omega] using And.intro (a i) (b i)
    · simpa [l,r,e,d,show 1+i=i+1 by omega] using And.intro (b i) (a i)
  intro i
  have t : Y (i+v+v+v+8)=Y (i+v+v+v) := by
    have t := (measured s dy f (i:=i+v+v+v-3) (fifteen s _ _)).2 (by decide)
    simpa only [ite_eq_left (show 12≤15 by decide),
        show (i+v+v+v-3)+(15-4)=i+v+v+v+8 by omega,
        show (i+v+v+v-3)+(15-12)=i+v+v+v by omega] using t
  rwa [show i+v+v+v+8=i+8+v+v+v by omega,py,py,py,py,py,py] at t

theorem simpleCases (hu : 0<u) (hv : 0<v) (cop : Nat.Coprime u v)
    (px : Period X u) (py : Period Y v) (dx : Digits 3 X) (dy : Digits 3 Y)
    (nx : ¬FlatWord X) (ny : ¬FlatWord Y) (h : Free 3 X Y)
    (patterns : Patterns X Y) :
    (Within X pul ∧ Within Y pul) ∨ (Within X revPul ∧ Within Y revPul) := by
  have eight {W} (d : Digits 3 W) (a : Within W alternating) : Period W 8 := by
    have e (i) : W (i+2)=W i := by
      have l : W (i+1)+W (i+2)=1 := alternates d a (i+1)
      have := alternates d a i
      omega
    exact double4 fun i => (e (i+2)).trans (e i)
  rcases patterns with a|a|⟨a,b⟩|t
  · exact (even_both hu hv cop px py nx ny (eight dx a) (sameEight true dx dy a hv py h)).elim
  · exact (even_both hu hv cop px py nx ny (sameEight false dy dx a hu px h) (eight dy a)).elim
  · exact (even_both hu hv cop px py nx ny (double4 (rotating4 dx a)) (double4 (rotating4 dy b))).elim
  · exact t

end Ribbon
