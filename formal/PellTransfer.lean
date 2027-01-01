import PellPack

/-! The new starts join the corresponding zero-padded input exactly
at time three. No width bound is needed for this merger. -/
namespace PellPack
open PellMiddle
open PellFront (T)
open PellCollar (path frame inside)
open Coded (value mirrorSum lead)
open Ordinary (rev orbit)
open DecimalDelay.Padded196 (start)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {g m : Nat} {w v : W}

private theorem middle {u y z : W} {j k : D}
    (hk : k.val=j.val+1)
    (h : u.length=2*(g+1)+y.length) (l : y.length=z.length+1)
    (p : mirrorSum y=(scale z+value z)*10+j.val)
    (q : mirrorSum u+1=scale u+(value z*10+k.val)*10^(g+1)) :
    T (row (nest (g+1) y)) ≠ rev 10 (T (row (nest (g+1) y))) ∧
    T (row u) ≠ rev 10 (T (row u)) ∧
    T (T (row (nest (g+1) y))) = T (T (row u)) := by
  let a := nest g (pad 1 j z)
  let b := nest g (pad 0 k z)
  have size : a.length=b.length := by simp [a,b,nest_len]
  have eq : mirrorSum a=mirrorSum b := by
    simp only [a,b,nest_sum,both,hk]
    have e : (1 : D).val+j.val=(0 : D).val+(j.val+1) := by simp [Nat.add_comm]
    rw [e]
  have s : scale (nest (g+1) y)=scale a*10 := by
    unfold scale a
    rw [nest_len,nest_len,PellMiddle.length,l,← Nat.pow_succ]
    congr 1
    omega
  have t : scale u=scale b*10 := by
    unfold scale
    rw [h,← size,← nest_len (g+1) y]
    exact s
  have e : T (row (nest (g+1) y))=left a := by
    rw [second,s,nest_sum,p,Nat.pow_succ,left]
    unfold a
    rw [nest_val,val]
    simp
    grind
  have f : T (row u)=right b := by
    rw [second,right]
    have bv : value b=(value z*10+k.val)*10^g := by simp [b,nest_val,val]
    rw [bv]
    rw [Nat.pow_succ] at q
    grind
  rw [e,f]
  exact match_sum size eq

def meets (x y : Nat) :=
  (∀ i, i < 3 → orbit 10 x i ≠ rev 10 (orbit 10 x i) ∧
                 orbit 10 y i ≠ rev 10 (orbit 10 y i)) ∧
  (∀ i, 3 ≤ i → orbit 10 x i = orbit 10 y i)

theorem merge (len : w.length=2*(g+1)+m+6) (e : frame PellSlot.ready (g+1) w) :
    ∃ v : W, v.length=m ∧ PellSlot.ready v ∧ meets (value w) (start (g+1) v) := by
  obtain ⟨s,_,r⟩ := PellRows.size e.1
  have cut := PellCut.actual (show PellFront.W (value w)=2*3+(2*(g+1)+m) by omega)
  rw [(Coded.correct ten w e.1).2,List.reverse_reverse] at cut
  obtain ⟨_,h,b⟩ := cut
  obtain ⟨q,f⟩ := (PellRows.fits [7,18,7] (path PellSlot.ready 0 0 (g+1)) w
      (by simp; omega)).mp e.2
  have a : DecimalDelay.seen (value w) 3=[7,18,7] := by rw [DecimalDelay.seen,r]; exact q
  obtain ⟨v,sz,hv,p⟩ := select h f
  refine ⟨v,sz,hv,?_⟩
  obtain ⟨y,z,j,l,c,d,smallJ,hy⟩ := hv
  let k : D := ⟨j.val+1,smallJ⟩
  have base (u : W) (_ : u.length=m) (eq : u=v) : inside (value z*10+k.val) 0 0 0 u := by
    subst u
    refine ⟨y,l,by simp [c],?_⟩
    have zz : scale y=scale z*10 := by simp [scale,l,d,Nat.pow_succ]
    rw [hy,zz]
    unfold k
    simp
    omega
  obtain ⟨u,t,k1,k2⟩ := PellCollar.realize_path base h p
  have sc : scale u=scale (PellCut.center 3 w) := by rw [scale,t]; rfl
  rw [a] at b
  change T (value w) = (887*scale (PellCut.center 3 w)+
      mirrorSum (PellCut.center 3 w))*1000+887 at b
  simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add] at k1
  rw [k1,← sc] at b
  change T (value w)=row u at b
  have eq := first (g+1) v y l c
  obtain ⟨l0,r0,z0⟩ := middle (u:=u) (y:=y) (z:=z) (k:=k) (j:=j) (g:=g+0)
    rfl (by omega) (by omega) hy k2
  have early {x : Nat} {w : W} (e : T x=row w) : x ≠ rev 10 x ∧ T x ≠ rev 10 (T x) := by
    have odd := second w
    constructor
    · intro h
      unfold row T Middle.next at e
      omega
    · intro h
      rw [← e] at odd
      change T x + rev 10 (T x) = _ at odd
      omega
  obtain ⟨x1,x2⟩ := early b
  obtain ⟨y1,y2⟩ := early eq
  constructor
  · intro i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact ⟨x1,y1⟩
    · exact ⟨x2,y2⟩
    · change T (T (value w)) ≠ rev 10 (T (T (value w))) ∧
          T (T (start (g+1) v)) ≠ rev 10 (T (T (start (g+1) v)))
      rw [b,eq]
      exact ⟨r0,l0⟩
  · intro i hi
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
    have three : orbit 10 (value w) 3=orbit 10 (start (g+1) v) 3 := by
      change T (T (T (value w)))=T (T (T (start (g+1) v)))
      rw [b,eq,z0]
    rw [PellOrbit.offset,PellOrbit.offset (start (g+1) v),three]

end PellPack
