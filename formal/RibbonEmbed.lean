import RibbonFinite
import CodedLychrel

/-! A literal embedding into one ordinary addition. A single guard
on either end fixes the entering carry without using any zero padding
of the canonical integer. -/
namespace Ribbon.Embed
open Coded
set_option maxHeartbeats 7000000
variable {b m n i : Nat} {X Y : Overlap.Word} {c d : Nat → Bool}
    {w o : Word b} {a f A F : Bool}

def single (x y : Fin b) : Pair b := ⟨[x],[y]⟩
def ok (w o : Word b) (a f : Bool) := w.length=o.length ∧
    mirrorSum w+a.toNat=value o+f.toNat*b^w.length

theorem wrap (l r x y : Fin b) (h : ok w o A F)
    (lo : l.val+r.val+a.toNat=x.val+b*A.toNat)
    (hi : l.val+r.val+F.toNat=y.val+b*f.toNat) :
    ok ((single l r).wrap w) ((single y x).wrap o) a f := by
  obtain ⟨len,e⟩ := h
  have s (v : Fin b) : value [v]=v.val := by simp [value,fromLow]
  constructor
  · simp [single,Pair.wrap,len]
  rw [sum_wrap _ _ rfl,val_wrap _ _ rfl]
  simp only [single,List.reverse_singleton,List.length_singleton,s,Nat.pow_one]
  simp only [Pair.wrap,List.length_append,List.length_singleton,len,Nat.pow_succ,
    Nat.pow_add]
  rw [len] at e
  grind

def flag (hb : 1<b) (a : Bool) : Fin b := ⟨a.toNat,by cases a <;> simp <;> omega⟩
def other (hb : 1<b) (a : Bool) : Fin b := ⟨if a then b-1 else 0,by split <;> omega⟩
def zero (hb : 1<b) : Fin b := ⟨0,by omega⟩
def one (hb : 1<b) : Fin b := ⟨1,hb⟩

theorem sum (hb : 1<b) (a : Bool) :
    (flag hb a).val+(other hb a).val=b*a.toNat := by
  cases a <;> simp [flag,other] <;> omega

theorem core (hb : 1<b) (a f : Bool) :
    ok [flag hb f,other hb f] [flag hb f,flag hb a] a f := by
  have h := sum hb f
  simp only [ok,mirrorSum,value,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,fromLow,List.length_cons,List.length_nil]
  change f.toNat+(other hb f).val=b*f.toNat at h
  simp only [flag]
  grind

theorem splitPair (hb : 1<b) {x y : Fin b}
    (h : Overlap.Column b x.val y.val a f A F)
    (u : a.toNat≤x.val+b*A.toNat) (v : x.val+b*A.toNat≤2*(b-1)+a.toNat) :
    ∃ l r : Fin b, l.val+r.val+a.toNat=x.val+b*A.toNat ∧
      l.val+r.val+F.toNat=y.val+b*f.toNat := by
  let q := x.val+b*A.toNat-a.toNat
  let t := min (b-1) q
  refine ⟨⟨t,by unfold t;omega⟩,⟨q-t,by unfold t q;omega⟩,?_⟩
  unfold Overlap.Column at h
  dsimp [t,q];omega

def slice (dx : Overlap.Digits b X) (i : Nat) : Nat → Word b
  | 0 => []
  | m+1 => ⟨X i,dx i⟩ :: slice dx (i+1) m

theorem size (dx : Overlap.Digits b X) (i m : Nat) : (slice dx i m).length=m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [slice,ih]

def text (hb : 1<b) (dx : Overlap.Digits b X) (dy : Overlap.Digits b Y)
    (c d : Nat → Bool) (i m : Nat) : Word b :=
  slice dy i m ++ [flag hb (d (i+m)),flag hb (c (i+m))] ++ (slice dx i m).reverse

theorem inside (hb : 1<b) (dx : Overlap.Digits b X) (dy : Overlap.Digits b Y)
    (h : Segment b X Y c d n) (le : i+m≤n) :
    ∃ w, ok w (text hb dx dy c d i m) (c i) (d i) := by
  induction m generalizing i with
  | zero =>
    refine ⟨[flag hb (d i),other hb (d i)],?_⟩
    simpa [text,slice] using core hb (c i) (d i)
  | succ m ih =>
    obtain ⟨w,e⟩ := ih (i:=i+1) (by omega)
    obtain ⟨p,u,v⟩ := h i (by omega)
    let x : Fin b := ⟨X i,dx i⟩
    let y : Fin b := ⟨Y i,dy i⟩
    obtain ⟨l,r,s,t⟩ := splitPair hb (x:=x) (y:=y) p u v
    refine ⟨(single l r).wrap w,?_⟩
    have j := wrap l r x y e s t
    simpa only [x,y,text,single,Pair.wrap,slice,List.reverse_cons,List.cons_append,
      List.nil_append,List.append_assoc,show i+1+m=i+(m+1) by omega] using j

/-- Two outer guard pairs and two inner digits. No output overflow
when b≥3, or when the entering low carry is zero. -/
def output (hb : 1<b) (dx : Overlap.Digits b X) (dy : Overlap.Digits b Y)
    (c d : Nat → Bool) (m : Nat) (fit : 1+(c 0).toNat<b) : Word b :=
  [⟨1+(c 0).toNat,fit⟩,flag hb (d 0)] ++
    text hb dx dy c d 0 m ++ [zero hb,one hb]

theorem actual (hb : 1<b) (dx : Overlap.Digits b X) (dy : Overlap.Digits b Y)
    (h : Segment b X Y c d m) (fit : 1+(c 0).toNat<b) :
    ∃ n, 0<n ∧ (digits hb n).length=2*m+6 ∧
      (digits hb (add hb n)).reverse=output hb dx dy c d m fit := by
  obtain ⟨w,e⟩ := inside hb dx dy h (show 0+m≤m by omega)
  have inner := wrap (flag hb (c 0)) (other hb (c 0)) (zero hb) (flag hb (d 0)) e
    (a:=false) (f:=c 0) (by simp [sum,zero]) (by rw [sum];simp [flag,Nat.add_comm])
  let j : Fin b := ⟨1+(c 0).toNat,fit⟩
  let z := (single (one hb) (zero hb)).wrap
    ((single (flag hb (c 0)) (other hb (c 0))).wrap w)
  let out := output hb dx dy c d m fit
  have full : ok z out false false := by
    have e := wrap (one hb) (zero hb) (one hb) j inner (a:=false) (f:=false)
      (by simp [one,zero]) (by simp [one,zero,j])
    simpa [out,output,z,single,j,Pair.wrap] using e
  have hz : 0<lead z := by simp [z,lead,single,Pair.wrap,one]
  have ho : 0<lead out := by simp [out,output,lead];omega
  have len : z.length=2*m+6 := by
    rw [full.1];simp [out,output,text,size];omega
  obtain ⟨t,u⟩ := correct hb z hz
  refine ⟨value z,by omega,by rw [u,List.length_reverse,len],?_⟩
  have eq : add hb (value z)=value out := by
    rw [add,u];simpa [mirrorSum] using full.2
  rw [eq,(correct hb out ho).2,List.reverse_reverse]

theorem realize (hb : 3≤b) {u v : Nat} (hu : 2≤u) (hv : 2≤v)
    (g : 1<Nat.gcd u v) :
    ∃ L H, ∃ dx : Overlap.Digits b L, ∃ dy : Overlap.Digits b H,
      Primitive L u ∧ Primitive H v ∧ ∃ c d : Nat → Bool, ∃ fit : 1+(c 0).toNat<b,
        ∀ m, ∃ n, 0<n ∧ (digits (b:=b) (by omega) n).length=2*m+6 ∧
          (digits (by omega) (add (b:=b) (by omega) n)).reverse=
            output (by omega) dx dy c d m fit := by
  obtain ⟨L,H,dx,dy,x,y,c,d,h⟩ := (characterize hb hu hv).mpr g
  have f : 1+(c 0).toNat<b := by cases c 0 <;> simp <;> omega
  exact ⟨L,H,dx,dy,x,y,c,d,f,fun m =>
    actual (by omega) dx dy (m:=m) (c:=c) (d:=d) (fun i _ => h i) f⟩

#print axioms realize

end Ribbon.Embed
