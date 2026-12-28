import DecimalCut

/-!
Evaluate the same seven additions for any positive number of copies of
one block. Both carries are unchanged across a copy. When the length
increases, move a high digit across each copy as well.
-/
namespace DecimalGap
open Guard.Budget (ten)
open Middle (next upper lower high low)
open DecimalDelay
set_option maxHeartbeats 2000000

def copies (w : List Nat) : Nat → List Nat
  | 0 => []
  | m+1 => w ++ copies w m

theorem copies_len (w : List Nat) (m : Nat) : (copies w m).length = m*w.length := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

structure Frame where
  lead : Nat
  tile : List Nat
  rest : List Nat
  deriving DecidableEq

def write (f : Frame) (m : Nat) :=
  f.lead :: (copies f.tile m ++ f.rest)

def fit (f : Frame) : Prop := f.tile.length = 10 ∧ f.rest.length = 7

instance (f : Frame) : Decidable (fit f) := by unfold fit; infer_instance

def size (m : Nat) := 10*m+8

theorem write_len {f : Frame} (ok : fit f) (m : Nat) : (write f m).length = size m := by
  rw [write,List.length_cons,List.length_append,copies_len,ok.1,ok.2,size]
  omega

theorem inject {f r : Frame} (a : fit f) (b : fit r) {m : Nat} (more : 0 < m)
    (eq : write f m = write r m) : f = r := by
  obtain ⟨h,e⟩ := List.cons.inj eq
  have c : f.tile.length = r.tile.length := a.1.trans b.1.symm
  obtain ⟨p,t⟩ := List.append_inj e (by rw [copies_len,copies_len,c])
  obtain _|m := m
  · omega
  have v := List.append_inj_left (by rw [copies,copies] at p; exact p :
    f.tile ++ copies f.tile m = r.tile ++ copies r.tile m) c
  cases f; cases r
  simp_all only

def combine (f r : Frame) : Frame :=
  ⟨f.lead+r.lead,List.zipWith (·+·) f.tile r.tile,List.zipWith (·+·) f.rest r.rest⟩

theorem write_zip {f r : Frame} (a : fit f) (b : fit r) (m : Nat) :
    List.zipWith (·+·) (write f m) (write r m) = write (combine f r) m := by
  have d := a.1.trans b.1.symm
  have h : List.zipWith (·+·) (copies f.tile m) (copies r.tile m) =
      copies (List.zipWith (·+·) f.tile r.tile) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [copies,copies,List.zipWith_append d,ih,copies]
  rw [write,write,List.zipWith_cons_cons,
      List.zipWith_append (by rw [copies_len,copies_len,d]),h]
  rfl

theorem add_append (u v : List Nat) (c b : Nat) :
    add (u++v) c b =
      let t := add v (add u c 0).bottom b
      let p := add u c t.top
      ⟨p.top,t.bottom,p.units++t.units,p.heads++t.heads⟩ := by
  induction u generalizing c with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,add,ih]

theorem add_zero (w : List Nat) (c b : Nat) : (add w c b).bottom = (add w c 0).bottom := by
  induction w generalizing c with
  | nil => rfl
  | cons a as ih => simp only [add,ih]

theorem repeated {u v : List Nat} {c b p d : Nat} {a s z r : List Nat}
    (tile : add u c p = ⟨p,c,a,s⟩) (tail : add v c b = ⟨p,d,z,r⟩) (m : Nat) :
    add (copies u m ++ v) c b = ⟨p,d,copies a m++z,copies s m++r⟩ := by
  have k : (add u c 0).bottom = c := by rw [←add_zero u c p,tile]
  induction m with
  | zero => exact tail
  | succ m ih => simp only [copies,List.append_assoc,add_append u _ c b,k,ih,tile]

theorem slide {u v x y s : List Nat} (h : u++v=x++u) (l : u++s=y) (m : Nat) :
    u ++ (copies v m ++ s) = copies x m ++ y := by
  induction m with
  | zero => exact l
  | succ m ih =>
    rw [copies,List.append_assoc,←List.append_assoc,h,List.append_assoc,ih,copies,List.append_assoc]

structure Shot where
  inner : Nat
  bottom : Nat
  grow : Nat
  extra : Nat
  units : Frame
  heads : Frame
  topTile : List Nat
  topRest : List Nat

def spill (g h : Nat) : List Nat := if g = 1 then [h] else []

def compute (f : Frame) (b : Nat) : Shot :=
  let c := f.lead/10
  let s := add f.rest c b
  let t := add f.tile c s.top
  let g := (f.lead+s.top)/10
  let d := (f.lead+s.top)%10
  let v := spill g d
  ⟨s.top, s.bottom, g, s.heads.getLast?.getD 0,
    ⟨f.lead%10,t.units,s.units⟩,
    ⟨if g = 1 then 1 else d, (v++t.heads).take 10, (v++s.heads).take 7⟩,
    t.heads, s.heads⟩

deriving instance DecidableEq for DecimalDelay.Columns

def works (f : Frame) (b : Nat) (z : Shot) : Prop :=
  fit f ∧ fit z.units ∧ fit z.heads ∧
  add f.tile (f.lead/10) z.inner = ⟨z.inner,f.lead/10,z.units.tile,z.topTile⟩ ∧
  add f.rest (f.lead/10) b = ⟨z.inner,z.bottom,z.units.rest,z.topRest⟩ ∧
  z.units.lead = f.lead%10 ∧
  z.grow = (f.lead+z.inner)/10 ∧
  z.heads.lead = (if z.grow = 1 then 1 else (f.lead+z.inner)%10) ∧
  spill z.grow ((f.lead+z.inner)%10) ++ z.topTile =
    z.heads.tile ++ spill z.grow ((f.lead+z.inner)%10) ∧
  spill z.grow ((f.lead+z.inner)%10) ++ z.topRest =
    z.heads.rest ++ spill z.grow z.extra

instance (f : Frame) (b : Nat) (z : Shot) : Decidable (works f b z) := by
  unfold works; infer_instance

theorem arithmetic {f : Frame} {b : Nat} {z : Shot} (ok : works f b z) (m : Nat) :
    let r := add (write f m) 0 b
    r.top = z.grow ∧ r.bottom = z.bottom ∧ r.units = write z.units m ∧
      r.full = write z.heads m ++ spill z.grow z.extra := by
  obtain ⟨_,_,_,t,s,u,g,a,h,l⟩ := ok
  have mv := slide h l m
  simp only [write,add,Nat.add_zero,repeated t s,Columns.full]
  refine ⟨g.symm,trivial,by rw [u],?_⟩
  rw [←g,a]
  by_cases e : z.grow = 1 <;> simp only [spill,e,↓reduceIte,
    List.nil_append, List.cons_append, List.append_assoc, List.append_nil] at mv ⊢ <;> rw [mv]

def Shot.key (z : Shot) (b : Nat) := code z.grow b z.bottom z.extra
def Shot.dest (z : Shot) := combine z.units z.heads

theorem move {f : Frame} {b m : Nat} {z : Shot}
    (ok : works f b z) (more : 0 < m) :
    out (write f m) b = write z.dest m ∧
    (different (write f m) b = true ↔ z.units ≠ z.heads) := by
  obtain ⟨_,_,u,h⟩ := arithmetic ok m
  have a := ok.2.1
  have c := ok.2.2.1
  have len := (write_len ok.1 m).trans (write_len c m).symm
  simp only [out,different,u,h,len,List.take_left,Shot.dest,
             write_zip a c, bne_iff_ne]
  exact ⟨trivial,mt (congrArg (fun v => write v m)),mt (inject a c more)⟩

theorem tag_eq {f : Frame} {x b m : Nat} {z : Shot} (ok : works f b z) (p : 0 < x)
    (q : seen x (size m) = write f m) (e : upper ten x (size m) = b) :
    tag x (size m) = z.key b := by
  obtain ⟨g,c,_,h⟩ := arithmetic ok m
  rw [←q,←e] at g c h
  have col := columns p 0 (size m)
  rw [Nat.zero_add,show lower ten x 0 = 0 by rfl] at col
  rw [full p] at h
  simp only [seen,col] at g c
  rw [tag, Shot.key,g,c,e,code,code]
  split
  · next r =>
      rw [g,r,extend,Nat.zero_add,spill,ite_eq_left rfl] at h
      have atEnd := congrArg (fun l => l.getLast?) h
      simp only [List.getLast?_concat, Option.some.injEq] at atEnd
      rw [atEnd]
  · rfl

end DecimalGap
