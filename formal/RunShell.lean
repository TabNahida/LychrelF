import RunCertificate

/-!
Two radial loops. The outer loop is freely repeatable, while each
return adds copies of the inner one. All slices use their prescribed
width, including leading and trailing zeros.
-/
namespace RunShell
open Coded RunCertificate Ordinary
set_option maxHeartbeats 1500000
variable {b : Nat}

structure Slice where
  len : Nat
  val : Nat
  back : Nat

def Slice.sound (x : Slice) (b : Nat) :=
  ∃ w : Word b, w.length = x.len ∧ value w = x.val ∧ value w.reverse = x.back

structure PairBlock where
  w : Nat
  depth : Nat
  x : Nat
  y : Nat

def PairBlock.ok (p : PairBlock) (b : Nat) :=
  p.w ≤ 2^p.depth ∧ p.x < b^p.w ∧ p.y < b^p.w

instance (p : PairBlock) (b : Nat) : Decidable (p.ok b) := by
  unfold PairBlock.ok
  infer_instance

def PairBlock.rx (p : PairBlock) (b : Nat) := fixedReverse b p.depth p.w p.x
def PairBlock.ry (p : PairBlock) (b : Nat) := fixedReverse b p.depth p.w p.y
def PairBlock.center (p : PairBlock) (b : Nat) : Slice := ⟨p.w,p.x,p.rx b⟩

def PairBlock.wrap (p : PairBlock) (b : Nat) (v : Slice) : Slice :=
  ⟨p.w+v.len+p.w, (p.x*b^v.len+v.val)*b^p.w+p.y, (p.ry b*b^v.len+v.back)*b^p.w+p.rx b⟩

def PairBlock.copies (p : PairBlock) (b : Nat) (v : Slice) : Nat → Slice
  | 0 => v
  | n+1 => p.wrap b (p.copies b v n)

variable {p q : PairBlock} {x y : Slice}

theorem center_ok (hb : 1 < b) (h : p.ok b) : (p.center b).sound b := by
  obtain ⟨a,len,eq⟩ := EndpointGrowth.fixed_width hb p.w p.x h.2.1
  have e := fixed_correct hb h.1 a len
  rw [eq] at e
  exact ⟨a,len,eq,e.symm⟩

theorem wrap_ok (hb : 1 < b) (h : p.ok b) (s : x.sound b) : (p.wrap b x).sound b := by
  obtain ⟨a,la,va⟩ := EndpointGrowth.fixed_width hb p.w p.x h.2.1
  obtain ⟨d,ld,vd⟩ := EndpointGrowth.fixed_width hb p.w p.y h.2.2
  obtain ⟨u,lu,vu,ru⟩ := s
  have ra := fixed_correct hb h.1 a la
  have rd := fixed_correct hb h.1 d ld
  rw [va] at ra
  rw [vd] at rd
  refine ⟨(a ++ u) ++ d, ?_, ?_, ?_⟩
  · simp [PairBlock.wrap,la,lu,ld,Nat.add_assoc]
  · rw [value_append,value_append,ld,lu,va,vd,vu]; rfl
  · rw [List.reverse_append,List.reverse_append,← List.append_assoc,value_append,value_append,
      List.length_reverse,List.length_reverse,la,lu,ru,← ra,← rd]
    rfl

theorem copies_ok (hb : 1 < b) (h : p.ok b) (s : x.sound b) (n : Nat) :
    (p.copies b x n).sound b := by
  induction n with
  | zero => exact s
  | succ n ih => exact wrap_ok hb h ih

def PairBlock.outer (p : PairBlock) (b : Nat) :=
  0 < p.w ∧ b^(p.w-1) ≤ p.x ∧ p.x ≠ p.ry b

instance (p : PairBlock) (b : Nat) : Decidable (p.outer b) := by
  unfold PairBlock.outer
  infer_instance

theorem outside (hb : 1 < b) (h : p.ok b) (front : p.outer b) (s : x.sound b) :
    let n := (p.wrap b x).val
    0 < n ∧ (digits hb n).length = (p.wrap b x).len ∧
      digits hb n ≠ (digits hb n).reverse ∧ value (digits hb n) = (p.wrap b x).back := by
  obtain ⟨a,la,va⟩ := EndpointGrowth.fixed_width hb p.w p.x h.2.1
  obtain ⟨d,ld,vd⟩ := EndpointGrowth.fixed_width hb p.w p.y h.2.2
  obtain ⟨u,lu,vu,ru⟩ := s
  have ra := fixed_correct hb h.1 a la
  have rd := fixed_correct hb h.1 d ld
  rw [va] at ra
  rw [vd] at rd
  have first : 0 < lead a := leading hb _ (by rw [la]; exact front.1)
    (by rw [la,va]; exact front.2.1)
  have good := correct hb ((a ++ u) ++ d) (lead_append _ _ (lead_append _ _ first))
  have v : value ((a ++ u) ++ d) = (p.wrap b x).val := by
    rw [value_append,value_append,ld,lu,va,vd,vu]; rfl
  rw [v] at good
  dsimp only
  rw [good.2,List.length_reverse,List.reverse_reverse]
  refine ⟨Nat.lt_of_lt_of_le ?_ good.1,?_,?_,?_⟩
  · simp only [List.length_append,la]; have := front.1; omega
  · simp [PairBlock.wrap,la,ld,lu,Nat.add_assoc]
  · intro eq
    simp only [List.reverse_append,List.append_assoc] at eq
    have bad : d.reverse = a := List.append_inj_left eq (by simp [la,ld])
    exact front.2.2 (by rw [bad,va] at rd; exact rd.symm)
  · rw [List.reverse_append,List.reverse_append,← List.append_assoc,value_append,value_append,
      List.length_reverse,List.length_reverse,la,lu,ru,← ra,← rd]
    rfl

-- The signed high coefficient is u - f. The low coefficient v is a carry.
structure Cut where
  u : Nat
  f : Nat
  v : Nat

def zero : Cut := ⟨0,0,0⟩

def Fits (b a : Nat) (i : Cut) (x y : Slice) : Prop :=
  b^x.len*a = b^y.len ∧ x.val+x.back+i.u*b^x.len+i.v = y.val+i.f*b^x.len

def Link (b a : Nat) (i j : Cut) (p q : PairBlock) : Prop :=
  p.w = q.w ∧
  p.x+p.ry b+b^p.w*i.u+j.f = a*q.x+b^p.w*i.f+j.u ∧
  p.y+p.rx b+i.v = q.y+b^p.w*j.v

instance (b a : Nat) (i j : Cut) (p q : PairBlock) : Decidable (Link b a i j p q) := by
  unfold Link
  infer_instance

instance (b a : Nat) (i : Cut) (x y : Slice) : Decidable (Fits b a i x y) := by
  unfold Fits
  infer_instance

variable {a : Nat} {i j : Cut}

theorem layer (link : Link b a i j p q) (mid : Fits b a j x y) :
    Fits b a i (p.wrap b x) (q.wrap b y) := by
  obtain ⟨hw,top,low⟩ := link
  obtain ⟨len,body⟩ := mid
  simp only [Fits,PairBlock.wrap,← hw,Nat.pow_add,← len]
  constructor <;> grind

theorem run (link : Link b a i i p q) (mid : Fits b a i x y) (n : Nat) :
    Fits b a i (p.copies b x n) (q.copies b y n) := by
  induction n with
  | zero => exact mid
  | succ n ih => exact layer link ih

structure Frame where
  edge : PairBlock
  loop : PairBlock
  bridge : PairBlock
  pad : PairBlock
  core : PairBlock
  rate : Nat
  outerCut : Cut
  innerCut : Cut

def Frame.ok (r : Frame) (b : Nat) :=
  r.edge.ok b ∧ r.edge.outer b ∧ r.loop.ok b ∧ r.bridge.ok b ∧
    r.pad.ok b ∧ r.core.ok b

instance (r : Frame) (b : Nat) : Decidable (r.ok b) := by unfold Frame.ok; infer_instance

def Frame.next (r s : Frame) (b h : Nat) :=
  Link b r.rate zero r.outerCut r.edge s.edge ∧
  Link b r.rate r.outerCut r.outerCut r.loop s.loop ∧
  Link b r.rate r.outerCut r.innerCut r.bridge s.bridge ∧
  Link b r.rate r.innerCut r.innerCut r.pad s.pad ∧
  Fits b r.rate r.innerCut (r.core.center b) (s.pad.copies b (s.core.center b) h)

instance (r s : Frame) (b h : Nat) : Decidable (r.next s b h) := by
  unfold Frame.next; infer_instance

def Frame.body (r : Frame) (b n k : Nat) :=
  r.loop.copies b (r.bridge.wrap b (r.pad.copies b (r.core.center b) k)) n

def Frame.slice (r : Frame) (b n k : Nat) := r.edge.wrap b (r.body b n k)
def Frame.num (r : Frame) (b n k : Nat) := (r.slice b n k).val

variable {r s : Frame} {h : Nat}

theorem numeral (hb : 1 < b) (ok : r.ok b) (n k : Nat) :
    let z := r.num b n k
    0 < z ∧ (digits hb z).length = (r.slice b n k).len ∧
      digits hb z ≠ (digits hb z).reverse ∧ value (digits hb z) = (r.slice b n k).back := by
  obtain ⟨e,lead,u,v,p,c⟩ := ok
  exact outside hb e lead (copies_ok hb u (wrap_ok hb v
    (copies_ok hb p (center_ok hb c) k)) n)

theorem copies_add (b : Nat) (p : PairBlock) (x : Slice) (h k : Nat) :
    p.copies b (p.copies b x h) k = p.copies b x (k+h) := by
  induction k with
  | zero => rw [PairBlock.copies,Nat.zero_add]
  | succ k ih => rw [PairBlock.copies,ih,Nat.succ_add,PairBlock.copies]

theorem step (hb : 1 < b) (ok : r.ok b) (go : r.next s b h) (n k : Nat) :
    add hb (r.num b n k) = s.num b n (k+h) := by
  obtain ⟨e,t,v,p,c⟩ := go
  have inside := run p c k
  rw [copies_add] at inside
  have eq := (layer e (run t (layer v inside) n)).2
  simp only [zero,Nat.zero_mul,Nat.add_zero] at eq
  rw [add, (numeral hb ok n k).2.2.2]
  exact eq

theorem copies_len (b : Nat) (p : PairBlock) (x : Slice) (n : Nat) :
    (p.copies b x n).len = x.len + n*(2*p.w) := by
  induction n with
  | zero => simp [PairBlock.copies]
  | succ n ih =>
    simp only [PairBlock.copies,PairBlock.wrap,ih,Nat.succ_mul]
    omega

theorem width (r : Frame) (b n k : Nat) :
    (r.slice b n k).len = 2*r.edge.w + 2*r.bridge.w + r.core.w +
      n*(2*r.loop.w) + k*(2*r.pad.w) := by
  simp only [Frame.slice,Frame.body,PairBlock.wrap,copies_len,PairBlock.center]
  omega

theorem cancel (hb : 1 < b) (same : x.len = y.len)
    (eq : (p.wrap b x).val = (p.wrap b y).val) : x.val = y.val := by
  simp only [PairBlock.wrap,same] at eq
  have he := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (show 0 < b by omega) (n:=p.w))
    (Nat.add_right_cancel eq)
  exact Nat.add_left_cancel he

theorem last_digits (le : h ≤ p.w) (b : Nat) (x : Slice) :
    (p.wrap b x).val % b^h = p.y % b^h := by
  have e : b^p.w = b^(p.w-h)*b^h := by rw [← Nat.pow_add,Nat.sub_add_cancel le]
  simp only [PairBlock.wrap,e,← Nat.mul_assoc]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]

def Frame.readable (r : Frame) (b : Nat) :=
  0 < r.pad.w ∧ r.bridge.w ≤ r.loop.w ∧ r.bridge.y % b^r.bridge.w ≠ r.loop.y % b^r.bridge.w

instance (r : Frame) (b : Nat) : Decidable (r.readable b) := by
  unfold Frame.readable; infer_instance

theorem read (hb : 1 < b) (ok : r.ok b) (hr : r.readable b) (n m k l : Nat)
    (eq : r.num b n k = r.num b m l) : n=m ∧ k=l := by
  have len := congrArg (fun z => (digits hb z).length) eq
  change (digits hb (r.num b n k)).length = (digits hb (r.num b m l)).length at len
  rw [(numeral hb ok n k).2.1,(numeral hb ok m l).2.1] at len
  have body (i j : Nat) : (r.body b i j).len =
      2*r.bridge.w+r.core.w+j*(2*r.pad.w)+i*(2*r.loop.w) := by
    simp only [Frame.body,PairBlock.wrap,copies_len,PairBlock.center]
    omega
  simp only [Frame.slice, PairBlock.wrap] at len
  have ls : (r.body b n k).len = (r.body b m l).len := by omega
  have vs := cancel hb ls (p:=r.edge) eq
  clear eq len
  have clash (i j a : Nat) : (r.body b 0 i).val ≠ (r.body b (a+1) j).val := by
    intro same
    apply hr.2.2
    have z := congrArg (fun v => v % b^r.bridge.w) same
    dsimp only [Frame.body,PairBlock.copies] at z
    rwa [last_digits (Nat.le_refl _),last_digits hr.2.1] at z
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [body,body] at ls
      exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide) hr.1)
        (Nat.add_left_cancel (Nat.add_right_cancel ls))⟩
    | succ m => exact False.elim (clash _ _ _ vs)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (clash _ _ _ vs.symm)
    | succ m =>
      have inner : (r.body b n k).len = (r.body b m l).len := by
        rw [body,body,Nat.succ_mul n,Nat.succ_mul m] at ls
        rw [body,body]
        omega
      have h := ih m inner (cancel hb inner (p:=r.loop) vs)
      exact ⟨congrArg Nat.succ h.1,h.2⟩

end RunShell
