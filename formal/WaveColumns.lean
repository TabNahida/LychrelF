import RefineColumns

/-! An infinite decimal column solution. Each phase has a transient
of length 53 and a repeating tail of length 64. The low five bits of
a cell give its opposite sum and the next two bits its low and high
incoming carries. Cells are stored from the least significant end. -/
namespace DecimalRead.Wave
open Guard.Budget (ten highEq lowEq hiBound)
open Middle (pair high low upper lower)
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def data : Nat → Nat
  | 0 => 0x6addb25861021229d9aa70851c77f0d7a658749324a3969a58248a7569ddbf4cd08140a8d7ae58400a38f1ddbe5a1e53c427d72d32994112ea941c307109f66d9d253efd7a6587088e50849ab5ebd3af86f9d241864faa68545ab86bd72c207129d4ead5a6608
  | 1 => 0x2194191ede1424c90a894f1e3bf64e08011cf9210488453810512240a0d5300275329151061018941c77f0d5301a4e3af8cf068e74940a658143bf66ee13c2a852a784b08011cf101d0519204204009374c93253ec9e053cb0a86704088d4eee53e48104012d1
  | 2 => 0x20e253eb9c994cf4f313f09d24409080c4a5ddb78ca0e1d3eee528081080d3d1008f54b0e9e64951ba68808193ecd5aa7490c2126a94041820e2546cdbaf6d29218486088d4ee9e1c4279614404082442253c65490e204870c184884f3526e9e965830496688
  | 3 => 0x24ddca7a353bb4eaa09386dd3a78d2109b94b92a2821dfbb7e9a404182109b7ce021c0a3df3d229a5253d151b278504894a9db42481020c324ddca8851011471d3b794c109d4a9d7bf84f45ae80851ca825533d0a9dfc396ed9b39709e9b569d730107492d351
  | 4 => 0x69ddbf4cd08140a8d7ae58400a38f1ddbe5a1e53c427d72d32994112eaddb25861021229d9aa70851c77f0d7a658749324a3969a58248a7569ddc76edd9b280849b766bdf4648151b668848a77f0e3c364f0a9e5a5dbc27084db386d981c0820a954cb0ca2708
  | 5 => 0x20d5300275329151061018941c77f0d5301a4e3af8cf068e74940a65a194191ede1424c90a894f1e3bf64e08011cf9210488453810512240a0d5404080c9b6d1921c324d93e4a3a21d3f1d3a75eee13936bd73d14c4fbb4f19a967084b3c124d52e4a2db45451
  | 6 => 0x1080d3d1008f54b0e9e64951ba68808193ecd5aa7490c2126a94041820e253eb9c994cf4f313f09d24409080c4a5ddb78ca0e1d3eee52808151bf86ed9aa627e3b650712976ebdfba78800093ecd92c40410212ea981546cd3ab6ed96203050686626d9c2808
  | _ => 0x2109b7ce021c0a3df3d229a5253d151b278504894a9db42481020c324ddca7a353bb4eaa09386dd3a78d2109b94b92a2821dfbb7e9a4041a2e3af74a0c092f09e210efe52c3a4d9ab5d100927850c8e8a8e1c25814bae885000840847c764a0c0d24e4bbb6d1

def index (i : Nat) := if i<53 then i else 53+(i-53)%64
def cell (t i : Nat) := data (t%8) / 128^index i
def q (t i : Nat) := cell t i % 32
def lo (t i : Nat) := cell t i / 32 % 2
def hi (t i : Nat) := cell t i / 64 % 2
def e (t : Nat) := t%2
def left (t i : Nat) :=
  if i<e t then 1 else (q t (i-e t)+hi t (i-e t+1)) % 10
def right (t i : Nat) := (q t i+lo t i) % 10

def Good (t i : Nat) : Prop :=
  q t i < 19 ∧ hi t i = (q t i + hi t (i+1))/10 ∧
  lo t (i+1) = (q t i + lo t i)/10 ∧
  q (t+1) i = right t i + left t i ∧
  (53≤i → q (t+4) (i+32) = q t i ∧ lo (t+4) (i+32) = lo t i)
instance (t i : Nat) : Decidable (Good t i) := by unfold Good; infer_instance

def Head (t : Nat) : Prop :=
  hi t 0 = e t ∧ lo t 0 = 0 ∧
  left t 0 = (if e t = 1 then 1 else 9) ∧
  right t 0 = (if e t = 1 then 7 else 8) ∧
  (∃ i : Fin 12, q t i.val % 2 = 1) ∧ 0 < q t 53
instance (t : Nat) : Decidable (Head t) := by unfold Head; infer_instance

theorem checked : (List.range 8).all (fun t => decide (Head t) &&
    (List.range 118).all fun i => decide (Good t i)) = true := by decide +kernel

theorem within {t i : Nat} (a : t<8) (b : i<118) : Head t ∧ Good t i := by
  have v := List.all_eq_true.mp checked t (List.mem_range.mpr a)
  simp only [Bool.and_eq_true] at v
  exact ⟨of_decide_eq_true v.1,of_decide_eq_true (List.all_eq_true.mp v.2 i (List.mem_range.mpr b))⟩


theorem head (t : Nat) : Head t := by
  have b := (within (i:=0) (t:=t%8) (by omega) (by decide)).1
  have eq : t%8%2=t%2 := by omega
  simp only [Head,q,hi,lo,left,right,cell,e,Nat.mod_mod,eq] at b ⊢
  exact b

theorem good (t i : Nat) : Good t i := by
  let j := if i<54 then i else 54+(i-54)%64
  have past : (53≤j) ↔ (53≤i) := by unfold j; split <;> omega
  have eq : (j<t%2) ↔ (i<t%2) := by unfold j; split <;> omega
  have a : index j=index i := by unfold j index; (repeat' split) <;> omega
  have b : index (j+1)=index (i+1) := by unfold j index; (repeat' split) <;> omega
  have c : index (j+32)=index (i+32) := by unfold j index; (repeat' split) <;> omega
  have d : index (j-t%2)=index (i-t%2) := by unfold j index; (repeat' split) <;> omega
  have f : index (j-t%2+1)=index (i-t%2+1) := by unfold j index; (repeat' split) <;> omega
  have w := (within (t:=t%8) (i:=j) (by omega) (by unfold j; split <;> omega)).2
  have u : t%8%2=t%2 := by omega
  have v : (t%8+1)%8 = (t+1)%8 := by omega
  have y : (t%8+4)%8 = (t+4)%8 := by omega
  simp only [Good,right,left,q,hi,lo,cell,e,Nat.mod_mod,u,v,y,eq,a,b,c,d,f,past] at w ⊢
  exact w

theorem shifts (t i : Nat) (h : 53≤i) (r : Nat) :
    q (t+4*r) (i+32*r) = q t i ∧ lo (t+4*r) (i+32*r) = lo t i := by
  induction r with
  | zero => simp
  | succ r ih =>
    have a := (good (t+4*r) (i+32*r)).2.2.2.2 (by omega)
    rw [show t+4*r.succ=t+4*r+4 by omega, show i+32*r.succ=i+32*r+32 by omega, a.1,a.2]
    exact ih

/-- No one finite integer can equal the whole infinite stream of sums,
even when zeros are supplied beyond its width. -/
theorem not_finite (t x : Nat) : ¬ (∀ i, pair ten x i = q t i) := by
  intro h
  let i := 53+64*W x
  have e : index i = index 53 := by unfold index i; (repeat' split) <;> omega
  have pos : 0<q t 53 := (head t).2.2.2.2.2
  have a := Guard.Budget.zeros x i (by change W x≤i; unfold i; omega)
  have same : q t i = q t 53 := by simp only [q,cell,e]
  have hit := (h i).trans same
  rw [pair,a.1,a.2] at hit
  omega

end DecimalRead.Wave
