import PacketRange

/-! Shift and palindrome times lift simultaneously to every symmetric
choice of internal and separating runs. No bound on the base, width,
number of blocks or delay is used. -/
namespace Packets
open PowerCuts PowerCuts.Strip PowerBases Ordinary Shift
set_option maxHeartbeats 2200000
variable {b r t : Nat} {u v : List Nat} {s : Strip}

def advance (b : Nat) (v : List Nat) :=
  PowerBases.read b v + PowerBases.read b (turn b v) + 1

theorem step (hb : 1<b) (p : Head b v) (sym : s.flip=s) :
    (orbit b (seed b v s) 1:Int)=(↑(advance b v)+1)*scale b v.length s := by
  rw [orbit,orbit,Int.natCast_add,mirror hb p sym,factor hb p.valid]
  simp only [advance,Int.natCast_add,Int.natCast_one,num]
  grind -verbose

theorem replace (hb : 1<b) (p : Head b v)
    (cap : orbit b (root b v) 1 + 1 < b^(v.length+v.length)) :
    ∃ w, Head b w ∧ w.length=v.length ∧
      ∀ s : Strip, s.flip=s → orbit b (seed b v s) 1=seed b w s := by
  have h := step hb p (s:=tip 0) rfl
  change (orbit b (root b v) 1:Int)=_ at h
  simp only [scale,Int.pow_zero,Int.one_mul] at h
  have lim : advance b v < b^v.length := by
    by_cases z : advance b v < b^v.length
    · exact z
    have a := Int.ofNat_lt.mpr cap
    simp only [Int.natCast_add,Int.natCast_pow,Int.natCast_one,Int.pow_add,h] at a
    have y : (b:Int)^v.length+1 ≤ (advance b v:Int)+1 := by
      rw [← Int.natCast_pow];omega
    have n : 0 ≤ (b:Int)^v.length-1 := by
      have := Nat.pow_pos (n:=v.length) (by omega : 0<b)
      rw [← Int.natCast_pow];omega
    have f := Int.mul_le_mul_of_nonneg_right y n
    have e (k : Int) : (k+1)*(k-1)=k*k-1 := by grind -verbose
    rw [e] at f
    omega
  obtain ⟨w,q,d,z⟩ := sameSpace hb p
    (show PowerBases.read b v ≤ advance b v by unfold advance;omega) lim
  refine ⟨w,q,d,?_⟩
  intro s sym
  apply Int.ofNat_inj.mp
  rw [step hb p sym,factor hb q.valid,d,num,z]

theorem track (hb : 1<b) (p : Head b u)
    (hit : orbit b (root b u) (r+1) = b*root b u) (le : t≤r) :
    ∃ v, Head b v ∧ v.length=u.length ∧
      ∀ s : Strip, s.flip=s → orbit b (seed b u s) t=seed b v s := by
  induction t with
  | zero => exact ⟨u,p,rfl,fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨v,q,d,old⟩ := ih (by omega)
    obtain ⟨pos,w⟩ := extent hb p (tip 0)
    have sch := schedule hb (x:=root b u) pos hit
    have wd : Middle.width hb (root b u)=u.length+u.length := by
      rw [width_eq hb] at w
      simpa only [Middle.width,root,span,Nat.add_zero] using w
    have cap := belowMax hb sch wd (spare hb p) le
    have f : orbit b (root b u) t=root b v := old _ rfl
    have h : orbit b (root b v) 1+1 < b^(v.length+v.length) := by
      rw [d,← f]
      exact cap
    obtain ⟨w,e,L,next⟩ := replace hb q h
    refine ⟨w,e,L.trans d,?_⟩
    intro s sym
    rw [orbit,old s sym]
    exact next s sym

theorem same (hb : 1<b) (p : Head b v) (sym : s.flip=s) :
    rev b (seed b v s)=seed b v s ↔ num b (turn b v)=num b v := by
  rw [← Int.ofNat_inj,mirror hb p sym,factor hb p.valid]
  constructor
  · intro h
    have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (positive hb p s)) h
    omega
  intro eq
  rw [eq]

theorem transport (hb : 1<b) (p : Head b u)
    (hit : orbit b (root b u) (r+1)=b*root b u) (s : Strip) (sym : s.flip=s) :
    0 < seed b u s ∧ width b (seed b u s)=span u.length s ∧
    orbit b (seed b u s) (r+1)=b*seed b u s ∧
    ∀ i, i<r+1 → (rev b (orbit b (seed b u s) i)=orbit b (seed b u s) i ↔
      rev b (orbit b (root b u) i)=orbit b (root b u) i) := by
  have e := extent hb p s
  refine ⟨e.1,e.2,?_,?_⟩
  · obtain ⟨v,q,d,h⟩ := track hb p hit (Nat.le_refl _)
    have eq (z : Strip) (f : z.flip=z) :
        (orbit b (seed b u z) (r+1):Int)=(↑(advance b v)+1)*scale b u.length z := by
      rw [orbit,h z f,← d]
      exact step hb q f
    have z := eq (tip 0) rfl
    change (orbit b (root b u) (r+1):Int)=_ at z
    rw [hit,root,Int.natCast_mul,factor hb p.valid,← Int.mul_assoc] at z
    have g := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (positive hb p (tip 0))) z
    apply Int.ofNat_inj.mp
    rw [eq s sym,Int.natCast_mul,factor hb p.valid,← Int.mul_assoc,g]
  intro i li
  obtain ⟨v,q,_,h⟩ := track hb p hit (t:=i) (by omega)
  rw [root,h s sym,h (tip 0) rfl,same hb q sym,same hb q (s:=tip 0) rfl]

#print axioms transport
end Packets
