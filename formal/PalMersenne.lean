import PalLengths

/-! Only Mersenne bases admit two changes of width in one string of
    consecutive palindromes. The third is impossible. -/
namespace PalSteps
open Middle Ordinary
set_option maxHeartbeats 2200000
variable {b v x y z u n k : Nat} {hb : 1<b}

theorem bandOf (base : 2<b) (m : b+1=2^(v+1)) : Band b v ∧ 0<v := by
  have h : v≠0 := by
    intro e;rw [e] at m;omega
  have a : 2≤2^v := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤v by omega)
  unfold Band
  rw [Nat.pow_succ] at m ⊢
  omega

theorem lastBlock (base : 2<b) (m : b+1=2^(v+1)) (p : Alive b x)
    (d : overlap hb x y) (g : overlap hb y z) (c : Chain b z n) : n<v := by
  obtain ⟨w,_⟩ := bandOf base m
  have r := d.thick p
  have u : ¬mono hb z 1 := fun h => r (g.bits.mp h)
  rcases subdivision base c hb with s|⟨j,k,_,_,t,_,_⟩
  · have h := w.bound c.head s
    have ne : n≠v := fun f => u (h.2 f)
    omega
  rw [g.1] at t
  exact False.elim (u t)

theorem mersenneBound (base : 2<b) (hb : 1<b) (m : b+1=2^(v+1)) (c : Chain b x n) :
    n≤3*v+1 ∧ (n=3*v+1 → mono hb x 1 ∧ sparse hb x) := by
  obtain ⟨w,vp⟩ := bandOf base m
  have f : Part b v 1 := ⟨by rw [Nat.mul_one,m],rfl⟩
  rcases subdivision base c hb with s|⟨i,t,l,h,u,d,a⟩
  · have := (w.bound c.head s).1;omega
  obtain ⟨hi,r,_⟩ := f.unique h
  rcases subdivision base a hb with s|⟨j,k,q,e,w2,g,a2⟩
  · have := (w.bound a.head s).1;omega
  obtain ⟨hj,_,_⟩ := f.unique e
  have hk := lastBlock base m c.head d g a2
  refine ⟨by omega,fun top => ⟨?_,d.bits.mp ?_⟩⟩
  · rwa [←r (by omega)]
  rwa [d.1] at w2

theorem mersenneMax (base : 2<b) (hb : 1<b) (m : b+1=2^(v+1)) :
    Chain b x (3*v+1) ↔ Alive b x ∧ mono hb x 1 ∧ sparse hb x := by
  refine ⟨fun c => ⟨c.head,(mersenneBound base hb m c).2 rfl⟩,?_⟩
  rintro ⟨p,u,s⟩
  have f : 2^(v+1)*1=b+1 := by rw [Nat.mul_one,m]
  obtain ⟨a,d⟩ := makeJump p u f
  obtain ⟨c,g⟩ := makeJump a.out (d.bits.mpr s) f
  obtain ⟨w,vp⟩ := bandOf base m
  have small : fits hb (orbit b (orbit b x (v+1)) (v+1)) (v-1) := by
    intro i
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (g.two i))
    rw [←Nat.pow_succ,show (v-1).succ=v by omega]
    exact w.1
  have h := (fitSteps c.out small).1
  rw [show 3*v+1=v+1+((v+1)+(v-1)) by omega]
  exact a.join (c.join h)

theorem singleton (hb : 1<b) (p : 0<u) (q : u<b) :
    Alive b u ∧ mono hb u u ∧ sparse hb u := by
  have s : Coded.digits hb u=[⟨u,q⟩] := by
    rw [Coded.digits,dite_eq_right (show u≠0 by omega),Nat.div_eq_of_lt q]
    simp [Coded.digits,Nat.mod_eq_of_lt q]
  have w : Middle.width hb u=1 := by simp [Middle.width,s]
  refine ⟨⟨p,?_⟩,?_,?_⟩
  · exact ((Ordinary.palindrome hb u).mpr (by simp [s])).symm
  · intro j
    cases j with
    | zero => right;simp [low,s,atPos]
    | succ j => left;exact blank hb (by omega)
  intro i;right;exact blank hb (by omega)

theorem attainedEven (hb : 1<b) (w : Band b v) (e : b%2=0) : Chain b 1 v := by
  have h := singleton hb (by decide : 0<1) hb
  exact (evenMax hb w e).mpr ⟨h.1,h.2.1⟩

theorem attainedOdd (base : 2<b) (w : Band b k) (f : Part b v u) (ne : 1<u) :
    Chain b u (v+1+k) := by
  have h := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2)
    (show 1≤v+1 by omega))
  have g := f.1
  change 2*u≤2^(v+1)*u at h
  have hb : 1<b := by omega
  exact (oddMax base hb w f ne).mpr (singleton hb (by omega) (by omega))

theorem attainedMersenne (base : 2<b) (m : b+1=2^(v+1)) : Chain b 1 (3*v+1) := by
  have hb : 1<b := by omega
  exact (mersenneMax base hb m).mpr (singleton hb (by omega) hb)

end PalSteps
