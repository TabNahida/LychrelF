import MiddleDigits

/-! Read a middle of fixed width in both directions, with an incoming low
carry a and a prescribed outgoing high carry b. A second addition has to
give a column of nines. Leading zero digits count towards the width. -/
namespace PellMiddle
open Coded (Word value mirrorSum fromLow)
abbrev D := Fin 10
abbrev W := Word 10
theorem ten : 1 < 10 := by decide
variable {m a b c : Nat}

def scale (w : W) := 10^w.length

theorem size (w : W) : 0 < scale w := Nat.pow_pos (by decide)

theorem small (w : W) : mirrorSum w < 2*scale w-1 := by
  have r := EndpointGrowth.word_bound ten w.reverse
  rw [List.length_reverse] at r
  have l := EndpointGrowth.word_bound ten w
  unfold mirrorSum scale
  omega

def pad (i j : D) (w : W) : W := i :: (w ++ [j])

@[simp] theorem length (i j : D) (w : W) :
    (pad i j w).length = w.length+2 := by simp [pad]

theorem val (i j : D) (w : W) :
    value (pad i j w) = (i.val*scale w+value w)*10+j.val := by
  change value (Coded.Pair.wrap ⟨[i],[j]⟩ w) = _
  rw [Coded.val_wrap _ _ (by rfl)]
  simp [value,fromLow,scale]

theorem both (i j : D) (w : W) :
    mirrorSum (pad i j w) =
      ((i.val+j.val)*scale w+mirrorSum w)*10+(i.val+j.val) := by
  have h : (pad i j w).reverse = pad j i w.reverse := by simp [pad]
  rw [mirrorSum,h,val,val,scale,scale,List.length_reverse,mirrorSum]
  grind

theorem nine (i j : D) (w : W) :
    mirrorSum (pad i j w) + 1 = scale (pad i j w) ↔
      i.val+j.val = 9 ∧ mirrorSum w + 1 = scale w := by
  rw [both,show scale (pad i j w) = scale w*100 by simp [scale,Nat.pow_add]]
  constructor
  · intro h
    have e : i.val+j.val = 9 := by omega
    rw [e] at h
    omega
  · rintro ⟨e,r⟩
    rw [e]
    omega

def Pass (a b : Nat) (w : W) : Prop :=
  ∃ v : W, v.length = w.length ∧ mirrorSum w+a = b*scale w+value v ∧
    mirrorSum v+1 = scale v

private theorem unique (w u v : W) (hu : u.length = w.length)
    (hv : v.length = w.length) (same : a*scale w+value u = b*scale w+value v) :
    a = b ∧ u = v := by
  have r : value v < scale w := by rw [scale,← hv]; exact EndpointGrowth.word_bound ten _
  have l : value u < scale w := by rw [scale,← hu]; exact EndpointGrowth.word_bound ten _
  have e : value u = value v := by
    have h := congrArg (fun n => n % scale w) same
    simpa only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt l] using h
  rw [e] at same
  have eu := Ordinary.same_digits ten (u := u.reverse) (v := v.reverse) (by simp [hu,hv]) e
  exact ⟨Nat.eq_of_mul_eq_mul_right (size w) (Nat.add_right_cancel same),
         by simpa using congrArg List.reverse eu⟩

/-- One pair transition. The next two carries are the low output and
the high input of this pair. -/
def Edge (q a b l h : Nat) :=
  l ≤ 1 ∧ h ≤ 1 ∧ (q+a)/10 = l ∧ (q+h)/10 = b ∧ (q+a)%10+(q+h)%10 = 9

theorem transition (w : W) (i j : D) (ha : a ≤ 1) :
    Pass a b (pad i j w) ↔
      ∃ l h, Edge (i.val+j.val) a b l h ∧ Pass l h w := by
  let q := i.val+j.val
  let l := (q+a)/10
  let u := mirrorSum w+l
  let h := u/scale w
  have lb : l ≤ 1 := by unfold l q; omega
  have ub : u < 2*scale w := by have := small w; unfold u; omega
  have hb : h ≤ 1 := by
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (size w)).mpr ub
  let x : D := ⟨(q+h)%10,by omega⟩
  let y : D := ⟨(q+a)%10,by omega⟩
  obtain ⟨v,vw,vn⟩ := EndpointGrowth.fixed_width ten w.length (u%scale w) (Nat.mod_lt _ (size w))
  have z : mirrorSum w+l = h*scale w+value v := by
    rw [vn]
    exact (Nat.div_add_mod' u (scale w)).symm
  have valz : mirrorSum (pad i j w)+a = (q+h)/10*scale (pad i j w)+value (pad x y v) := by
    rw [both,val,show scale v = scale w by simp [scale,vw],
        show scale (pad i j w) = scale w*100 by simp [scale,Nat.pow_add]]
    have r : (q+h)/10*10*scale w+(q+h)%10*scale w = (q+h)*scale w := by
      rw [← Nat.add_mul,Nat.div_add_mod']
    change (q*scale w+mirrorSum w)*10+q+a =
        (q+h)/10*(scale w*100)+(((q+h)%10*scale w+value v)*10+(q+a)%10)
    rw [Nat.add_mul q h] at r
    have lo : l*10+(q+a)%10 = q+a := by unfold l; omega
    grind
  have same : (pad x y v).length = (pad i j w).length := by simp [vw]
  constructor
  · rintro ⟨t,ht,e,mark⟩
    obtain ⟨r,rfl⟩ := unique _ _ _ ht same (e.symm.trans valz)
    obtain ⟨hx,hy⟩ := (nine ..).mp mark
    exact ⟨l,h,⟨lb,hb,rfl,r.symm,by change (q+a)%10+(q+h)%10=9; unfold x y at hx; simp at hx; omega⟩,
      v,vw,z,hy⟩
  · rintro ⟨l',h',⟨_,_,el,eh,ec⟩,u',hu',eu',mark⟩
    change l = l' at el
    subst l'
    obtain ⟨rfl,rfl⟩ := unique _ _ _ hu' vw (eu'.symm.trans z)
    refine ⟨_,same,?_,(nine ..).mpr ⟨?_,mark⟩⟩
    · rw [valz,show (q+h)/10 = b from eh]
    · exact (Nat.add_comm _ _).trans ec

theorem nil : Pass a b [] ↔ a = b := by
  simp [Pass,mirrorSum,scale,value,fromLow]

theorem single (i : D) : ¬Pass a b [i] := by
  rintro ⟨v,l,_,e⟩
  cases v with
  | nil => simp at l
  | cons d ds =>
    simp at l
    subst ds
    simp [mirrorSum,value,fromLow,scale] at e
    omega

theorem same0 (w : W) (i j : D) :
    Pass 0 0 (pad i j w) ↔ i.val+j.val = 4 ∧ Pass 0 1 w := by
  rw [transition w i j (by decide : 0 ≤ 1)]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    obtain ⟨rfl,rfl⟩ : l = 0 ∧ h = 1 := by omega
    exact ⟨by omega,v⟩
  · rintro ⟨eq,v⟩
    exact ⟨0,1,by rw [eq,Edge]; decide,v⟩

theorem same1 (w : W) (i j : D) :
    Pass 1 1 (pad i j w) ↔ i.val+j.val = 14 ∧ Pass 1 0 w := by
  rw [transition w i j (by decide : 1 ≤ 1)]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    obtain ⟨rfl,rfl⟩ : l = 1 ∧ h = 0 := by omega
    exact ⟨by omega,v⟩
  · rintro ⟨eq,v⟩
    exact ⟨1,0,by rw [eq,Edge]; decide,v⟩

theorem cross0 (w : W) (i j : D) :
    Pass 0 1 (pad i j w) ↔
      (i.val+j.val = 9 ∧ Pass 0 1 w) ∨ (i.val+j.val = 14 ∧ Pass 1 1 w) := by
  rw [transition w i j (by decide : 0 ≤ 1)]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    have : h = 1 := by omega
    subst h
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact .inl ⟨by omega,v⟩
    · exact .inr ⟨by omega,v⟩
  · rintro (⟨eq,v⟩|⟨eq,v⟩)
    · exact ⟨0,1,by rw [eq,Edge]; decide,v⟩
    · exact ⟨1,1,by rw [eq,Edge]; decide,v⟩

theorem cross1 (w : W) (i j : D) :
    Pass 1 0 (pad i j w) ↔
      (i.val+j.val = 9 ∧ Pass 1 0 w) ∨ (i.val+j.val = 4 ∧ Pass 0 0 w) := by
  rw [transition w i j (by decide : 1 ≤ 1)]
  constructor
  · rintro ⟨l,h,u,v⟩
    unfold Edge at u
    have : h = 0 := by omega
    subst h
    rcases (show l = 1 ∨ l = 0 by omega) with rfl | rfl
    · exact .inl ⟨by omega,v⟩
    · exact .inr ⟨by omega,v⟩
  · rintro (⟨eq,v⟩|⟨eq,v⟩)
    · exact ⟨1,0,by rw [eq,Edge]; decide,v⟩
    · exact ⟨0,0,by rw [eq,Edge]; decide,v⟩

end PellMiddle
