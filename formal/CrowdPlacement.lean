import CrowdOffsets

/-! Place a mark near the beginning of the run which incurred a
debit. A mark at distance one needs two extra columns of clearance. -/
namespace DecimalLifespan
open DecimalCrowds
open DecimalRoots hiding span
open DecimalTypical (Frame)
open DecimalRenewal
set_option maxHeartbeats 3000000
variable {x n t l r i j k a b h s d u K m : Nat} {v : Nat → Frame → Nat}

def pad (h : Nat) := if h=1 then 4 else east h
def placeAt (h r j i : Nat) := i-(10+r+j)+r+pad h

def Backup (x k h c : Nat) := Fresh x (10+k) (c+west h)
def Bill (v : Nat → Frame → Nat) (x n k h r c : Nat) :=
  ∃ j i, h+delay r+j=R k ∧ Paid v x n k r j i ∧ c=placeAt h r j i

def Claim (v : Nat → Frame → Nat) (x n k h c : Nat) :=
  Backup x k h c ∨ ∃ r, Bill v x n k h r c

theorem margins (_pos : 0<h) (d : h+delay r+j=R k) :
    east h≤pad h ∧ r+pad h+west h≤10+cut k j ∧ r+pad h+west h<10+k := by
  unfold R delay at d
  unfold cut pad east west
  split <;> omega

theorem locate (pos : 0<h) (z : Bill v x n k h r a) :
    ∃ m u, u<n ∧ Initial x (10+m) u ∧ a+west h≤u ∧ u+east h≤a+(10+m) ∧
      a+(10+m)=u+(r+pad h) := by
  obtain ⟨j,i,d,⟨b,m,u,hm,un,w,c⟩,f⟩ := z
  have t := margins pos d
  obtain ⟨s,y,_⟩ := b.1.1.1
  unfold placeAt at f
  exact ⟨m,u,un,c,by omega,by omega,by omega⟩

theorem source (pos : 0<h) (hi : h≤R k) (claim : Claim v x n k h a) :
    ∃ l, Shadow x l h a := by
  rcases claim with b|⟨r,y⟩
  · have ok := (fit_span (l:=10+k) (by omega)
      (show h≤span (10+k) by unfold span; unfold R at hi; omega)).2
    exact ⟨10+k,a+west h,b,Nat.le_refl _,by omega⟩
  obtain ⟨m,u,_,b,y,z,_⟩ := locate pos y
  exact ⟨10+m,u,b.1,y,z⟩

theorem same_start {p q : Nat} (u : Edge x i p) (w : Edge x j q)
    (a₁ : a≤i) (a₂ : i≤a+p) (b₁ : a≤j) (b₂ : j≤a+q) :
    i+q=j+p := by
  obtain ⟨⟨s,e,⟨z,g,t⟩⟩,u⟩ := u
  obtain ⟨⟨r,f,⟨y,k,l⟩⟩,w⟩ := w
  have eq : z=y := by
    have v := t (a-s) (by omega)
    have b := l (a-r) (by omega)
    rw [show s+(a-s)=a by omega] at v
    rw [show r+(a-r)=a by omega] at b
    exact v.symm.trans b
  by_cases o : s<r
  · exfalso
    apply w
    refine ⟨r-1,by omega,y,k,fun d hd => ?_⟩
    by_cases b : d=0
    · rw [show r-1+d=s+(r-1-s) by omega,t _ (by omega),eq]
    rw [show r-1+d=r+(d-1) by omega,l _ (by omega)]
  by_cases o' : r<s
  · exfalso
    apply u
    refine ⟨s-1,by omega,z,g,fun d hd => ?_⟩
    by_cases b : d=0
    · rw [show s-1+d=r+(s-1-r) by omega,l _ (by omega),eq]
    rw [show s-1+d=s+(d-1) by omega,t _ (by omega)]
  omega

theorem unique_rank {b : Nat} (pos : 0<h)
    (f : Bill v x n k h r a) (g : Bill v x n k h b a) : r=b := by
  obtain ⟨m,u,_,e,w,q,z⟩ := locate pos f
  obtain ⟨l,j,_,c,u₁,u₂,y⟩ := locate pos g
  have := same_start (a:=a) e.2 c.2 (by omega) (by omega) (by omega) (by omega)
  omega

theorem outside (pos : 0<h) (paid : Bill v x n k h r a)
    (b : Backup x k h a) : False := by
  have fit : r+pad h+west h<10+k := by
    obtain ⟨j,i,d,_⟩ := paid
    exact (margins pos d).2.2
  obtain ⟨m,u,_,e,q,y,z⟩ := locate pos paid
  obtain ⟨s,t,⟨f,g,l⟩⟩ := e.2.1
  obtain ⟨p,i,⟨c,v,w⟩⟩ := b.1
  have eq : c=f := by
    have u := w (s-p) (by omega)
    rw [show p+(s-p)=s+0 by omega,l 0 (by omega)] at u
    exact u.symm
  apply e.2.2
  refine ⟨s-1,by omega,f,g,fun d hd => ?_⟩
  by_cases o : d=0
  · rw [show s-1+d=p+(s-1-p) by omega,w _ (by omega),eq]
  rw [show s-1+d=s+(d-1) by omega,l _ (by omega)]

#print axioms outside
end DecimalLifespan
