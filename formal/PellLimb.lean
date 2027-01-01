import PellFinish

/-! The five possible first images, followed by the last two additions. -/
namespace PellFinish
open Coded (value mirrorSum)
open PellMiddle (W scale)
open PellFront (T)

private theorem k843_0 : Equation 1576 685 0 0 := by
  intro u
  have h := boxed [1,5,7,6] [6,8,5] u (by decide)
  change T ((1576*scale u+value u)*1000+685) =
    (1576*scale u+value u)*1000+685+
    ((586*scale u+value u.reverse)*10000+6751) at h
  rw [h]
  omega

private theorem k843_1 : Equation 1576 685 0 1 := by
  intro u
  have h := boxed [1,5,7,7] [6,8,5] u (by decide)
  change T ((1577*scale u+value u)*1000+685) =
    (1577*scale u+value u)*1000+685+
    ((586*scale u+value u.reverse)*10000+7751) at h
  rw [h]
  omega

theorem stage843 (u : W) (p : 0 < u.length) :
    T (T ((843*scale u+value u)*1000+337)) = 7436*(1000*scale u+1) ↔
    mirrorSum u = 0 := by
  have h := boxed [8,4,3] [3,3,7] u (by decide)
  change T ((843*scale u+value u)*1000+337) =
    (843*scale u+value u)*1000+337+
    ((733*scale u+value u.reverse)*1000+348) at h
  rw [h]
  have r := finish u p (by decide : 0 ≤ 1) k843_0 k843_1
  unfold mirrorSum at *
  grind

private theorem k847_0 : Equation 1585 585 1 0 := by
  intro u
  have h := boxed [1,5,8,5] [5,8,5] u (by decide)
  change T ((1585*scale u+value u)*1000+585) =
    (1585*scale u+value u)*1000+585+
    ((585*scale u+value u.reverse)*10000+5851) at h
  rw [h]
  omega

private theorem k847_1 : Equation 1585 585 1 1 := by
  intro u
  have h := boxed [1,5,8,6] [5,8,5] u (by decide)
  change T ((1586*scale u+value u)*1000+585) =
    (1586*scale u+value u)*1000+585+
    ((585*scale u+value u.reverse)*10000+6851) at h
  rw [h]
  omega

theorem stage847 (u : W) (p : 0 < u.length) :
    T (T ((847*scale u+value u)*1000+837)) = 7436*(1000*scale u+1) ↔
    mirrorSum u = 0 ∨ mirrorSum u+1 = scale u := by
  have h := boxed [8,4,7] [8,3,7] u (by decide)
  change T ((847*scale u+value u)*1000+837) =
    (847*scale u+value u)*1000+837+
    ((738*scale u+value u.reverse)*1000+748) at h
  rw [h]
  have r := finish u p (by decide : 1 ≤ 1) k847_0 k847_1
  unfold mirrorSum at *
  grind

private theorem k883_0 : Equation 1666 775 0 0 := by
  intro u
  have h := boxed [1,6,6,6] [7,7,5] u (by decide)
  change T ((1666*scale u+value u)*1000+775) =
    (1666*scale u+value u)*1000+775+
    ((577*scale u+value u.reverse)*10000+6661) at h
  rw [h]
  omega

private theorem k883_1 : Equation 1666 775 0 1 := by
  intro u
  have h := boxed [1,6,6,7] [7,7,5] u (by decide)
  change T ((1667*scale u+value u)*1000+775) =
    (1667*scale u+value u)*1000+775+
    ((577*scale u+value u.reverse)*10000+7661) at h
  rw [h]
  omega

theorem stage883 (u : W) (p : 0 < u.length) :
    T (T ((883*scale u+value u)*1000+387)) = 7436*(1000*scale u+1) ↔
    mirrorSum u = 0 := by
  have h := boxed [8,8,3] [3,8,7] u (by decide)
  change T ((883*scale u+value u)*1000+387) =
    (883*scale u+value u)*1000+387+
    ((783*scale u+value u.reverse)*1000+388) at h
  rw [h]
  have r := finish u p (by decide : 0 ≤ 1) k883_0 k883_1
  unfold mirrorSum at *
  grind

private theorem k887_0 : Equation 1675 675 1 0 := by
  intro u
  have h := boxed [1,6,7,5] [6,7,5] u (by decide)
  change T ((1675*scale u+value u)*1000+675) =
    (1675*scale u+value u)*1000+675+
    ((576*scale u+value u.reverse)*10000+5761) at h
  rw [h]
  omega

private theorem k887_1 : Equation 1675 675 1 1 := by
  intro u
  have h := boxed [1,6,7,6] [6,7,5] u (by decide)
  change T ((1676*scale u+value u)*1000+675) =
    (1676*scale u+value u)*1000+675+
    ((576*scale u+value u.reverse)*10000+6761) at h
  rw [h]
  omega

theorem stage887 (u : W) (p : 0 < u.length) :
    T (T ((887*scale u+value u)*1000+887)) = 7436*(1000*scale u+1) ↔
    mirrorSum u = 0 ∨ mirrorSum u+1 = scale u := by
  have h := boxed [8,8,7] [8,8,7] u (by decide)
  change T ((887*scale u+value u)*1000+887) =
    (887*scale u+value u)*1000+887+
    ((788*scale u+value u.reverse)*1000+788) at h
  rw [h]
  have r := finish u p (by decide : 1 ≤ 1) k887_0 k887_1
  unfold mirrorSum at *
  grind

private theorem k2386_0 : NarrowEquation 0 := by
  intro u
  have h := boxed [3,7,7,2] [3,6,6,3] u (by decide)
  change T ((3772*scale u+value u)*10000+3663) =
    (3772*scale u+value u)*10000+3663+
    ((3663*scale u+value u.reverse)*10000+2773) at h
  rw [h]
  unfold mirrorSum
  omega

private theorem k2386_1 : NarrowEquation 1 := by
  intro u
  have h := boxed [3,7,7,3] [3,6,6,3] u (by decide)
  change T ((3773*scale u+value u)*10000+3663) =
    (3773*scale u+value u)*10000+3663+
    ((3663*scale u+value u.reverse)*10000+3773) at h
  rw [h]
  unfold mirrorSum
  omega

theorem stage2386 (u : W) :
    T (T ((2386*scale u+value u)*10000+6831)) = 7436*(10000*scale u+1) ↔
    mirrorSum u+1 = scale u := by
  have h := boxed [2,3,8,6] [6,8,3,1] u (by decide)
  change T ((2386*scale u+value u)*10000+6831) =
    (2386*scale u+value u)*10000+6831+
    ((1386*scale u+value u.reverse)*10000+6832) at h
  rw [h]
  have r := narrow u k2386_0 k2386_1
  unfold mirrorSum at *
  grind

end PellFinish
