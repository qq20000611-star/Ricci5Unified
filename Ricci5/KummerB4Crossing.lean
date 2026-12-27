import Ricci5.KummerB4ImageCharts

/-! # Diagonal sampling at an inner or outer cutoff crossing -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Transfer z K E (Form (Space X))} {R P : J → Form (Space X)} {S : K → E}
    {L : J → Form (Space X)}
variable [FiniteDimensional ℝ E] {α β : ℝ} {l : Mesh M K}

theorem InnerData.patch (p : g.InnerData a z R L P)
    (h : H g.d 1 (fun i => (z (g.point i)).ι)) : g.InnerPatch a z R L P :=
  Or.inr ⟨h,g,Retains.same _ _,p⟩

theorem OuterData.patch (p : g.OuterData a z R L P)
    (h : H g.d 1 (fun i => (z (g.point i)).ι)) : g.OuterPatch a z R L P :=
  Or.inr ⟨h,g,Retains.same _ _,p⟩

/-- Only one endpoint needs a cap chart. -/
theorem InnerPatch.crossing (b : Bool)
    (p : (g.duplicate b).InnerData a z R L P)
    (h : H g.d 1 (fun i => (z (g.point i)).ι))
    (edge : ∀ i, (z (g.point (i,!b))).A^(445/1000:ℝ) ≤ (z (g.point (i,!b))).r) :
    g.InnerPatch a z R L P :=
  Or.inr ⟨h,_,Retains.endpoint b (fun i => (z _).outside (edge i)),p⟩

/-- The other endpoint may lie on the tapered part of the Kummer
    background, where comparison with the flat metric is unavailable. -/
theorem OuterPatch.crossing (b : Bool)
    (p : (g.duplicate b).OuterData a z R L P)
    (h : H g.d 1 (fun i => (z (g.point i)).ι))
    (edge : ∀ i, (z (g.point (i,!b))).r ≤ (z (g.point (i,!b))).A^(46/100:ℝ)) :
    g.OuterPatch a z R L P := by
  refine Or.inr ⟨h,_,Retains.endpoint b ?_,p⟩
  intro i
  exact sub_eq_zero.mpr ((z _).inside (edge i)).symm

omit [FiniteDimensional ℝ E] in
theorem ImagePatch.crossing {l : Mesh I K} (b : Bool) (r : T.InverseOn l g)
    (p : (g.duplicate b).OuterData a z R (T.lift S) P)
    (h : H g.d 1 (fun i => (z (g.point i)).ι))
    (edge : ∀ i, (z (g.point (i,!b))).r ≤ (z (g.point (i,!b))).A^(46/100:ℝ)) :
    l.ImagePatch a T R S P :=
  Or.inr ⟨g,r,OuterPatch.crossing b p h edge⟩
end Mesh

end Ricci5.Kummer.Residual
