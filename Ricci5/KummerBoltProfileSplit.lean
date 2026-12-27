import Ricci5.KummerBoltProfileNorth

/-! # Recovery of the original five-dimensional fibre from both blocks -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltProfile

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J live value assign)
open AxisHeat (E Y)
open AxialRate (velocity first accel)
variable {V : ALE.Spin} {U : Bool → J → AxisHeat.Field}
    {p q : C2} {d : Bool} {x y m : Space4} {t u T M r : ℝ}
open EguchiHanson.AngularForms EguchiHanson.AngularForms.FrameJet
open EguchiHanson.Link PeriodForm PeriodMoments.QuaternionFrame
open BoltTensor (Data sectionAt H matrix)
open scoped Matrix.Norms.Elementwise
variable {S : Data} {i j : Fin 4} {w : OpenChart}
    {D : (J → AxisHeat.Field) → Y → ProductAtlas.Fibre}

theorem onto : Function.Surjective axes := by
  intro w
  obtain ⟨⟨p,r⟩,rfl⟩ := ProductAtlas.flat.surjective w
  exact ⟨BoltTrace.chart r p,BoltTrace.location r p⟩

theorem recover {g : ProductAtlas.Fibre}
    (a : BoltTrace.form g axis = 0) (h : CapRead.block g = 0) : g = 0 := by
  have b (x : Space Space4) : BoltTrace.form g x axis = 0 := by
    rw [BoltTrace.evaluate,ProductAtlas.value_sym,←BoltTrace.evaluate,a,zero_apply]
  have d (x y : Space Space4) : BoltTrace.form g (vertical x) (vertical y) = 0 := by
    rw [BoltTrace.evaluate]
    change CapRead.block g (encode.symm x.2) (encode.symm y.2) = 0
    simp [h]
  have l (x y : Space Space4) : BoltTrace.form g x y = 0 := by
    rw [decompose x,decompose y]
    simp only [map_add,map_smul,a,smul_zero,zero_add,b,d,add_zero]
  have j (x y : E) : value g x y = 0 := by
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [←BoltTrace.evaluate,l]
  funext c
  simpa using j (AxisHeat.e c.val.1) (AxisHeat.e c.val.2)

end Ricci5.BoltProfile
