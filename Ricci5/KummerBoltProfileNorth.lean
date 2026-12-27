import Ricci5.KummerBoltProfileDetermine
import Ricci5.KummerEulerSmooth

/-! # Extension through the ends of the angular box and over the exceptional sphere -/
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

variable [FlatShape]

variable (k : Model V T M U)
include k

theorem north (a : t < T) (b : field (sectionAt live U t u) = 0) (p : C2) :
    H (sectionAt live U t u) false p = 0 := by
  let F := H (sectionAt live U t u) false
  have c : Continuous F := ((BoltTensor.classical k a u).regular false).continuous
  refine closure_minimal (s:=BoltScalar.free) (t:=F ⁻¹' {0}) ?_
    (isClosed_singleton.preimage c) (BoltScalar.dense p)
  intro q m
  obtain ⟨x,l,rfl⟩ := EHBolt.polar_onto one_pos (radiusSq q+1)
    (show q ∈ EHBolt.affineCell (radiusSq q+1) from ⟨by linarith,m.1,m.2⟩)
  have e : euler x ∈ closure (regularBox 1) := by
    unfold regularBox
    rw [closure_prod_eq,closure_prod_eq,closure_prod_eq,closure_Ioi,
      closure_Ioo Real.pi_pos.ne,closure_Ioo (by positivity : 0 < 2*Real.pi).ne]
    exact ⟨(EHBolt.polar_chart l).1.le,⟨l.2.1.1.le,l.2.1.2.le⟩,
      ⟨l.2.2.1.1.le,l.2.2.1.2⟩,⟨l.2.2.2.1.le,l.2.2.2.2⟩⟩
  have v : coords (euler x) = x := by funext i; fin_cases i <;> rfl
  have g : Continuous coords := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [coords] <;> fun_prop
  have r : ContinuousAt (EHBolt.eulerPoint 1) (coords (euler x)) := by
    rw [v]
    exact (EHBolt.euler_smooth one_pos (EHBolt.polar_chart l)).continuousAt
  have z : MapsTo (F ∘ EHBolt.eulerPoint 1 ∘ coords) (regularBox 1) {0} :=
    fun _ l => on_box k a b l
  have n := (c.continuousAt.comp (r.comp g.continuousAt)).continuousWithinAt.mem_closure e z
  rw [closure_singleton,Function.comp_apply,Function.comp_apply,v] at n
  exact n

end Ricci5.BoltProfile
