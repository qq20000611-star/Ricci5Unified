import Ricci5.KummerTransverseLeak

/-! # Representing the moment and leakage functionals by one kernel integral -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

open EguchiHanson EguchiHanson.PeriodForm
open EguchiHanson.AngularForms.FrameJet hiding Field
open Kummer Kummer.CanonicalForm Kummer.Residual BoltFrame
open VolumeRead (opening Profile)
variable {b w : ℝ} {u : Space4} {q : EulerShell} {d : Bool}
  {i j : Fin 4} {p : C2}

open ALE (rad amp Spin)
variable {H : ι → Y → Bool → C2 → Form C2} {B : Field}
  {A : Bool → C2 → Form C2} {Q : Space4 → Mat4}

variable {J : Kernel}
open EguchiHanson.AngularForms

namespace Kernel

def test (J : Kernel) (b : ℝ) (Q : Space4 → Mat4) (q : EulerShell) :=
  ∑ i, ∑ j, J.eval i j (q.1,b) * CapTest.adapt b Q (coords q) i j

def read (J : Kernel) (b : ℝ) (Q : Space4 → Mat4) :=
  ∫ q, J.test b Q q ∂VolumeRead.fixed

theorem away (J : Kernel) (p : 0 < b) (k : Real.sqrt b ≤ 1/144)
    (m : coords q ∈ ALE.box) (e : coords q ∉ band) :
    J.test b Q q = 0 := by
  have h := restricted k (lt_of_not_ge (fun u => e (band_mem m u)))
  unfold test
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [J.off _ _ _ p h,zero_mul]

theorem measurable (J : Kernel) (p : 0 < b) (e : VolumeRead.OpenField Q) :
    AEStronglyMeasurable (J.test b Q) VolumeRead.fixed := by
  have k : ∀ᵐ q ∂VolumeRead.fixed, coords q ∈ chart 0 :=
    VolumeRead.ae_chart.mono fun _ m => m.1
  have l := Measure.restrict_eq_self_of_ae_mem k
  rw [←l]
  apply ContinuousOn.aestronglyMeasurable _ ((isOpen_chart 0).preimage coords_cont).measurableSet
  intro y h
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt test
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  have a := (VolumeRead.adapt_cont e p h).comp (f:=coords) coords_cont.continuousAt
  have u : ContinuousAt (fun w : EulerShell => (w.1,b)) y := by fun_prop
  exact ((J.smooth i j _ p).continuousAt.comp u).mul
    (((continuous_id (X:=Mat4)).matrix_elem i j).continuousAt.comp a)

end Kernel

theorem read_profile (L : Profile) (b : ℝ) (Q : Space4 → Mat4) :
    (profile L).read b Q = VolumeRead.pull L b Q := rfl

theorem read_leak (p : 0 < b) (v : Spin) (Q : Space4 → Mat4) :
    (leak v).read b Q =
      ALE.moment (Real.sqrt b) v (CapTest.localizeMat b
        (ExactCut.flux (Real.sqrt b) (opening b)) Q) := by
  have h := VolumeRead.moment_fixed (Real.sqrt_pos.mpr p) Q v
    (ExactCut.flux (Real.sqrt b) (opening b))
  rw [Real.sq_sqrt p.le] at h
  rw [Kernel.read,h]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  simp only [Kernel.test,leak,VolumeRead.integrand,contract,colDot,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

end Ricci5.Transverse
