import Ricci5.KummerOrbitModeCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instModeMultiplierTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup



variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set C2} [CompactSpace K] {α : Type} [MeasurableSpace α] {μ : Measure α} {w : α → K}

/-- Uniform operator coefficients on a compact coordinate window act
continuously on local L² fields. -/
theorem mode_multiplier (hw : AEStronglyMeasurable w μ) :
    ∃ L : C(↥K,E →L[ℝ] F) →L[ℝ] Lp E 2 μ →L[ℝ] Lp F 2 μ,
      ∀ a X, ∀ᵐ y ∂μ, L a X y = a (w y) (X y) := by
  have bound (a : C(↥K,E →L[ℝ] F)) (X : Lp E 2 μ) (y) :
      ‖a (w y) (X y)‖ ≤ ‖a‖ * ‖X y‖ :=
    ((a (w y)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (a.norm_coe_le_norm _) (norm_nonneg _))
  have ex (a : C(↥K,E →L[ℝ] F)) (X : Lp E 2 μ) :
      ∃ Y : Lp F 2 μ, ∀ᵐ y ∂μ, Y y = a (w y) (X y) := by
    have c : Continuous (fun z : ↥K × E => a z.1 z.2) :=
      (a.continuous.comp continuous_fst).clm_apply continuous_snd
    have m : MemLp (fun y => a (w y) (X y)) 2 μ :=
      (Lp.memLp X).of_le_mul
        (c.comp_aestronglyMeasurable (hw.prodMk (Lp.stronglyMeasurable X).aestronglyMeasurable))
        (Eventually.of_forall (bound a X))
    exact ⟨_,m.coeFn_toLp⟩
  choose T ht using ex
  let B : C(↥K,E →L[ℝ] F) →ₗ[ℝ] Lp E 2 μ →ₗ[ℝ] Lp F 2 μ := {
    toFun := fun a => {
      toFun := T a
      map_add' := by
        intro X Y
        apply Lp.ext
        filter_upwards [ht a (X+Y),ht a X,ht a Y,Lp.coeFn_add X Y,
          Lp.coeFn_add (T a X) (T a Y)] with y h i j k l
        rw [h,l,k,Pi.add_apply,Pi.add_apply,i,j,map_add]
      map_smul' := by
        intro r X
        change T a (r • X) = r • T a X
        apply Lp.ext
        filter_upwards [ht a (r • X),ht a X,Lp.coeFn_smul r X,
          Lp.coeFn_smul r (T a X)] with y h i j k
        rw [h,j,k,Pi.smul_apply,Pi.smul_apply,i,map_smul] }
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro X
      change T (a+b) X = T a X + T b X
      apply Lp.ext
      filter_upwards [ht (a+b) X,ht a X,ht b X,
        Lp.coeFn_add (T a X) (T b X)] with y h i j k
      rw [h,k,Pi.add_apply,i,j]
      rfl
    map_smul' := by
      intro r a
      apply LinearMap.ext
      intro X
      change T (r • a) X = r • T a X
      apply Lp.ext
      filter_upwards [ht (r • a) X,ht a X,Lp.coeFn_smul r (T a X)] with y h i j
      rw [h,j,Pi.smul_apply,i]
      rfl }
  have bd (a X) : ‖B a X‖ ≤ 1 * ‖a‖ * ‖X‖ := by
    rw [one_mul]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ht a X] with y hy
    change ‖T a X y‖ ≤ _
    rw [hy]
    exact bound a X y
  let L := LinearMap.mkContinuous₂ (𝕜:=ℝ) (𝕜₂:=ℝ) (𝕜₃:=ℝ) (E:=C(↥K,E →L[ℝ] F)) (F:=Lp E 2 μ) (G:=Lp F 2 μ) (σ₂₃:=RingHom.id ℝ) (σ₁₃:=RingHom.id ℝ) B 1 bd
  refine ⟨L,?_⟩
  exact ht


theorem mode_multiply_smooth {S : Set Labels} (op : IsOpen S)
    (hw : AEStronglyMeasurable w μ) {f : Labels × C2 → E →L[ℝ] F}
    (reg : ∀ u ∈ S, ∀ x ∈ K, ContDiffAt ℝ ∞ f (u,x)) :
    ∃ B : Labels → Lp E 2 μ →L[ℝ] Lp F 2 μ, ContDiffOn ℝ ∞ B S ∧
      ∀ u ∈ S, ∀ X, ∀ᵐ y ∂μ, B u X y = f (u,w y) (X y) := by
  obtain ⟨g,eq⟩ := mode_section_exists (f:=f)
    (fun _ hu _ hx => (reg _ hu _ hx).continuousAt)
  obtain ⟨L,hL⟩ := mode_multiplier (E:=E) (F:=F) hw
  refine ⟨L ∘ g,L.contDiff.comp_contDiffOn (mode_section_smooth op reg eq),?_⟩
  intro u hu X
  filter_upwards [hL (g u) X] with y hy
  rw [Function.comp_apply,hy,eq _ hu]

end Ricci5.Kummer.Forms.IndependentMarking
