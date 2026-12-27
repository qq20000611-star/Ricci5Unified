import Ricci5.KummerChartLinear
import Ricci5.KummerWeightAlgebra

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A common bound for the weighted pointwise size and the complete
second-order tests on a fixed system of rescaled charts. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer
namespace Schauder.SecondOrder

private theorem hess_sub {u v : E → E} {x : E} (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ (fderiv ℝ (u-v)) x = fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x := by
  have he : fderiv ℝ (u-v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v := by
    filter_upwards [hu.eventually (by norm_num),hv.eventually (by norm_num)] with z a b
    exact fderiv_sub (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans (fderiv_sub
    ((hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
    ((hv.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)))

theorem OnBall.sub {u v : E → E} {o : E} {R α B D : ℝ}
    (h : OnBall u o R α B) (k : OnBall v o R α D) :
    OnBall (u-v) o R α (B+D) := by
  refine ⟨fun x hx => (norm_sub_le _ _).trans (add_le_add (h.value x hx) (k.value x hx)),
    fun x hx => (h.reg x hx).sub (k.reg x hx),?_,?_,?_⟩
  · intro x hx
    rw [fderiv_sub ((h.reg x hx).differentiableAt (by norm_num))
      ((k.reg x hx).differentiableAt (by norm_num))]
    exact (norm_sub_le _ _).trans (add_le_add (h.grad x hx) (k.grad x hx))
  · intro x hx
    rw [hess_sub (h.reg x hx) (k.reg x hx)]
    exact (norm_sub_le _ _).trans (add_le_add (h.second x hx) (k.second x hx))
  · intro x hx y hy
    rw [hess_sub (h.reg x hx) (k.reg x hx),hess_sub (h.reg y hy) (k.reg y hy),add_mul]
    have d {X : Type} [NormedAddCommGroup X] (a b c d : X) :
        dist (a-b) (c-d) ≤ dist a c + dist b d := by
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,sub_sub_sub_comm]
      exact norm_sub_le _ _
    exact (d (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ v) x)
      (fderiv ℝ (fderiv ℝ u) y) (fderiv ℝ (fderiv ℝ v) y)).trans
      (add_le_add (h.osc x hx y hy) (k.osc x hx y hy))

end Schauder.SecondOrder
namespace RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder.SecondOrder

structure TargetBound (P : BackgroundScale) (patch : Resolved → SchauderPatch)
    (ν α δ B : ℝ) (u : OneForm) : Prop where
  nonneg : 0 ≤ B
  sup : atWeight (geometry P) ν u B
  localBound : ∀ y r, r < δ → (patch y).estimate P ν α r B u

namespace TargetBound
variable {P : BackgroundScale} {patch : Resolved → SchauderPatch}
    {ν α δ B D : ℝ} {u v : OneForm}

theorem mono (h : TargetBound P patch ν α δ B u) (le : B ≤ D) :
    TargetBound P patch ν α δ D u :=
  ⟨h.nonneg.trans le,fun y => (h.sup y).trans le,
    fun y r hr => OnBall.mono (h.localBound y r hr) (Set.Subset.refl _) le⟩

theorem sub (h : TargetBound P patch ν α δ B u) (k : TargetBound P patch ν α δ D v) :
    TargetBound P patch ν α δ (B+D) (u-v) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,weight_sub h.nonneg k.nonneg h.sup k.sup,?_⟩
  intro y r hr
  rw [SchauderPatch.estimate,SchauderPatch.read_sub]
  exact OnBall.sub (h.localBound y r hr) (k.localBound y r hr)

theorem smul (h : TargetBound P patch ν α δ B u) (t : ℝ) :
    TargetBound P patch ν α δ (|t| * B) (t • u) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,weight_smul t h.nonneg h.sup,?_⟩
  intro y r hr
  rw [SchauderPatch.estimate,SchauderPatch.read_smul]
  exact OnBall.smul (h.localBound y r hr) t

theorem add (h : TargetBound P patch ν α δ B u) (k : TargetBound P patch ν α δ D v) :
    TargetBound P patch ν α δ (B+D) (u+v) := by
  have neg : (-1 : ℝ) • v = -v := by
    funext p
    apply ContinuousLinearMap.ext
    intro w
    exact neg_one_smul ℝ (v p w)
  simpa only [neg,sub_neg_eq_add,abs_neg,abs_one,one_mul] using h.sub (k.smul (-1))

theorem zero (P : BackgroundScale) (patch : Resolved → SchauderPatch) (ν α δ : ℝ) :
    TargetBound P patch ν α δ 0 0 := by
  refine ⟨le_rfl,(weight_zero_iff P ν 0).mpr rfl,?_⟩
  intro y r _
  have eq : (patch y).read P ν 0 = 0 := by
    simpa only [sub_self] using (patch y).read_sub P ν 0 0
  rw [SchauderPatch.estimate,eq]
  exact OnBall.zero _ _ _

end TargetBound
end RealGeometry
end Ricci5.Kummer
