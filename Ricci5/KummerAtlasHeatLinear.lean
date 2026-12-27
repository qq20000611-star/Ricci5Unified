import Ricci5.KummerAtlasHeatPositive

/-! # Transformation of the first two derivatives under a constant linear normalization -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.AtlasHeat

open Kummer.AxisHeat Parametrix
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {f : E → ℝ} (L : BasisChange) {J : Type*}

@[simp] theorem change_inv (z : Y) : change L.symm (change L z) = z := by simp [change]
@[simp] theorem change_inv' (z : Y) : change L (change L.symm z) = z := by simp [change]

theorem dx_linear (h : DifferentiableAt ℝ f (L x)) (i : Ix) :
    dx i (f ∘ L) x = ∑ k, dx k f (L x) * L (e i) k := by
  rw [dx,fderiv_comp x h L.differentiable.differentiableAt,L.fderiv]
  exact vec_expand (fderiv ℝ f (L x)) (L (e i))

theorem dx_sum_const {a : Ix → ℝ} {g : Ix → E → ℝ} (h : ∀ k, DifferentiableAt ℝ (g k) x)
    (i : Ix) : dx i (fun y => ∑ k, g k y * a k) x = ∑ k, dx i (g k) x * a k := by
  rw [dx,(HasFDerivAt.fun_sum (u:=Finset.univ) (fun k _ => (h k).hasFDerivAt.mul_const (a k))).fderiv]
  simp [dx,mul_comm]

theorem dx_twice_linear (h : ContDiffAt ℝ 2 f (L x)) (i j : Ix) :
    dx i (dx j (f ∘ L)) x =
      ∑ k, ∑ l, dx k (dx l f) (L x) * L (e i) k * L (e j) l := by
  have g : dx j (f ∘ L) =ᶠ[𝓝 x] fun y => ∑ l, dx l f (L y) * L (e j) l := by
    filter_upwards [L.continuous.continuousAt (h.eventually (by simp))] with y q
    exact dx_linear L ((show ContDiffAt ℝ 2 f (L y) from q).differentiableAt (by simp)) j
  have m (l) := (dx_diff h l).comp x L.differentiable.differentiableAt
  rw [dx_congr g]
  apply (dx_sum_const (a:=(L (e j)).ofLp) m i).trans
  rw [Finset.sum_comm (f:=fun k l => dx k (dx l f) (L x) *
    L (e i) k * L (e j) l)]
  exact Finset.sum_congr rfl fun l _ => by rw [dx_linear L (dx_diff h l),Finset.sum_mul]

theorem ds_linear (h : SpatialAt F (change L z)) (i : Ix) :
    ds i (F ∘ change L) z = ∑ k, ds k F (change L z) * L (e i) k :=
  dx_linear L (f:=slice F z.1) (x:=z.2) h i

theorem ds_twice_linear (h : Smooth T F (change L z)) (i j : Ix) :
    ds i (ds j (F ∘ change L)) z =
      ∑ k, ∑ l, ds k (ds l F) (change L z) * L (e i) k * L (e j) l :=
  dx_twice_linear L (f:=slice F z.1) (x:=z.2) h.space i j

end Ricci5.AtlasHeat
