import Ricci5.KummerPatchUnweight
import Ricci5.KummerPatchGrad
import Ricci5.KummerPatchHomothety

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Conversion of the physical pullback identities to a pair of fixed
chart scales. Covectors use weight ν−1 and the metric uses weight 2. -/
open Matrix Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Schauder Schauder.SecondOrder Schauder.SecondOrder.Change
open Concentration Concentration.Physical Concentration.Physical.CutMetric

theorem weighted_read_transition {P : BackgroundScale} {A B : SchauderPatch}
    {F : E → E} {x : E} (ha : 0 < A.scale P) (hb : 0 < B.scale P)
    (e : ∀ f : OneForm, A.read P 1 f =ᶠ[𝓝 x] pullForm F (B.read P 1 f)) (ν : ℝ) (f : OneForm) :
    A.read P ν f =ᶠ[𝓝 x] ((A.scale P / B.scale P)^(ν-1)) • pullForm F (B.read P ν f) := by
  have weight (C : SchauderPatch) (hc : 0 < C.scale P) (z : E) :
      C.read P ν f z = (C.scale P)^(ν-1) • C.read P 1 f z := by
    rw [SchauderPatch.read_as_smul,SchauderPatch.read_as_smul,smul_smul,
      ← Real.rpow_add hc,sub_add_cancel]
  filter_upwards [e f] with z he
  rw [weight A ha z,he,Pi.smul_apply,pullForm,pullForm,weight B hb (F z),
    Matrix.mulVec_smul,smul_smul,Real.div_rpow ha.le hb.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hb _).ne']

theorem weighted_metric_transition {a b : ℝ} {g h : SecondOrder.MetricField}
    {F : E → E} {x : E} (ha : 0 < a) (hb : 0 < b)
    (rg : LocalMetric.RegularAt g x) (rh : LocalMetric.RegularAt h (F x))
    (sm : ContDiffAt ℝ 3 F x)
    (e : ∀ᶠ z in 𝓝 x, a^2 • g z = (jac F z)ᵀ * (b^2 • h (F z)) * jac F z) :
    Change.MetricChangeAt (fun y => (a/b)^2 • g y) h F x := by
  refine ⟨regular_smul rg (sq_pos_of_pos (div_pos ha hb)),rh,sm,?_⟩
  filter_upwards [e] with z hz
  rw [Matrix.mul_smul,Matrix.smul_mul] at hz
  rw [div_pow,div_eq_inv_mul,mul_smul,hz,inv_smul_smul₀ (pow_ne_zero 2 hb.ne')]

end Ricci5.Kummer.RealGeometry

