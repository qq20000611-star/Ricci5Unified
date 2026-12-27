import Ricci5.KummerRelativeMetric
import Ricci5.KummerRoughSites
import Ricci5.KummerSiteLinear

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The punctured cone chart keeps its original radius while the
background changes. Dilation by that radius pulls the metric back with
two powers of the radius and a covector with one. -/
noncomputable section
open Metric Filter Topology Matrix
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric.ShiftedSlice

theorem area_cone_site {P Q : BackgroundScale} {δ r : ℝ} {y : Resolved} {b : Tip}
    {i : Bool} {z : C2} {x : R} (valid : (SchauderPatch.cone b i r z).valid P y δ)
    (hx : x ∈ ball (coord z) δ)
    (pos : ∀ᶠ t in 𝓝 x, (areaMatrix P Q (.cone b i r z) t).PosDef) :
    Nonempty (RoughSite Q (fun t => r^2 • areaMatrix P Q (.cone b i r z) t)
      (fun f => (SchauderPatch.cone b i r z).read P 1 f) x) := by
  have hr : 0 < r := valid.1.1.1
  have inside : x ∈ coneDomain i r := valid.2.2 (ball_subset_closedBall hx)
  have ne : x ≠ 0 := by
    have hn : lead i (coord.symm x) ≠ 0 := inside.1
    rintro rfl
    cases i <;> simp [lead] at hn
  let L : R ≃L[ℝ] R := {
    toFun v := r • v
    invFun v := r⁻¹ • v
    left_inv v := inv_smul_smul₀ hr.ne' v
    right_inv v := smul_inv_smul₀ hr.ne' v
    map_add' v w := smul_add r v w
    map_smul' c v := smul_comm r c v
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have s : RoughSite Q (annulus Q) (fun f => lifted f b) (L x) :=
    coneSite Q b (r • x) (smul_ne_zero hr.ne' ne) inside.2
  apply RoughSite.linear L s
  · filter_upwards [pos] with t ht
    exact ht.smul (sq_pos_of_pos hr)
  · intro t v
    change v ⬝ᵥ ((r^2 • annulus Q (0 + r • t)) *ᵥ v) =
      (r • v) ⬝ᵥ (annulus Q (r • t) *ᵥ (r • v))
    rw [zero_add,Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,
      dotProduct_smul,dotProduct_smul,smul_smul,pow_two]
  · intro f t v
    change ((r^(1:ℝ)) • lifted f b (0 + r • t)) ⬝ᵥ v = lifted f b (r • t) ⬝ᵥ (r • v)
    rw [Real.rpow_one,zero_add,smul_dotProduct,dotProduct_smul]

end Ricci5.Kummer.RealGeometry
