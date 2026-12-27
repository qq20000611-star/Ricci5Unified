import Ricci5.KummerCompactModelEstimate

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Spatial derivatives of a profile depending smoothly on two scalar
parameters. Differentiation freezes both parameters at the original
point of evaluation. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
open MetricBounds
namespace CutMetric
open HodgeAffine
local notation "D" => partialDeriv
local notation "ω" => (⊤ : ℕ∞)

abbrev Variables := (ℝ × ℝ) × E

def axis (j : I) (F : Variables → ℝ) (w : Variables) :=
  D (fun y => F (w.1,y)) j w.2

theorem axis_smooth {F : Variables → ℝ} {w : Variables} (d : ContDiffAt ℝ ω F w) (j : I) :
    ContDiffAt ℝ ω (axis j F) w := by
  have h : ContDiffAt ℝ ω (fun z => fderiv ℝ F z (0,ax j)) w :=
    (d.fderiv_right (m:=(ω:WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const
  apply h.congr_of_eventuallyEq
  filter_upwards [(d.of_le (by simp : (1:WithTop ℕ∞)≤ω)).eventually (by norm_num)] with z hz
  have dz := (hz.differentiableAt (by norm_num)).hasFDerivAt
  have dh := dz.comp z.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) z.1 z.2)
  exact congrArg (fun U : E →L[ℝ] ℝ => U (ax j)) dh.fderiv

theorem axis_germ {f : E → ℝ} {F : Variables → ℝ} {c : ℝ} {a : ℝ × ℝ} {p : E}
    (h : f =ᶠ[𝓝 p] fun x => c * F (a,x))
    (d : ContDiffAt ℝ ω F (a,p)) (j : I) :
    D f j =ᶠ[𝓝 p] fun x => c * axis j F (a,x) := by
  have sm : ContDiffAt ℝ 1 (fun x => F (a,x)) p :=
    (d.of_le (by simp : (1:WithTop ℕ∞)≤ω)).comp p (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [eventually_eventually_nhds.mpr h,sm.eventually (by norm_num)] with x hx sx
  rw [partial_germ_eq hx j,partialDeriv,
    fderiv_const_mul (sx.differentiableAt (by norm_num)) c]
  rfl

abbrev Word := Option (I × Option (I × Option I))
def readAxis (F : Variables → ℝ) (z : Variables) : Word → ℝ
  | none => F z
  | some (i,none) => axis i F z
  | some (i,some (j,none)) => axis j (axis i F) z
  | some (i,some (j,some k)) => axis k (axis j (axis i F)) z

theorem readAxis_smooth {F : Variables → ℝ} {w : Variables}
    (d : ContDiffAt ℝ ω F w) (l : Word) :
    ContDiffAt ℝ ω (fun z => readAxis F z l) w := by
  rcases l with _|⟨i,_|⟨j,_|k⟩⟩
  · exact d
  · exact axis_smooth d i
  · exact axis_smooth (axis_smooth d i) j
  · exact axis_smooth (axis_smooth (axis_smooth d i) j) k

theorem compact_axes {F : Variables → Mat} {K : Set Variables} (hk : IsCompact K)
    (d : ∀ w∈K, ∀ i j, ContDiffAt ℝ ω (fun z => F z i j) w) :
    ∃ L : ℝ, 0≤L ∧ ∀ w∈K, ∀ i j l, |readAxis (fun z => F z i j) w l|≤L := by
  let V : Variables → I × I × Word → ℝ :=
    fun w u => readAxis (fun z => F z u.1 u.2.1) w u.2.2
  have cv : ContinuousOn V K :=
    continuousOn_pi.mpr fun u w hw =>
      (readAxis_smooth (d w hw u.1 u.2.1) u.2.2).continuousAt.continuousWithinAt
  obtain ⟨M,H⟩ := hk.exists_bound_of_continuousOn cv
  exact ⟨max M 0,le_max_right _ _,fun w hw i j l =>
    (norm_le_pi_norm (V w) (i,j,l)).trans ((H w hw).trans (le_max_left _ _))⟩

end CutMetric
end Physical
end Ricci5.Kummer.Concentration
