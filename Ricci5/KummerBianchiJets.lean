import Ricci5.KummerAreaBianchi
import Ricci5.KummerBianchiDescent
import Ricci5.KummerPatchRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Repeated area derivatives of the actual normalized Bianchi rows.
The chart and its weight stay fixed while the background varies. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder Schauder.SecondOrder

def bianchiJetRows (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν : ℝ)
    (n : ℕ) (b : ℝ) : PatchRows := fun y x j =>
  (p y).scale P ^ (ν+1) * mixD (List.replicate n none) (areaBianchi P (p y) j) (b,x)

theorem bianchiJetRows_zero (P : BackgroundScale) (p : Resolved → SchauderPatch) (ν b : ℝ) :
    bianchiJetRows P p ν 0 b = bianchiRows P p ν b := rfl

variable {P : BackgroundScale} {A : SchauderPatch} {δ b : ℝ} {y : Resolved}
  {p : Resolved → SchauderPatch} {x : E}

theorem radialMetric_pos_at (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) : (radialMetric P A b x).PosDef := by
  have h := ball_subset_closedBall hx
  have hit := ball_subset_closedBall hb
  have bound := mem_closedBall.mp hit
  rw [Real.dist_eq,abs_le] at bound
  have pos : 0 < b := by linarith only [bound.1]
  cases A with
  | flat z => exact (regular_flat x).at_point
  | cap k i z =>
    rw [radialMetric, ← areaMatrix_eq valid le pos (capScaleChange_a sm hit) (capScaleChange_S P b) h]
    simp only [areaProfile, areaLabel, joinMetric_right, joinMetric_left]
    exact gram_positive pos _
  | cone k i r z =>
    have hr : 0 < r := valid.1.1.1
    have inside : x ∈ coneDomain i r := valid.2.2 h
    have ne : x ≠ 0 := by
      have hn : lead i (coord.symm x) ≠ 0 := inside.1
      rintro rfl
      cases i <;> simp [lead] at hn
    rw [radialMetric, areaMatrix, SchauderPatch.metric, LocalMetric.ShiftedSlice.Dilation.metric,
      LocalMetric.ShiftedSlice.Dilation.coord, zero_add]
    exact (regular_annulus (capScaleChange P b) (smul_ne_zero hr.ne' ne) inside.2).at_point

theorem area_bianchi_joint_smooth (sm : SmallScale P capScaleThreshold)
    (valid : A.valid P y δ) (le : δ ≤ 1/4) (hb : b ∈ ball (1:ℝ) (1/2))
    (hx : x ∈ ball A.center δ) (j : I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (areaBianchi P A j) (b,x) := by
  have hs (i k : I) : ContDiffAt ℝ (⊤ : ℕ∞) (areaEntry P A i k) (b,x) := by
    have err := area_error_smoothAt sm valid le hb hx i k
    have add := err.add (contDiffAt_const (c := (1:Square) i k))
    simpa only [areaEntryError, Pi.add_def, sub_add_cancel] using add
  let z : (ℝ × ℝ) × E := ((b,0),x)
  let drop : (ℝ × ℝ) × E → ℝ × E := fun w => (w.1.1,w.2)
  have d : ContDiffAt ℝ (⊤ : ℕ∞) drop z :=
    (contDiffAt_fst.comp z contDiffAt_fst).prodMk contDiffAt_snd
  have hg (i k : I) := (hs i k).comp z d
  have ht (i k : I) := (area_rate_joint_smooth sm valid le hb hx i k).comp z d
  have joint := bianchi_profile_smooth (z:=z)
    (g:=fun u => radialMetric P A u.1) (T:=fun u => areaRate P A u.1)
    hg ht (radialMetric_pos_at sm valid le hb hx) j
  have ins : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × E => ((w.1,(0:ℝ)),w.2)) (b,x) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  have result := joint.comp (b,x) ins
  exact result

theorem bianchiJetRows_deriv (sm : SmallScale P capScaleThreshold)
    (valid : ∀ y, (p y).valid P y δ) (le : δ ≤ 1/4)
    (ν : ℝ) (n : ℕ) (b : ℝ) (hb : b ∈ ball (1:ℝ) (1/2))
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) (j : I) :
    HasDerivAt (fun t => bianchiJetRows P p ν n t y x j)
      (bianchiJetRows P p ν (n+1) b y x j) b := by
  have h := mixD_smooth (area_bianchi_joint_smooth sm (valid y) le hb hx j)
    (List.replicate n none)
  have path : HasDerivAt (fun t => (t,x)) ((1:ℝ),(0:E)) b :=
    (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
  have chain := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt b path
  simp only [bianchiJetRows, List.replicate_succ]
  exact chain.const_mul ((p y).scale P ^ (ν+1))

end Ricci5.Kummer.RealGeometry

