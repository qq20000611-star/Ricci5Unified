import Ricci5.KummerOrbitVariationSpace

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


theorem balanceVariation_combine (i : Fin 3) (W X V Y Z U : ChartTriple) (c d : ℝ) :
    balanceVariation i W X (c • V - d • Z) (c • Y - d • U) =
      c • balanceVariation i W X V Y - d • balanceVariation i W X Z U := by
  simp only [balanceVariation,map_sub,map_smul,_root_.sub_apply,
    _root_.smul_apply]
  module

variable {M : Labels → IndependentMarking} {A : Labels → Mat} {S : Set Labels}
    {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {b : Resolved → ModeSite}

def chordDifference (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple)
    (v w z t : Labels) (c d : ℝ) :=
  let a := correctionOrbit T
  orbitDiff c (orbitChord (a v) (a w)) d (orbitChord (a z) (a t))

theorem chord_cancel {u v w z t : Labels} {c d : ℝ}
    (hv : RowBounded (M u) (correctionOrbit T v)) (hw : RowBounded (M u) (correctionOrbit T w))
    (hz : RowBounded (M u) (correctionOrbit T z)) (ht : RowBounded (M u) (correctionOrbit T t))
    (eq : c • (w-v) = d • (t-z)) (s : ModeSite) {x : C2} (hx : x ∈ modeBall) (i : Fin 3) :
    s.linearRow (M u) (A u) (correctionOrbit T u) (chordDifference T v w z t c d) x i =
      c • secantRow s M A T i u v w x - d • secantRow s M A T i u z t x := by
  let L := fderiv ℝ (s.background M A) (u,x)
  have e : c • L (w-v,0) - d • L (t-z,0) = 0 := by
    rw [←map_smul,←map_smul]
    simp only [Prod.smul_mk,smul_zero,eq,sub_self]
  unfold ModeSite.linearRow chordDifference secantRow
  dsimp only
  rw [s.correction_diff (hv.chord hw).frames (hz.chord ht).frames _ _ hx,
    s.correction_chord hv.frames hw.frames hx,s.correction_chord hz.frames ht.frames hx,
    ←balanceVariation_combine,e]
  rfl

theorem scaled_row_diff {V W : Period} {g h : ℝ} (a : ‖V‖^2 ≤ g) (b : ‖W‖^2 ≤ h)
    (c d : ℝ) : ‖c • V - d • W‖^2 ≤ 2*c^2*g + 2*d^2*h := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have l := mul_le_mul_of_nonneg_left a (sq_nonneg c)
  have r := mul_le_mul_of_nonneg_left b (sq_nonneg d)
  rw [←sq_abs c] at l ⊢
  rw [←sq_abs d] at r ⊢
  nlinarith only [l,r,sq_nonneg (|c| *‖V‖ - |d| *‖W‖)]


def ChordCauchy (M : Labels → IndependentMarking)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (S : Set Labels) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S,
    ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ →
    ∀ z ∈ S, dist z u < δ → ∀ t ∈ S, dist t u < δ →
    ∀ c d : ℝ, c • (w-v) = d • (t-z) →
    let f := (M u).variationDensity (chordDifference T v w z t c d)
    Integrable f flatMeasure ∧ (∫ y, f y ∂flatMeasure) ≤ ε * ‖c • (w-v)‖^2

theorem GlobalSecants.chord_cauchy (gs : GlobalSecants M A T S b)
    (cov : CommonCover M S b) (en : EnergyLipschitz M T S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    (sol : ∀ u ∈ S, ∃ p s a K q D H,
      (M u).Realizes p s ∧ (M u).densityClose ∧ A u * intersection p * (A u)ᵀ = 1 ∧
      0 < a ∧ |K * gain a| ≤ 1/8 ∧
      (M u).PointwiseSolution (A u) a K q D H (correctionOrbit T u)) :
    ChordCauchy M T S := by
  obtain ⟨B,bp,bd⟩ := en.secant_weight
  intro ε ep
  let η := ε / (2000*(B+1))
  have hp : 0 < η := by unfold η;positivity
  obtain ⟨δ,dp,sec⟩ := gs η hp
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw z hz dz t ht dt c d eq f
  obtain ⟨p,s,a,K,q,D,H,r,det,hn,ap,small,pt⟩ := sol u hu
  have rv := row u hu v hv
  have rw' := row u hu w hw
  have rz := row u hu z hz
  have rt := row u hu t ht
  have h := (rv.chord rw').diff (rz.chord rt) c d
  refine ⟨(h.integral r det).2.1,?_⟩
  obtain ⟨i₁,l₁⟩ := bd v hv w hw
  obtain ⟨i₂,l₂⟩ := bd z hz t ht
  have a₁ := (i₁.const_mul η).const_mul (2*c^2)
  have a₂ := (i₂.const_mul η).const_mul (2*d^2)
  have est := pt.chart_coercive r det hn ap small h (b:=b)
    (fun y => ⟨(cov.2 y).1,(cov.2 y).2 u hu⟩) (a₁.add a₂) (by
      intro y i
      rw [show orbitDiff c (orbitChord (correctionOrbit T v) (correctionOrbit T w))
          d (orbitChord (correctionOrbit T z) (correctionOrbit T t)) =
            chordDifference T v w z t c d from rfl,
        chord_cancel (A:=A) rv rw' rz rt eq _ (cov.2 y).1.2]
      exact scaled_row_diff (sec u hu v hv dv w hw dw y i) (sec u hu z hz dz t ht dt y i) c d)
  simp only [Pi.add_apply] at est
  rw [integral_add a₁ a₂,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul] at est
  apply est.trans
  have aux (e : ℝ) (x : Labels) {I : ℝ} (hi : I ≤ B * ‖x‖^2) :
      2*e^2*(η*I) ≤ 2*η*B*‖e • x‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hp.le)
      (by positivity : 0 ≤ 2*e^2)).trans
    exact le_of_eq (by ring)
  have l := aux c (w-v) l₁
  have m := aux d (t-z) l₂
  rw [←eq] at m
  have e : η * (2000*(B+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have t' : (2304/7:ℝ)*(2*η*B + 2*η*B) ≤ ε := by
    nlinarith only [e,hp,mul_nonneg hp.le bp]
  linarith only [l,m,mul_le_mul_of_nonneg_right t' (sq_nonneg ‖c • (w-v)‖)]

end Ricci5.Kummer.Forms.IndependentMarking
