import Ricci5.KummerOrbitVariationLp

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


def UniformChords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Labels → E) (S : Set Labels) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ S,
    ∀ v ∈ S, dist v u < δ → ∀ w ∈ S, dist w u < δ →
    ∀ z ∈ S, dist z u < δ → ∀ t ∈ S, dist t u < δ →
    ∀ c d : ℝ, c • (w-v) = d • (t-z) →
      ‖c • (X w-X v) - d • (X t-X z)‖ ≤ ε * ‖c • (w-v)‖

variable {M : Labels → IndependentMarking} {A : Labels → Mat}
  {P : BackgroundScale} {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple}
  {S : Set Labels}

theorem ChordCauchy.ltwo (cc : ChordCauchy M T S)
    (fam : BalanceFamily M A P S) (cv : CorrectionContinuous T S)
    (row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v))
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u)) :
    ∃ X : Labels → b.Ltwo, (∀ u ∈ S, b.reads (X u) (correctionOrbit T u)) ∧
      UniformChords X S := by
  obtain ⟨C,cp,bd⟩ := fam.site_variation b act
  have existsX (u) (hu : u ∈ S) : ∃ X : b.Ltwo, b.reads X (correctionOrbit T u) := by
    obtain ⟨_,_,r,d,_⟩ := fam.data u hu
    have co : ContinuousOn (b.correction (correctionOrbit T u)) modeBall :=
      (cv b).comp (f:=fun x : C2 => (u,x)) (s:=modeBall) (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hu,hx⟩)
    have hv := row u hu u hu
    exact b.exists_read co (hv.integral r d).2.1 (bd u hu _ hv.frames)
  choose! X hX using existsX
  refine ⟨X,hX,?_⟩
  intro ε ep
  obtain ⟨δ,dp,q⟩ := cc (ε^2/(C+1)) (by positivity)
  refine ⟨δ,dp,?_⟩
  intro u hu v hv dv w hw dw z hz dz t ht dt c d eq
  obtain ⟨hi,le⟩ := q u hu v hv dv w hw dw z hz dz t ht dt c d eq
  obtain ⟨_,_,r,_,_⟩ := fam.data u hu
  have a := row u hu
  have diff (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      b.reads (X j-X i) (orbitChord (correctionOrbit T i) (correctionOrbit T j)) := by
    simpa only [one_smul,orbitChord] using
      b.reads_diff (hX j hj) (hX i hi) (a j hj).frames (a i hi).frames 1 1
  have l := (a v hv).chord (a w hw)
  have m := (a z hz).chord (a t ht)
  have n := l.diff m c d
  have e := b.reads_bound (b.reads_diff (diff v hv w hw) (diff z hz t ht) l.frames m.frames c d)
    hi (n.nonneg r) cp (bd u hu _ n.frames)
  apply le_of_sq_le_sq _ (by positivity)
  apply (e.trans (mul_le_mul_of_nonneg_left le cp)).trans
  rw [mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ε]

end Ricci5.Kummer.Forms.IndependentMarking
