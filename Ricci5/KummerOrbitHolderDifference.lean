import Ricci5.KummerOrbitHolderWeight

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


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {P : BackgroundScale}
  {T : Labels → SmoothPotentialTriple → SmoothPotentialTriple} {S : Set Labels} {α : ℝ}

structure VariationData (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : Labels → SmoothPotentialTriple → SmoothPotentialTriple) (P : BackgroundScale)
    (S : Set Labels) : Prop where
  bal : BalanceFamily M A P S
  en : EnergyLipschitz M T S
  row : ∀ u ∈ S, ∀ v ∈ S, RowBounded (M u) (correctionOrbit T v)
  sol : ∀ u ∈ S, ∃ p s a K q D H,
      (M u).Realizes p s ∧ (M u).densityClose ∧ A u * intersection p * (A u)ᵀ = 1 ∧
      0 < a ∧ |K * gain a| ≤ 1/8 ∧
      (M u).PointwiseSolution (A u) a K q D H (correctionOrbit T u)
  joint : ∀ u ∈ S, JointModel M A u
  sites : ∀ y : Resolved, ∃ b : ModeSite, y ∈ b.region ∧ ∀ u ∈ S, b.active (M u)
  cv : CorrectionContinuous T S
  cubic : CubicFamily M T S

theorem VariationData.global_rate (a : VariationData M A T P S)
    (h : CorrectionHolder M T S α) (hp : α ∈ Ioc (0:ℝ) 1) :
    ∃ b, CommonCover M S b ∧ GlobalRate M A T S α b := by
  apply HolderResidual.cover _ a.bal a.row a.sites
  apply h.residual hp a.cv a.bal.compact a.bal.convex a.joint
  intro u hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,m⟩ := a.sol u hu
  exact ⟨_,_,_,_,_,m⟩

theorem VariationData.parallel_energy (a : VariationData M A T P S)
    (h : CorrectionHolder M T S α) (hp : α ∈ Ioc (0:ℝ) 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ u ∈ S,
      ∀ v ∈ S, dist v u ≤ r → ∀ w ∈ S, dist w u ≤ r →
      ∀ z ∈ S, dist z u ≤ r → ∀ t ∈ S, dist t u ≤ r → w-v = t-z →
      let f := (M u).variationDensity (chordDifference T v w z t 1 1)
      Integrable f flatMeasure ∧
        (∫ y, f y ∂flatMeasure) ≤ L * (r^α)^2 * ‖w-v‖^2 := by
  obtain ⟨b,cov,B,bp,sec⟩ := a.global_rate h hp
  obtain ⟨D,dp,bd⟩ := a.en.secant_weight
  refine ⟨(2304/7)*4*B*D,by positivity,?_⟩
  intro r hr u hu v hv dv w hw dw z hz dz t ht dt eq f
  obtain ⟨p,s,k,K,q,F,H,real,det,hn,kp,small,pt⟩ := a.sol u hu
  have rv := a.row u hu v hv
  have rw' := a.row u hu w hw
  have rz := a.row u hu z hz
  have rt := a.row u hu t ht
  have m := (rv.chord rw').diff (rz.chord rt) 1 1
  refine ⟨(m.integral real det).2.1,?_⟩
  obtain ⟨i₁,l₁⟩ := bd v hv w hw
  obtain ⟨i₂,l₂⟩ := bd z hz t ht
  let J := B*(r^α)^2
  have a₁ := i₁.const_mul (2*J)
  have a₂ := i₂.const_mul (2*J)
  have est := pt.chart_coercive real det hn kp small m (b:=b)
    (fun y => ⟨(cov.2 y).1,(cov.2 y).2 u hu⟩) (a₁.add a₂) (by
      intro y i
      have e : (1:ℝ) • (w-v) = (1:ℝ) • (t-z) := by rw [eq]
      rw [show orbitDiff 1 (orbitChord (correctionOrbit T v) (correctionOrbit T w))
          1 (orbitChord (correctionOrbit T z) (correctionOrbit T t)) =
            chordDifference T v w z t 1 1 from rfl,
        chord_cancel (A:=A) rv rw' rz rt e _ (cov.2 y).1.2]
      have c := scaled_row_diff (sec r hr u hu v hv dv w hw dw y i)
        (sec r hr u hu z hz dz t ht dt y i) 1 1
      simpa only [Pi.add_apply,one_pow,mul_one,J,mul_assoc] using c)
  simp only [Pi.add_apply] at est
  rw [integral_add a₁ a₂,integral_const_mul,integral_const_mul] at est
  rw [←eq] at l₂
  apply est.trans
  have jp : 0 ≤ 2*J := by unfold J;positivity
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left l₁ jp)
    (mul_le_mul_of_nonneg_left l₂ jp)) (by norm_num : (0:ℝ) ≤ 2304/7)).trans_eq
  unfold J
  ring


def ParallelRate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Labels → E) (S : Set Labels) (α : ℝ) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ u ∈ S,
    ∀ v ∈ S, dist v u ≤ r → ∀ w ∈ S, dist w u ≤ r →
    ∀ z ∈ S, dist z u ≤ r → ∀ t ∈ S, dist t u ≤ r → w-v = t-z →
      ‖(X w-X v) - (X t-X z)‖ ≤ L * r^α * ‖w-v‖

theorem VariationData.parallel (a : VariationData M A T P S)
    (h : CorrectionHolder M T S α) (hp : α ∈ Ioc (0:ℝ) 1)
    (b : ModeSite) (act : ∀ u ∈ S, b.active (M u))
    {X : Labels → b.Ltwo} (hx : ∀ u ∈ S, b.reads (X u) (correctionOrbit T u)) :
    ParallelRate X S α := by
  obtain ⟨D,dp,q⟩ := a.parallel_energy h hp
  obtain ⟨C,cp,bd⟩ := a.bal.site_variation b act
  refine ⟨Real.sqrt (C*D),Real.sqrt_nonneg _,?_⟩
  intro r hr u hu v hv dv w hw dw z hz dz t ht dt eq
  obtain ⟨hi,le⟩ := q r hr u hu v hv dv w hw dw z hz dz t ht dt eq
  obtain ⟨_,_,real,_,_⟩ := a.bal.data u hu
  have m := a.row u hu
  have diff (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      b.reads (X j-X i) (orbitChord (correctionOrbit T i) (correctionOrbit T j)) := by
    simpa only [one_smul,orbitChord] using
      b.reads_diff (hx j hj) (hx i hi) (m j hj).frames (m i hi).frames 1 1
  have l := (m v hv).chord (m w hw)
  have k := (m z hz).chord (m t ht)
  have n := l.diff k 1 1
  have e := b.reads_bound (b.reads_diff (diff v hv w hw) (diff z hz t ht) l.frames k.frames 1 1)
    hi (n.nonneg real) cp (bd u hu _ n.frames)
  rw [one_smul,one_smul] at e
  have rp := hr.1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (e.trans (mul_le_mul_of_nonneg_left le cp)).trans_eq (by ring)

end Ricci5.Kummer.Forms.IndependentMarking
