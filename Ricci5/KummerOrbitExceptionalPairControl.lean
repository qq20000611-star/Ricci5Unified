import Ricci5.KummerOrbitExceptionalGlobalKernel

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {a K q D H : ℝ} {p : Labels} {σ : Tip → Bool} {s : ModeSite} {y : Resolved}

def modePairing (M : IndependentMarking) (X Y : Resolved → Two) (y : Resolved) :=
  framePair (M.atlas.frame y) (X y) (Y y)

theorem ModeSite.pairing (active : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (X Y : Resolved → Two) (hy : y ∈ s.region) :
    M.modePairing X Y y = formPfCross (s.read M X (s.coord y)) (s.read M Y (s.coord y)) /
      (2 * Complex.normSq s.i.areaCoefficient) := by
  let G := M.atlas.frame y
  let T := ((s.basis hy).trans (realFrame G)).toContinuousLinearMap
  let B := s.triple M A u (s.coord y)
  let C := M.limitTriple A u G
  have e (v w : C2) : B 0 ![v,w] = C 0 ![T v,T w] := by
    change M.localTriple A u s.i s.o s.r s.t 0 (s.coord y) ![v,w] = _
    rw [←sol.zoom_fundamental (active hy.2) 0]
    exact s.read_apply M (fun z => M.limitTriple A u (M.atlas.frame z) 0) hy v w
  have d := cross_transform (T:=T) e e
  have l := (div_eq_iff (area_nonzero s.i)).mp (sol.local_gram s.i s.o s.hr s.ht (active hy.2) 0 0)
  have g := (div_eq_iff (area_nonzero G.index)).mp (sol.gram G (M.atlas.frame_active y) 0 0)
  rw [Matrix.one_apply_eq,one_mul] at l g
  change formPfCross (B 0) (B 0) = _ at l
  change formPfCross (C 0) (C 0) = _ at g
  rw [l,g] at d
  rw [cross_transform (T:=T) (s.read_apply M X hy) (s.read_apply M Y hy),d,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (d ▸ area_nonzero s.i))]
  rfl

def PairControl (M : IndependentMarking) (X : Resolved → Two) (C : ℝ) (y : Resolved) : Prop :=
  ∀ w, SmoothCovector w → (M.modePairing X (M.atFrame (exactTest w)) y)^2 ≤ C * M.exactEnergy w y

theorem ModeSite.pair_control (active : s.active M) (sol : M.PointwiseSolution A a K q D H u)
    (h : M.Realizes p σ) (det : M.densityClose)
    {X : Resolved → Two} {F : C2 → Two} (rep : SiteRepresentative s M X F)
    {ρ : ℝ} (lt : ρ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂flatMeasure, y ∈ s.region → s.coord y ∈ closedBall 0 ρ →
      M.PairControl X C y := by
  let S := closedBall (0:C2) ρ
  have hk : IsCompact S := isCompact_closedBall _ _
  have sub : S ⊆ modeBall := closedBall_subset_ball lt
  let P := M.scaledRows s.i s.o s.r s.t
  have sm : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.mpr (M.scaledRows_smooth s.i s.o s.r s.t)
  have ct : Continuous (rowJet P) :=
    sm.continuous.prodMk (sm.fderiv_right (m:=∞) (by simp)).continuous
  have kn : ∀ z ∈ rowJet P '' S, negativeKernel z.1 := by
    rintro _ ⟨x,_,rfl⟩
    exact M.scaledRows_kernel s.i s.o s.hr s.ht x
  obtain ⟨G,gp,get⟩ := scaled_control (hk.image ct) kn
  let R := fun x => capSymbol (fun _ => F x)
  have cr : ContinuousOn R S :=
    capSymbol_regular.continuous.comp_continuousOn
      (continuousOn_pi.mpr (fun _ => rep.1.mono sub))
  obtain ⟨L,bd⟩ := hk.exists_bound_of_continuousOn (f:=R) cr
  let c := 2 * Complex.normSq s.i.areaCoefficient
  have cp : 0 < c := lt_of_le_of_ne (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    (area_nonzero s.i).symm
  refine ⟨(L/(2*c))^2 * (3*G),by positivity,?_⟩
  filter_upwards [rep.ae] with y ey
  intro hy hx w hw
  let x := s.coord y
  let W : SmoothPotentialTriple := ⟨fun _ => w,fun _ => hw⟩
  let U := scaledExact s.i s.o s.r s.t w x
  have eu : ‖U‖^2 ≤ 3*G * M.exactEnergy w y := by
    have e := get M h det s.i s.o s.hr s.ht x (active hy.2) ⟨x,hx,rfl⟩ W
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (chartTriple s.i s.o s.r s.t W x) 0) 2).trans
    apply e.trans
    rw [show s.i.chart.symm (zoom s.o s.r s.t x) = y from s.point_coord hy]
    simp [tripleEnergy,W]
    linarith
  have d : ‖R x U 0‖ ≤ L*‖U‖ := (norm_le_pi_norm _ _).trans
    (((R x).le_opNorm U).trans (mul_le_mul_of_nonneg_right (bd x hx) (norm_nonneg _)))
  rw [ModeSite.pairing active sol _ _ hy,ey hy,ModeSite.read,
    zoomField_test (active hy.2) (M.exact_regular hw)]
  change (formPfCross (F x) U / c)^2 ≤ _
  rw [cross_commute]
  have e : formPfCross U (F x) / c = R x U 0 / (2*c) := by
    change _ = 2 * formPfCross U (F x) / (2*c)
    rw [mul_div_mul_left _ _ two_ne_zero]
  rw [e,div_pow,←sq_abs (R x U 0),←Real.norm_eq_abs,mul_assoc,div_pow]
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) d 2) (sq_nonneg _)).trans
  rw [mul_pow,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left eu (by positivity)

def LocalModeField (M : IndependentMarking) (X : Resolved → Two) :=
  ∀ y, ∃ s : ModeSite, y ∈ s.region ∧ s.active M ∧ ∃ F, SiteRepresentative s M X F

theorem LocalModeField.control {X : Resolved → Two} (loc : LocalModeField M X)
    (sol : M.PointwiseSolution A a K q D H u) (h : M.Realizes p σ) (det : M.densityClose) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂flatMeasure, M.PairControl X C y := by
  classical
  have near (y : Resolved) : ∃ (U : Set Resolved) (C : ℝ), IsOpen U ∧ y ∈ U ∧ 0 ≤ C ∧
      ∀ᵐ z ∂flatMeasure, z ∈ U → M.PairControl X C z := by
    obtain ⟨s,hy,act,F,rep⟩ := loc y
    obtain ⟨ρ,lt,le⟩ := exists_between (mem_ball.mp (show s.coord y ∈ ball 0 (1/2) from hy.2))
    obtain ⟨C,cp,bd⟩ := ModeSite.pair_control act sol h det rep le
    have ct : ContinuousOn s.coord s.region :=
      fun _ hx => (s.coord_continuous hx).continuousWithinAt
    refine ⟨s.region ∩ s.coord ⁻¹' ball 0 ρ,C,ct.isOpen_inter_preimage s.open_region isOpen_ball,
      ⟨hy,lt⟩,cp,?_⟩
    filter_upwards [bd] with z hz
    exact fun e => hz e.1 (ball_subset_closedBall e.2)
  choose U C op mem cp bd using near
  have cov : univ ⊆ ⋃ y, U y := fun y _ => mem_iUnion.mpr ⟨y,mem y⟩
  obtain ⟨S,sub⟩ := isCompact_univ.elim_finite_subcover U op cov
  refine ⟨∑ y ∈ S, C y,Finset.sum_nonneg (fun y _ => cp y),?_⟩
  filter_upwards [ae_all_iff.mpr (fun y : ↥S => bd y.val)] with z hz
  obtain ⟨y,hy,e⟩ := mem_iUnion₂.mp (sub (mem_univ z))
  intro w hw
  exact (hz ⟨y,hy⟩ e w hw).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun i _ => cp i) hy) (M.exactEnergy_nonneg h w z))

end Ricci5.Kummer.Forms.IndependentMarking
