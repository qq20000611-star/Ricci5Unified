import Ricci5.KummerOrbitScaleKernel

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

set_option synthInstance.maxHeartbeats 500000
local instance instScaleInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {P : ι → C2 → CoupledRows} {W X : ι → C2 → ChartTriple}

theorem UniformJetSup.derivative_range {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ι → C2 → E} (bd : UniformJetSup F 1) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ K : Set (C2 →L[ℝ] E), IsCompact K ∧ ∀ i, MapsTo (fderiv ℝ (F i)) (closedBall 0 r) K := by
  obtain ⟨D,_,d⟩ := bd r hr
  refine ⟨_,isCompact_closedBall (0:C2 →L[ℝ] E) (Real.sqrt D),?_⟩
  intro i x hx
  apply mem_closedBall_zero_iff.mpr
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (Real.sqrt_nonneg _)
  intro v hv
  have hs : Short [v] := by simpa [Short] using hv.le
  exact Real.le_sqrt_of_sq_le (d i [v] hs le_rfl x hx)

theorem InteriorSystem.of_rows {L : Set CoupledRows} (cp : IsCompact L)
    (neg : ∀ p ∈ L, coupledNegative p)
    (maps : ∀ i, MapsTo (P i) modeBall L) (bd : UniformJetSup P 1)
    (reg : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (P i) x)
    (cl : ∀ i, RowsClosed (X i)) : InteriorSystem P X := by
  let _ := two_finite
  refine ⟨reg,cl,?_⟩
  intro r hr
  obtain ⟨K,hk,h⟩ := bd.derivative_range hr
  refine ⟨_,cp.prod hk,fun z hz => neg _ hz.1,?_⟩
  intro i x hx
  exact ⟨maps i (closedBall_subset_ball hr.2 hx),h i hx⟩

theorem scale_interior (G : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ι : Type} (W X : ι → C2 → ChartTriple),
      (∀ i x, x ∈ modeBall → W i x + X i x ∈ unitRegion G) →
      (∀ i x, x ∈ modeBall → ‖X i x‖ ≤ ε) →
      (∀ i, RowsClosed (X i)) →
      (∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (W i) x) →
      UniformJetSup W 1 → UniformJetSup X 1 →
      InteriorSystem (fun i x => coupledSymbol (W i x) (X i x)) X := by
  obtain ⟨ε,ep,L,cp,neg,mem⟩ := scale_kernel_compact G
  refine ⟨ε,ep,?_⟩
  intro ι W X unit small cl sw w b
  have p (i : ι) (x) (hx : x ∈ modeBall) :=
    coupledSymbol_smooth.contDiffAt.comp x ((sw i x hx).prodMk ((cl i).reg x hx))
  have cw := w.compact (fun i x hx => (sw i x hx).contDiffWithinAt)
  have cb := b.compact (fun i x hx => ((cl i).reg x hx).contDiffWithinAt)
  have c := (cw.prod cb).post coupledSymbol_smooth
  exact InteriorSystem.of_rows cp neg (fun i x hx => mem _ _ (unit i x hx) (small i x hx))
    (c.sup (fun i x hx => (p i x hx).contDiffWithinAt)) p cl


theorem uniform_scale_estimate (G : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ι : Type} (W X : ι → C2 → ChartTriple) (δ : ι → ℝ) (K : ℝ),
      (∀ i, 0 < δ i) → (∀ i, K * δ i ≤ ε) →
      (∀ i x, x ∈ modeBall → W i x + X i x ∈ unitRegion G) →
      (∀ i, RowsClosed (X i)) →
      (∀ i x, x ∈ modeBall → ∀ n ≤ 4, ‖iteratedFDeriv ℝ n (X i) x‖ ≤ K * δ i) →
      (∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (W i) x) →
      (∀ n, UniformJetSup W n) →
      (∀ n, UniformMass (scaledForcing δ W) n) →
      (∀ i : BallDirections ι, ∀ x ∈ modeBall, ∀ j,
        balanceVariation j (W i.1 x) (X i.1 x) (dirField W i x) (dirField X i x) = 0) →
      ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n, WeightedInterior δ X r n := by
  obtain ⟨ε,ep,sys⟩ := scale_interior G
  refine ⟨ε,ep,?_⟩
  intro ι W X δ K dp db unit cl low sw w src eq
  have bd (i) (x) (hx : x ∈ modeBall) (n) (hn : n ≤ 4) :=
    (low i x hx n hn).trans (db i)
  have small (i) (x) (hx : x ∈ modeBall) : ‖X i x‖ ≤ ε := by
    simpa using bd i x hx 0 (by decide)
  have one : UniformJetSup X 4 := by
    have p := removeWeight_low (δ:=fun _ => 1) (fun _ => one_pos) cl (K:=ε)
      (fun i x hx n hn => by simpa using bd i x hx n hn)
    have idw : removeWeight (fun _ => 1) X = X := by funext i; simp [removeWeight]
    rwa [idw] at p
  have first : UniformJetSup X 1 := by
    intro r hr
    obtain ⟨A,ap,b⟩ := one r hr
    exact ⟨A,ap,fun i l hs hl => b i l hs (by omega)⟩
  have s := sys W X unit small cl sw (w 1) first
  by_cases kp : 0 < K
  · exact weighted_spatial_estimate dp (D:=ε/K)
      (fun i => (le_div_iff₀ kp).mpr (by rw [mul_comm]; exact db i)) s low sw w src eq
  intro r hr n
  have z (i) : EqOn (X i) 0 modeBall := by
    intro x hx
    have b := (low i x hx 0 (by decide)).trans
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt kp) (dp i).le)
    simpa using b
  have e (i j) (x) (hx : x ∈ ball (0:C2) r) : iteratedFDeriv ℝ j (X i) x = 0 := by
    have g := (z i).eventuallyEq_of_mem (isOpen_ball.mem_nhds (ball_subset_ball hr.2.le hx))
    rw [(g.iteratedFDeriv ℝ j).eq_of_nhds]
    simp
  refine ⟨0,le_rfl,?_⟩
  intro i j hj x hx
  exact ⟨by simp [e i j x hx],fun y hy α _ => by simp [e i j x hx,e i j y hy]⟩

end Ricci5.Kummer.Forms.IndependentMarking
