import Ricci5.KummerOrbitParameterCompact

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


open scoped Matrix.Norms.Operator

structure ParameterChange (M N : IndependentMarking) (A B : Mat) (δ : ℝ) : Prop where
  atlas : M.atlas = N.atlas
  nonneg : 0 ≤ δ
  gram : ∀ y i j, (M.axisGram A y i j - N.axisGram B y i j)^2 ≤ δ
  rows : ∀ {a : RealCovector}, SmoothCovector a → ∀ y j,
    (M.pairedDerivative a y j - N.pairedDerivative a y j)^2 ≤ δ * N.exactEnergy a y ∧
    ((A *ᵥ M.pairedDerivative a y) j - (B *ᵥ N.pairedDerivative a y) j)^2 ≤ δ * N.exactEnergy a y

theorem BalanceFamily.change_bound {M : Labels → IndependentMarking} {A : Labels → Mat}
    {P : BackgroundScale} {S : Set Labels} (h : BalanceFamily M A P S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ S, ∀ v ∈ S,
      ParameterChange (M u) (M v) (A u) (A v) (C*‖u-v‖^2) := by
  obtain ⟨L,lp,patch⟩ := h.uniform_patch
  let C := L^2 * (1+L)
  have cp : 0 < C := by unfold C;positivity
  refine ⟨C,cp,?_⟩
  intro u hu v hv
  refine ⟨(h.atlas u).trans (h.atlas v).symm,by positivity,?_,?_⟩
  · intro y i j
    obtain ⟨F,hf,bd⟩ := patch y
    let c := fun t => (M t).balanceCoefficients (A t) F.index F.parameter.val
    have eq (t) := ((M t).balance_coefficients_frame (A t) F (by rwa [h.atlas])).1
    have b : ‖c u - c v‖ ≤ L * ‖u-v‖ := (bd u hu).1 v hv
    have p := (norm_le_pi_norm ((c u - c v).2.2 i) j).trans
      ((norm_le_pi_norm (c u - c v).2.2 i).trans
        ((norm_snd_le (c u - c v).2).trans ((norm_snd_le (c u - c v)).trans b)))
    change ‖(c u).2.2 i j - (c v).2.2 i j‖ ≤ _ at p
    unfold c at p
    rw [eq,eq,Real.norm_eq_abs] at p
    have t := pow_le_pow_left₀ (abs_nonneg _) p 2
    rw [sq_abs,mul_pow] at t
    exact t.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg L) (by linarith : 1 ≤ 1+L)) (sq_nonneg _))
  · intro a ha y j
    obtain ⟨F,hf,bd⟩ := patch y
    let c := fun t => (M t).balanceCoefficients (A t) F.index F.parameter.val
    let X := exactTest a F.index F.parameter.val
    have eq (t) : (c t).1 X = (M t).pairedDerivative a y ∧
        (c t).2.1 X = A t *ᵥ (M t).pairedDerivative a y :=
      ((M t).balance_coefficients_frame (A t) F (by rwa [h.atlas])).2 a ha
    have b : ‖c u - c v‖ ≤ L * ‖u-v‖ := (bd u hu).1 v hv
    have aux (D : WedgeRows) (d : ‖D‖ ≤ L * ‖u-v‖) :
        (D X j)^2 ≤ C * ‖u-v‖^2 * (M v).exactEnergy a y := by
      have p := (norm_le_pi_norm (D X) j).trans ((D.le_opNorm X).trans
        (mul_le_mul_of_nonneg_right d (norm_nonneg _)))
      rw [Real.norm_eq_abs] at p
      have t := pow_le_pow_left₀ (abs_nonneg _) p 2
      rw [sq_abs,mul_pow] at t
      obtain ⟨_,_,real,_⟩ := h.data v hv
      have nn := (M v).exactEnergy_nonneg real a y
      apply t.trans
      apply (mul_le_mul_of_nonneg_left ((bd v hv).2 a ha) (sq_nonneg _)).trans
      unfold C
      nlinarith only [show 0 ≤ L^2 * ‖u-v‖^2 * (M v).exactEnergy a y by positivity]
    rw [←(eq u).2,←(eq v).2,←(eq u).1,←(eq v).1]
    exact ⟨aux (c u - c v).1 ((norm_fst_le _).trans b),
      aux (c u - c v).2.1 ((norm_fst_le _).trans ((norm_snd_le _).trans b))⟩


variable {M N : IndependentMarking} {A B : Mat} {δ : ℝ} {p q : Labels} {s t : Tip → Bool}

theorem ParameterChange.energy (c : ParameterChange M N A B δ) (small : δ ≤ 1/24)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    {a : RealCovector} (ha : SmoothCovector a) (y : Resolved) :
    M.exactEnergy a y ≤ 10 * N.exactEnergy a y := by
  have row : M.rowEnergy a y ≤ 2 * N.rowEnergy a y + 6 * (δ * N.exactEnergy a y) := by
    have e (j) : M.pairedDerivative a y j ^ 2 ≤ 2 * N.pairedDerivative a y j ^ 2 +
        2 * (δ * N.exactEnergy a y) := by
      nlinarith only [(c.rows ha y j).1,sq_nonneg (M.pairedDerivative a y j - 2*N.pairedDerivative a y j)]
    simp only [rowEnergy,dotProduct,Fin.sum_univ_three]
    linarith only [e 0,e 1,e 2]
  have eq : M.exactSquare a y = N.exactSquare a y := by
    unfold exactSquare testMoment
    rw [c.atlas]
  have h := M.energy_split hm ha y
  rw [eq,←N.energy_split hn ha y] at h
  have dn' := (N.energy_window hn a y (dn y) le_rfl).1
  have dm' := (M.energy_window hm a y (dm y) le_rfl).2
  have r := mul_le_mul_of_nonneg_right small (N.exactEnergy_nonneg hn a y)
  unfold exactEnergy at *
  linarith only [r,row,h,dn',dm',(N.energy_signs hn a y).1,(N.energy_signs hn a y).2]

theorem ParameterChange.triple (c : ParameterChange M N A B δ) (small : δ ≤ 1/24)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    (a : SmoothPotentialTriple) (y : Resolved) :
    M.tripleEnergy a.val y ≤ 10 * N.tripleEnergy a.val y := by
  rw [tripleEnergy,tripleEnergy,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => c.energy small hm hn dm dn (a.property i) y

end Ricci5.Kummer.Forms.IndependentMarking
