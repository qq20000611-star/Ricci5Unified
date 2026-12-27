import Ricci5.KummerOrbitParameterChange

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


variable {M N : IndependentMarking} {A B : Mat} {δ : ℝ} {p q : Labels} {s t : Tip → Bool}

variable {g f : GaugeMetric} {a b u v : SmoothPotentialTriple}

theorem ParameterChange.linear_error (c : ParameterChange M N A B δ)
    (hn : N.Realizes q t) (bn : B * intersection q * Bᵀ = 1)
    (eb : N.SolvesBalanceStep f B b v) (y : Resolved)
    (hv : N.tripleEnergy v.val y ≤ 1) (i j : Fin 3) :
    (M.linearRows A v.val y i j - M.gramForcing A b.val y i j)^2 ≤ 3*δ := by
  have bnd : N.exactEnergy (v.val i) y ≤ 1 :=
    (Finset.single_le_sum (f:=fun k => N.exactEnergy (v.val k) y)
      (fun k _ => N.exactEnergy_nonneg hn _ _) (Finset.mem_univ i)).trans hv
  have e : (M.linearRows A v.val y i j - N.linearRows B v.val y i j)^2 ≤ δ := by
    rw [M.linearRows_eq,N.linearRows_eq]
    exact (c.rows (v.property i) y j).2.trans (mul_le_of_le_one_right c.nonneg bnd)
  have same : M.quadraticRows b.val y = N.quadraticRows b.val y := by
    unfold quadraticRows testMoment
    rw [c.atlas]
  have eq : M.linearRows A v.val y i j - M.gramForcing A b.val y i j =
      (M.linearRows A v.val y i j - N.linearRows B v.val y i j) +
      (M.axisGram A y i j - N.axisGram B y i j)/2 := by
    rw [eb.linear bn]
    simp only [gramForcing,same,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    ring
  rw [eq]
  nlinarith only [e,c.gram y i j,c.nonneg,
    sq_nonneg (M.linearRows A v.val y i j - N.linearRows B v.val y i j -
      (M.axisGram A y i j - N.axisGram B y i j)/2)]

theorem ParameterChange.row_step (c : ParameterChange M N A B δ)
    (hm : M.Realizes p s) (hn : N.Realizes q t)
    (am : A * intersection p * Aᵀ = 1) (bn : B * intersection q * Bᵀ = 1)
    (ea : M.SolvesBalanceStep g A a u) (eb : N.SolvesBalanceStep f B b v)
    (y : Resolved) (hv : N.tripleEnergy v.val y ≤ 1) (i : Fin 3) :
    M.rowEnergy ((v.val-u.val) i) y ≤ ∑ j,
      (M.exactEnergy ((b.val-a.val) i) y * M.exactEnergy (b.val j) y +
        M.exactEnergy (a.val i) y * M.exactEnergy ((b.val-a.val) j) y + 6*δ) := by
  let w := M.pairedDerivative ((v.val-u.val) i) y
  have r : A * (intersection p * Aᵀ) = 1 := (mul_assoc _ _ _).symm.trans am
  have l : A⁻¹ * A = 1 := by rw [Matrix.inv_eq_right_inv r];exact mul_eq_one_comm.mp r
  have h := normalizer_inverse_nonexpansive am (A *ᵥ w)
  rw [mulVec_mulVec,l,one_mulVec] at h
  apply h.trans
  have eq : A *ᵥ w = M.linearRows A v.val y i - M.gramForcing A a.val y i := by
    unfold w
    rw [Pi.sub_apply,M.pairedDerivative_sub (v.property i) (u.property i),Pi.sub_apply,
      Matrix.mulVec_sub,←M.linearRows_eq,←M.linearRows_eq,ea.linear am]
  rw [eq,dotProduct]
  apply Finset.sum_le_sum
  intro j _
  simp only [Pi.sub_apply,←sq]
  have z := M.gramForcing_energy_difference hm A a b y i j
  simp only [Pi.sub_apply] at z
  nlinarith only [z,c.linear_error hn bn eb y hv i j,
    sq_nonneg (M.linearRows A v.val y i j - 2*M.gramForcing A b.val y i j +
      M.gramForcing A a.val y i j)]


theorem ParameterChange.triple_step (c : ParameterChange M N A B δ) (small : δ ≤ 1/24)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    (am : A * intersection p * Aᵀ = 1) (bn : B * intersection q * Bᵀ = 1)
    (ea : M.SolvesBalanceStep g A a u) (eb : N.SolvesBalanceStep f B b v)
    (y : Resolved) (ha : M.tripleEnergy a.val y ≤ 1/64)
    (hb : N.tripleEnergy b.val y ≤ 1/64) (hv : N.tripleEnergy v.val y ≤ 1) :
    M.tripleRowEnergy (v.val-u.val) y ≤ 3/16 * M.tripleEnergy (b.val-a.val) y + 54*δ := by
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => c.row_step hm hn am bn ea eb y hv i).trans
  have bd : M.tripleEnergy b.val y + M.tripleEnergy a.val y ≤ 3/16 := by
    linarith only [ha,hb,c.triple small hm hn dm dn b y]
  calc
    _ = M.tripleEnergy (b.val-a.val) y * M.tripleEnergy b.val y +
        M.tripleEnergy a.val y * M.tripleEnergy (b.val-a.val) y + 54*δ := by
      simp only [tripleEnergy,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bd
                          (M.tripleEnergy_nonneg hm (b.val-a.val) y)]

theorem ParameterChange.energy_step (c : ParameterChange M N A B δ) (small : δ ≤ 1/24)
    (hm : M.Realizes p s) (hn : N.Realizes q t) (dm : M.densityClose) (dn : N.densityClose)
    (am : A * intersection p * Aᵀ = 1) (bn : B * intersection q * Bᵀ = 1)
    (ea : M.SolvesBalanceStep g A a u) (eb : N.SolvesBalanceStep f B b v)
    (ha : ∀ y, M.tripleEnergy a.val y ≤ 1/64)
    (hb : ∀ y, N.tripleEnergy b.val y ≤ 1/64) (hv : ∀ y, N.tripleEnergy v.val y ≤ 1) :
    M.energyGap v u ≤ 3/4 * M.energyGap b a + 216 * flatMeasure.real univ * δ := by
  have hi := (M.energyGap_integrable hm b a).const_mul (3/16:ℝ)
  have hk : Integrable (fun _ : Resolved => 54 * δ) flatMeasure := integrable_const _
  have le := integral_mono ((M.rowGap_cont v u).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (hi.add hk)
    (fun y => c.triple_step small hm hn dm dn am bn ea eb y (ha y) (hb y) (hv y))
  simp only [Pi.add_apply] at le
  rw [integral_add hi hk,integral_const_mul,integral_const,smul_eq_mul] at le
  apply (M.energyGap_le_rows hm dm v u).trans
  unfold energyGap
  linarith only [le]

end Ricci5.Kummer.Forms.IndependentMarking
