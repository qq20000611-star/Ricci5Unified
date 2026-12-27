import Ricci5.KummerOrbitRoughStep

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


set_option synthInstance.maxHeartbeats 160000
local instance instRoughAffineTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup
variable {o : C2} {ρ r : ℝ} {n : ℕ} {X W V Y : C2 → ChartTriple}

theorem TripleOrder.affine (h : TripleOrder n o ρ X) (hr : r ∈ Ioo (0:ℝ) ρ)
    {F : C2 → ℝ} (L : C2 → ChartTriple →L[ℝ] ℝ) (R : C2 → ℝ)
    (sm : ∀ B, ContDiff ℝ ∞ (fun x => L x B)) (sr : ContDiff ℝ ∞ R)
    (eq : ∀ x ∈ closedBall o r, F x = L x (X x) + R x) :
    ∃ f, ChartOrder n f ∧ HasCompactSupport f ∧ EqOn f F (closedBall o r) := by
  let _ := two_finite
  let b := Module.finBasis ℝ ChartTriple
  obtain ⟨f,hf,ef⟩ := h.components hr b
  let χ : ContDiffBump o := ⟨r,ρ,hr.1,hr.2⟩
  have cc : HasCompactSupport (χ : C2 → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) χ.tsupport_eq.subset
  let a := fun k => (χ : C2 → ℝ) * (fun x => L x (b k))
  have ha (k) : ChartOrder n (a k*f k) :=
    (hf k).1.mul_smooth (χ.contDiff.mul (sm (b k))) cc.mul_right
  have cp : HasCompactSupport (fun x => ∑ k, (a k*f k) x) := by
    apply HasCompactSupport.intro cc.isCompact
    intro x hx
    simp [a,image_eq_zero_of_notMem_tsupport hx]
  have t := chartOrder_smooth (χ.contDiff.mul sr) cc.mul_right n
  refine ⟨_,(chartOrder_sum ha).add t,cp.add cc.mul_right,?_⟩
  intro x hx
  rw [eq x hx,←ef hx]
  simp only [Pi.add_apply,Pi.mul_apply,a,χ.one_of_mem_closedBall hx,one_mul,assembleTriple,
    map_sum,map_smul,smul_eq_mul,mul_comm (f _ x)]

theorem TripleOrder.symbol (h : TripleOrder n o ρ X) (hr : r ∈ Ioo (0:ℝ) ρ)
    (sw : ContDiff ℝ ∞ W) :
    RoughRows n (closedBall o r) (fun x => coupledSymbol (W x) (X x)) := by
  intro B j
  let C := crossRow j.1
  let l : Period →L[ℝ] ℝ := ContinuousLinearMap.proj j.2
  let L := l.comp ((2:ℝ)⁻¹ • (C B + C.flip B))
  exact h.affine hr (fun _ => L) (fun x => C B (W x) j.2) (fun _ => contDiff_const)
    (l.contDiff.comp ((C B).contDiff.comp sw)) (fun x _ => by
      change C B (W x) j.2 + _ = _ + _
      exact add_comm _ _)

theorem TripleOrder.source (h : TripleOrder n o ρ X) (hr : r ∈ Ioo (0:ℝ) ρ)
    (sw : ContDiff ℝ ∞ W) (sv : ContDiff ℝ ∞ V)
    (eq : ∀ x ∈ closedBall o ρ, ∀ j, balanceVariation j (W x) (X x) (V x) (Y x) = 0) :
    TripleSource n (closedBall o r) (fun x => coupledSymbol (W x) (X x)) Y := by
  intro j
  let C := crossRow j.1
  let l : Period →L[ℝ] ℝ := ContinuousLinearMap.proj j.2
  let L := fun x => -(l.comp (C.flip (V x)))
  let R := fun x => -(l ((2:ℝ)⁻¹ • (C (V x) (W x) + C (W x) (V x))))
  apply h.affine hr L R
  · intro B
    exact (l.contDiff.comp ((C B).contDiff.comp sv)).neg
  · have cr : ContDiff ℝ ∞ (fun Z => crossRow j.1 Z) := by
      exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=ChartTriple) (F:=ChartTriple →L[ℝ] Period) (crossRow j.1)
    have a := (cr.comp sv).clm_apply sw
    have b := (cr.comp sw).clm_apply sv
    have c := ((a.add b).const_smul (2:ℝ)⁻¹)
    have d := (l.contDiff.comp c).neg
    exact d
  · intro x hx
    have z := congrFun (eq x (closedBall_subset_closedBall hr.2.le hx) j.1) j.2
    rw [coupledSymbol_apply]
    change balanceVariation j.1 (W x) (X x) 0 (Y x) j.2 =
      -(crossRow j.1 (X x) (V x) j.2) + -((2:ℝ)⁻¹ •
        (crossRow j.1 (V x) (W x) + crossRow j.1 (W x) (V x))) j.2
    simp only [balanceVariation,map_zero,_root_.zero_apply,Pi.zero_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] at z ⊢
    linarith only [z]

end Ricci5.Kummer.Forms.IndependentMarking
