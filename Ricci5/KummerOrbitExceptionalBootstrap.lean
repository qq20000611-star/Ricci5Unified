import Ricci5.KummerOrbitExceptionalSourceStep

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

variable {o : C2} {ρ : ℝ} {P : C2 → WedgeRows} {U : C2 → Two}

theorem cutoff_order_step {n : ℕ} {f χ : C2 → ℝ}
    (hf : ChartOrder n f) (sm : ContDiff ℝ ∞ χ) (cp : HasCompactSupport χ)
    (d : ∀ i, ∃ g h, ChartWeakDerivative f (tangentBasis i) g ∧
      ChartOrder n h ∧ EqOn h g (tsupport χ)) :
    ChartOrder (n+1) (χ*f) := by
  rw [ChartOrder]
  refine ⟨hf.mul_smooth sm cp,fun i => ?_⟩
  obtain ⟨g,h,dg,hh,e⟩ := d i
  refine ⟨_,dg.mul_smooth hf.mem sm cp,?_⟩
  apply ((hh.mul_smooth sm cp).add
    (hf.mul_smooth (chartDir_smooth sm (tangentBasis i)) (cp.fderiv_apply ℝ _))).congr_ae
  filter_upwards with x
  simp only [Pi.add_apply,Pi.mul_apply,chartProductDir,jetKernelDir]
  by_cases hx : x ∈ tsupport χ
  · rw [e hx]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

theorem forced_order (n : ℕ) (hw : WeakPatch (closedBall o ρ) U)
    (reg : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ 2 P x)
    (ell : ∀ x ∈ closedBall o ρ, negativeKernel (P x))
    (high : ∀ x ∈ closedBall o ρ, ContDiffAt ℝ (n+1 : ℕ) P x)
    (src : RowSource (n+1) (closedBall o ρ) P U) :
    InteriorOrder (n+1) o ρ U := by
  induction n generalizing ρ U with
  | zero => exact forced_order_one hw reg ell src
  | succ n ih =>
    have low (x) (hx : x ∈ closedBall o ρ) : ContDiffAt ℝ (n+1 : ℕ) P x :=
      (high x hx).of_le (by norm_cast;omega)
    have prev : RowSource (n+1) (closedBall o ρ) P U := by
      intro j
      obtain ⟨u,hu,e⟩ := src j
      exact ⟨u,hu.previous,e⟩
    have old := ih hw reg ell low prev
    intro r hr L
    obtain ⟨R,rR,Rρ⟩ := exists_between hr.2
    obtain ⟨s,rs,sR⟩ := exists_between rR
    obtain ⟨t,Rt,tρ⟩ := exists_between Rρ
    have inc : closedBall o R ⊆ closedBall o t := closedBall_subset_closedBall Rt.le
    have sub : closedBall o t ⊆ closedBall o ρ := closedBall_subset_closedBall tρ.le
    let _ := two_finite
    let b := Module.finBasis ℝ Two
    obtain ⟨f,hf,eq⟩ := old.components ⟨hr.1.trans (rR.trans Rt),tρ⟩ b
    let χ : ContDiffBump o := ⟨r,s,hr.1,rs⟩
    let η : ContDiffBump o := ⟨R,t,hr.1.trans rR,Rt⟩
    have sc : tsupport (χ : C2 → ℝ) ⊆ closedBall o s := χ.tsupport_eq.subset
    have se : tsupport (η : C2 → ℝ) ⊆ closedBall o t := η.tsupport_eq.subset
    have cc : HasCompactSupport (χ : C2 → ℝ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sc
    have ce : HasCompactSupport (η : C2 → ℝ) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) se
    refine ⟨(χ : C2 → ℝ)*(fun x => L (assembleTwo b f x)),?_,cc.mul_right,?_⟩
    · apply cutoff_order_step (assembleTwo_order b (fun k => (hf k).1) L) χ.contDiff cc
      intro i
      have ex (k) : ∃ g, ChartWeakDerivative (f k) (tangentBasis i) g := by
        have h := (hf k).1
        rw [ChartOrder] at h
        obtain ⟨g,d,_⟩ := h.2 i
        exact ⟨g,d⟩
      choose g dg using ex
      obtain ⟨d,m⟩ := assembleTwo_derivative b (fun k => (hf k).1.mem) dg
      have patch := d.patch m (isCompact_closedBall o R) (inc.trans sub) (eq.mono inc) hw.2
      have source := src.step b high hf dg eq sub η.contDiff ce se
        (V:=closedBall o R) (fun _ hx => η.one_of_mem_closedBall hx)
      have gain := ih patch (fun x hx => reg x (sub (inc hx)))
        (fun x hx => ell x (sub (inc hx))) (fun x hx => low x (sub (inc hx))) source
      obtain ⟨h,hh,_,eh⟩ := gain s ⟨hr.1.trans rs,sR⟩ L
      exact ⟨_,h,d L,hh,eh.mono sc⟩
    · intro x hx
      dsimp only [Pi.mul_apply]
      rw [χ.one_of_mem_closedBall hx,one_mul,eq (inc (closedBall_subset_closedBall rR.le hx))]

end Ricci5.Kummer.Forms.IndependentMarking
