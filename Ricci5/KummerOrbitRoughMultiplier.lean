import Ricci5.KummerOrbitRoughProduct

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


theorem ChartOrder.mul_balanced {n a b : ℕ} {f g : C2 → ℝ}
    (hf : ChartOrder n f) (hg : ChartOrder n g)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (sf : ContDiff ℝ a f) (sg : ContDiff ℝ b g) (size : n ≤ a+b+1) :
    ChartOrder n (f*g) := by
  induction n generalizing f g a b with
  | zero => exact (sf.continuous.memLp_top_of_hasCompactSupport cf _).mul hg.mem
  | succ n ih =>
    have step {p q : ℕ} {u w : C2 → ℝ} (hu : ChartOrder (n+1) u) (hw : ChartOrder (n+1) w)
        (cu : HasCompactSupport u) (cw : HasCompactSupport w)
        (su : ContDiff ℝ (p+1 : ℕ) u) (sw : ContDiff ℝ q w) (le : n ≤ p+q+1) :
        ChartOrder (n+1) (u*w) := by
      rw [ChartOrder]
      refine ⟨ih hu.previous hw.previous cu cw su sw (by omega),?_⟩
      intro i
      let v := tangentBasis i
      have du := chart_weak_cOne (su.of_le (by norm_cast;omega)) cu v
      have dsu : ContDiff ℝ p (jetKernelDir u v) :=
        (su.fderiv_right (m:=p) (by simp)).clm_apply contDiff_const
      have lo := ih (hu.derivative (i:=i) du) hw.previous (cu.fderiv_apply ℝ _) cw dsu sw le
      obtain ⟨z,dz,_⟩ := (show ∃ z, ChartWeakDerivative w v z ∧ ChartOrder n z by
        rw [ChartOrder] at hw
        exact hw.2 i)
      have ex : ∃ y, ChartWeakDerivative w v y ∧ ChartOrder n (u*y) := by
        cases q with
        | zero =>
          obtain ⟨y,dy,sub⟩ := dz.support_rep
          have cy := cw.isCompact.of_isClosed_subset (isClosed_tsupport _) sub
          exact ⟨y,dy,(hw.derivative (i:=i) dy).mul_finite cy (su.of_le (by norm_cast)) cu⟩
        | succ q =>
          have dw := chart_weak_cOne (sw.of_le (by norm_cast;omega)) cw v
          have dsw : ContDiff ℝ q (jetKernelDir w v) :=
            (sw.fderiv_right (m:=q) (by simp)).clm_apply contDiff_const
          exact ⟨_,dw,ih hu.previous (hw.derivative (i:=i) dw) cu (cw.fderiv_apply ℝ _) su dsw (by omega)⟩
      obtain ⟨y,dy,hy⟩ := ex
      exact ⟨_,dy.mul_continuous du sw.continuous cw su.continuous cu,hy.add lo⟩
    cases a with
    | succ a => exact step hf hg cf cg sf sg (by omega)
    | zero =>
      cases b with
      | succ b =>
        rw [mul_comm]
        exact step hg hf cg cf sg sf (by omega)
      | zero =>
        obtain rfl : n = 0 := by omega
        rw [ChartOrder] at hf hg ⊢
        refine ⟨ih hf.1 hg.1 cf cg sf sg (by omega),?_⟩
        intro i
        obtain ⟨u,du,_⟩ := hf.2 i
        obtain ⟨v,dv,_⟩ := hg.2 i
        have d := dv.mul_continuous du sg.continuous cg sf.continuous cf
        exact ⟨_,d,d.1⟩

theorem ChartOrder.mul_two {n : ℕ} {f a : C2 → ℝ}
    (hf : ChartOrder n f) (ha : ChartOrder n a) (cf : HasCompactSupport f)
    (ca : HasCompactSupport a) (sa : ContDiff ℝ 2 a) : ChartOrder n (a*f) := by
  by_cases h : n ≤ 2
  · exact hf.mul_finite cf (sa.of_le (by exact_mod_cast h)) ca
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  obtain ⟨g,sg,e⟩ := hf.representative cf
  have cg : HasCompactSupport g := by
    apply HasCompactSupport.intro cf.isCompact
    have op := (isClosed_tsupport f).isOpen_compl
    have z : g =ᵐ[windowHaar.restrict (tsupport f)ᶜ] (fun _ => (0:ℝ)) :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae e) (ae_restrict_of_forall_mem op.measurableSet
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx))
    exact Measure.eqOn_open_of_ae_eq z op sg.continuous.continuousOn continuousOn_const
  have p := ha.mul_balanced (hf.congr_ae e.symm) ca cg (a:=2) sa sg (by omega)
  exact p.congr_ae (EventuallyEq.rfl.mul e)

end Ricci5.Kummer.Forms.IndependentMarking
