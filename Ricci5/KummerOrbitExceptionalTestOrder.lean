import Ricci5.KummerOrbitExceptionalTrace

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

abbrev TestSequence := ℕ → (C2 → ℝ) → ℝ

def testShift (A : TestSequence) (i : Fin 4) : TestSequence :=
  fun k φ => - A k (jetKernelDir φ (tangentBasis i))

def TestOrder : ℕ → TestSequence → Prop
  | 0, A => ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ φ : C2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (A k φ)^2 ≤ C * ∫ x, φ x ^ 2 ∂windowHaar
  | n+1, A => TestOrder n A ∧ ∀ i, TestOrder n (testShift A i)

variable {A B : TestSequence} {n : ℕ}

theorem TestOrder.base (h : TestOrder n A) : TestOrder 0 A := by
  induction n with
  | zero => exact h
  | succ n ih => rw [TestOrder] at h; exact ih h.1

theorem TestOrder.add (h : TestOrder n A) (g : TestOrder n B) : TestOrder n (A+B) := by
  induction n generalizing A B with
  | zero =>
    rw [TestOrder] at h g ⊢
    obtain ⟨C,cp,c⟩ := h
    obtain ⟨D,dp,d⟩ := g
    refine ⟨2*(C+D),by positivity,fun k φ hs hc => ?_⟩
    simp only [Pi.add_apply]
    nlinarith only [c k φ hs hc,d k φ hs hc,sq_nonneg (A k φ - B k φ)]
  | succ n ih =>
    rw [TestOrder] at h g ⊢
    refine ⟨ih h.1 g.1,fun i => ?_⟩
    rw [show testShift (A+B) i = testShift A i + testShift B i by
      funext k φ; simp [testShift,add_comm]]
    exact ih (h.2 i) (g.2 i)

theorem TestOrder.congr (h : TestOrder n A)
    (e : ∀ k φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → A k φ = B k φ) : TestOrder n B := by
  induction n generalizing A B with
  | zero =>
    rw [TestOrder] at h ⊢
    obtain ⟨C,cp,c⟩ := h
    exact ⟨C,cp,fun k φ hs hc => (e k φ hs hc) ▸ c k φ hs hc⟩
  | succ n ih =>
    rw [TestOrder] at h ⊢
    exact ⟨ih h.1 e,fun i => ih (h.2 i) fun k φ hs hc =>
      congrArg Neg.neg (e k _ (chartDir_smooth hs _) (hc.fderiv_apply ℝ _))⟩

theorem TestOrder.limit (h : TestOrder n A) {f : C2 → ℝ} (mf : MemLp f 2 windowHaar)
    (lim : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun k => A k φ) atTop (𝓝 (∫ x, f x * φ x ∂windowHaar))) :
    ChartOrder n f := by
  induction n generalizing A f with
  | zero => exact mf
  | succ n ih =>
    rw [TestOrder] at h
    rw [ChartOrder]
    refine ⟨ih h.1 mf lim,fun i => ?_⟩
    have base := (h.2 i).base
    rw [TestOrder] at base
    obtain ⟨C,cp,bd⟩ := base
    let v := tangentBasis i
    have est (φ : C2 → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
        (∫ x, f x * fderiv ℝ φ x v ∂windowHaar)^2 ≤ C * ∫ x, φ x ^ 2 ∂windowHaar := by
      apply le_of_tendsto ((lim _ (chartDir_smooth hs v) (hc.fderiv_apply ℝ v)).pow 2)
      filter_upwards with k
      simpa only [testShift,neg_sq] using bd k φ hs hc
    obtain ⟨g,dg,_⟩ := chartDerivative_represent mf v cp est
    refine ⟨g,dg,ih (h.2 i) dg.1 ?_⟩
    intro φ hs hc
    have z := (lim _ (chartDir_smooth hs v) (hc.fderiv_apply ℝ v)).neg
    unfold jetKernelDir at z
    rw [dg.2 φ hs hc,neg_neg] at z
    exact z

end Ricci5.Kummer.Forms.IndependentMarking
