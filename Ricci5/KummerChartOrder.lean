import Ricci5.KummerFirstOrderStrongLocal

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Finite Sobolev orders by iterated L² weak derivatives along the four
real chart directions. No classical derivatives of the unknown are used. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap


def ChartOrder : ℕ → (C2 → ℝ) → Prop
  | 0, f => MemLp f 2 windowHaar
  | n+1, f => ChartOrder n f ∧ ∀ i : Fin 4, ∃ g, ChartWeakDerivative f (tangentBasis i) g ∧
      ChartOrder n g

theorem ChartOrder.previous {n : ℕ} {f : C2 → ℝ} (h : ChartOrder (n+1) f) :
    ChartOrder n f := by rw [ChartOrder] at h; exact h.1

theorem ChartOrder.mem {n : ℕ} {f : C2 → ℝ} (h : ChartOrder n f) :
    MemLp f 2 windowHaar := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.previous

theorem ChartOrder.congr_ae {n : ℕ} {f g : C2 → ℝ} (h : ChartOrder n f)
    (e : f =ᵐ[windowHaar] g) : ChartOrder n g := by
  induction n with
  | zero => exact (memLp_congr_ae e).mp h.mem
  | succ n ih =>
    rw [ChartOrder] at h ⊢
    refine ⟨ih h.1,?_⟩
    intro i
    obtain ⟨u,du,hu⟩ := h.2 i
    refine ⟨u,⟨du.1,?_⟩,hu⟩
    intro φ hs hc
    rw [←du.2 φ hs hc]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx]

theorem ChartOrder.derivative {n : ℕ} {f g : C2 → ℝ} (h : ChartOrder (n+1) f)
    {i : Fin 4} (d : ChartWeakDerivative f (tangentBasis i) g) : ChartOrder n g := by
  rw [ChartOrder] at h
  obtain ⟨u,du,hu⟩ := h.2 i
  exact hu.congr_ae (du.unique_ae d)

theorem ChartWeakDerivative.add {f g u r : C2 → ℝ} {v : C2}
    (h : ChartWeakDerivative f v g) (k : ChartWeakDerivative u v r)
    (hf : MemLp f 2 windowHaar) (hu : MemLp u 2 windowHaar) :
    ChartWeakDerivative (f+u) v (g+r) := by
  refine ⟨h.1.add k.1,?_⟩
  intro φ hs hc
  have mp : MemLp φ 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
  have md := chartDir_L2 hs hc v
  change (∫ x, ((f+u) * (fun z => fderiv ℝ φ z v)) x ∂windowHaar) =
    -(∫ x, ((g+r) * φ) x ∂windowHaar)
  rw [add_mul,add_mul,integral_add' (hf.integrable_mul md) (hu.integrable_mul md),
    integral_add' (h.1.integrable_mul mp) (k.1.integrable_mul mp)]
  simp only [Pi.mul_apply,h.2 φ hs hc,k.2 φ hs hc,neg_add]

theorem ChartOrder.add {n : ℕ} {f g : C2 → ℝ} (h : ChartOrder n f) (k : ChartOrder n g) :
    ChartOrder n (f+g) := by
  induction n generalizing f g with
  | zero => exact h.mem.add k.mem
  | succ n ih =>
    rw [ChartOrder] at h k ⊢
    refine ⟨ih h.1 k.1,?_⟩
    intro i
    obtain ⟨u,du,hu⟩ := h.2 i
    obtain ⟨r,dr,hr⟩ := k.2 i
    exact ⟨u+r,du.add dr h.1.mem k.1.mem,ih hu hr⟩

theorem chartDir_smooth {f : C2 → ℝ} (h : ContDiff ℝ ∞ f) (v : C2) :
    ContDiff ℝ ∞ (jetKernelDir f v) := (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem ChartOrder.mul_smooth {n : ℕ} {f a : C2 → ℝ} (h : ChartOrder n f)
    (ha : ContDiff ℝ ∞ a) (ca : HasCompactSupport a) : ChartOrder n (a*f) := by
  induction n generalizing f a with
  | zero =>
    rw [ChartOrder]
    exact (ha.continuous.memLp_top_of_hasCompactSupport ca windowHaar).mul h.mem
  | succ n ih =>
    rw [ChartOrder] at h ⊢
    refine ⟨ih h.1 ha ca,?_⟩
    intro i
    obtain ⟨u,du,hu⟩ := h.2 i
    exact ⟨_,du.mul_smooth h.1.mem ha ca,
      (ih hu ha ca).add (ih h.1 (chartDir_smooth ha _) (ca.fderiv_apply ℝ _))⟩

theorem chartOrder_smooth {f : C2 → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) : ChartOrder n f := by
  induction n generalizing f with
  | zero => exact hs.continuous.memLp_of_hasCompactSupport hc
  | succ n ih =>
    rw [ChartOrder]
    refine ⟨ih hs hc,?_⟩
    intro i
    refine ⟨jetKernelDir f (tangentBasis i),⟨chartDir_L2 hs hc _,?_⟩,
      ih (chartDir_smooth hs _) (hc.fderiv_apply ℝ _)⟩
    intro φ hp cp
    have mp : MemLp φ 2 windowHaar := hp.continuous.memLp_of_hasCompactSupport cp
    have mf : MemLp f 2 windowHaar := hs.continuous.memLp_of_hasCompactSupport hc
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((chartDir_L2 hs hc _).integrable_mul mp) (mf.integrable_mul (chartDir_L2 hp cp _))
      (mf.integrable_mul mp) (fun x _ => hs.differentiable (by simp) x)
      (fun x _ => hp.differentiable (by simp) x)

theorem chartOrder_sum {ι : Type} [Fintype ι] {n : ℕ} {f : ι → C2 → ℝ}
    (h : ∀ i, ChartOrder n (f i)) : ChartOrder n (fun x => ∑ i, f i x) := by
  classical
  have aux (s : Finset ι) : ChartOrder n (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact chartOrder_smooth contDiff_const .zero _
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a).add ih
  simpa only [←Finset.sum_apply] using aux Finset.univ

end Ricci5.Kummer.Forms.IndependentMarking
