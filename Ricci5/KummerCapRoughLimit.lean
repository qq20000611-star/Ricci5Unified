import Ricci5.EguchiHansonRealCoefficients
import Ricci5.KummerCapWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The exceptional limit of a single one-form on the Kummer resolution.
The coordinate law and the decay of the limit are consequences of
the original weighted bound and the cap normalisation. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice

def readReal (v : R) : C2 := (⟨v 0,-v 1⟩,⟨v 2,-v 3⟩)

theorem read_real_cont : Continuous readReal := by
  have h : Continuous (fun v : R => (![v 0,-v 1,v 2,-v 3] : R)) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop
  exact coord.symm.continuous.comp h

theorem read_coeff (u : C2) : readReal (coeff u)=u := by
  apply Prod.ext <;> apply Complex.ext <;> simp [readReal,coeff]

theorem coeff_read (v : R) : coeff (readReal v)=v := by
  funext j
  fin_cases j <;> simp [readReal,coeff]

def realCap (P : BackgroundScale) (δ : ℝ) (u : OneForm) (b : Tip) (i : Bool) : R → R :=
  asReal (capNormal P.a δ u b i)

variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {δ M : ℝ}
  {v : Bool → R → R}

theorem cap_real_conditions (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n))
    (hv : ∀ i x, Tendsto (fun n => realCap (P n) δ (u n) (b n) i x) atTop (𝓝 (v i x))) :
    Overlap v ∧ ∀ i p, lengthSq 1 (v i) p ≤ M*(1+fibreSquare p)^(δ/2) := by
  let w := fun i p => readReal (v i (coord p))
  have h (i p) : Tendsto (fun n => capNormal (P n).a δ (u n) (b n) i p) atTop (𝓝 (w i p)) := by
    simpa only [Function.comp_def,realCap,asReal,ContinuousLinearEquiv.symm_apply_apply,
      read_coeff,w] using read_real_cont.continuousAt.tendsto.comp (hv i (coord p))
  have e : (fun i => asReal (w i)) = v := by
    funext i y
    simp only [asReal,w,ContinuousLinearEquiv.apply_symm_apply,coeff_read]
  rw [← e]
  exact ⟨asReal_overlap (cap_limit_agrees ha h),
    fun i p => (length_affine one_pos (w i) p).le.trans (cap_limit_weight ha hS hb h i p)⟩

theorem cap_rough_zero (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hδ : δ<0) (hb : ∀ n, Bounded (P n) δ M (u n))
    (hv : ∀ i x, Tendsto (fun n => realCap (P n) δ (u n) (b n) i x) atTop (𝓝 (v i x)))
    {r : ℝ} (hr : 0<r) (s : ∀ i j, ContDiff ℝ 2 (fun x => v i x j))
    (e : ∀ i x j, roughOne (fun y => r • gram 1 y) (v i) x j=0) : ∀ i x, v i x=0 := by
  obtain ⟨o,g⟩ := cap_real_conditions ha hS hb hv
  refine rough_zero one_pos (neg_pos.mpr hδ) s o ?_ ⟨M,0,?_⟩
  · intro i x j
    have h := e i x j
    rw [FibreScale.rough hr (gram_positive one_pos x)] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hr.ne')
  · intro i p _
    rw [neg_neg]
    exact g i p

end Ricci5.Kummer.Concentration
