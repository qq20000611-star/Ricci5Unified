import Ricci5.KummerCollarBranch

/-! # Smooth variation on the punctured affine patch -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {D : E → Spin →L[ℝ] Spin}

omit [FlatShape] in
theorem pull_smooth {M : E → Tensor} {L : E → C2 →L[ℝ] C2}
    (m : ContDiffAt ℝ ∞ M p₀) (l : ContDiffAt ℝ ∞ L p₀) :
    ContDiffAt ℝ ∞ (fun y => pull (M y) (L y)) p₀ := by
  apply linear_smooth
  intro x
  exact (m.clm_apply (l.clm_apply (contDiffAt_const (c:=x)))).clm_comp l

theorem regular_smooth (h : Band (f p₀)) (m : (A p₀).2 ≠ 0) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (S : ℝ) (i : Bool) :
    ContDiffAt ℝ ∞ (fun z => cap S i (f z) (A z)) p₀ ∧
    ContDiffAt ℝ ∞ (fun z => capShift S i (f z) (A z)) p₀ := by
  let L := capLift i (A p₀).2
  have j : ContDiffAt ℝ ∞ L (A p₀) :=
    ((capLift_analytic i m).restrict_scalars ℝ).of_le le_top
  have u := base_lead i m
  have r : ContDiffAt ℝ ∞ (encodeFlat i) (L (A p₀)) :=
    ((encode_analytic i u).restrict_scalars ℝ).of_le le_top
  have c : Continuous (lead i) := by cases i; exact continuous_fst; exact continuous_snd
  have b : ∀ᶠ y in 𝓝 p₀, cap S i (f y) (A y) =
        pull (metric S (f y) (L (A y))) (fderiv ℝ L (A y)) ∧
      capShift S i (f y) (A y) = (fderiv ℝ (encodeFlat i) (L (A y))).comp
        (liftMap S (f y) (L (A y))) := by
    filter_upwards [a.continuousAt.eventually h.nearby,
      d.continuousAt.eventually (lift_encode_germ i m m).eventually_nhds,
      d.continuousAt.eventually ((j.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).eventually (by simp)),
      (c.continuousAt.comp (j.comp p₀ d).continuousAt).eventually_ne u] with y l e q v
    exact branch v e (q.differentiableAt one_ne_zero) l S
  have y : 0 < flatNorm (L (A p₀)) := by
    unfold L
    rw [lift_norm i m m]; exact radiusSq_pos m
  obtain ⟨g,k⟩ := smooth h y a (j.comp p₀ d) S
  exact ⟨(pull_smooth g ((j.fderiv_right (m:=∞) (by simp)).comp p₀ d)).congr_of_eventuallyEq
      (b.mono fun _ r => r.1),
    (((r.fderiv_right (m:=∞) (by simp)).comp p₀ (j.comp p₀ d)).clm_comp k).congr_of_eventuallyEq
      (b.mono fun _ r => r.2)⟩

end Ricci5.Collar
