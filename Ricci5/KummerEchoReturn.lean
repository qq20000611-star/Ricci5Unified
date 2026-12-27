import Ricci5.KummerInsertionRead

/-! # Tracking the period in moving affine frames -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

variable {s : ℝ} {H : ℕ → E → C2} {q : C2}
    (h : Profile p z.2 H q)
    (a : Tendsto (fun i => R i / mass w σ δ θ z i) p (𝓝 s)) (k : 0 < s)

include h in
omit [FlatShape] in
theorem location (T : ℝ) (f : Fraction α) :
    Track p T α (fun i y => flat (H i y.2,0)) z (flat (q,0)) := by
  cases h with
  | mk φ d u =>
    exact (((Tracking.const d T α z).prod (Tracking.space (p : Filter ℕ) T z f)).comp
      (u.of_le (by simp))).comp (u:=fun x => flat (x,0)) (by fun_prop)

include a k in
theorem shrinkage : (∀ᶠ i in p, 0 < R i) ∧ Tendsto R p (𝓝 0) := by
  have b := a.mul (collapse w σ δ θ z)
  simp only [mul_zero] at b
  have t : ∀ i, 0 < mass w σ δ θ z i := Rescaling.positive w σ δ θ z
  exact ⟨(a.eventually (lt_mem_nhds k)).mono fun i q =>
    (div_pos_iff_of_pos_right (t i)).mp q,b.congr' (Eventually.of_forall
      fun i => div_mul_cancel₀ _ (t i).ne')⟩

include m a k in
theorem other :
    ∃ v, Mark.Band v ∧ Track p T L.p.α
      (fun i y => (R i ^ 2)⁻¹ • spin w σ δ θ i y) z v := by
  obtain ⟨v,e,f⟩ := track m
  refine ⟨s⁻¹ ^ 2 • v,(Mark.allowed e).rescale (sq_pos_of_pos (inv_pos.mpr k)),
    ((((Tracking.const a T L.p.α z).inv k.ne').pow 2).smul f).congr ?_ rfl⟩
  filter_upwards [joint_fst.eventually (shrinkage a k).1] with y d
  rw [period,smul_smul]
  congr 1
  have u := Rescaling.positive w σ δ θ z y.1
  field_simp

end Ricci5.Echo
