import Ricci5.KummerOrbitCapControl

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mass_sub_le {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : Continuous χ) {B Z D : C2 → E}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    (hd : ∀ x ∈ K, ContDiffAt ℝ ∞ D x) (he : EqOn D (B-Z) K) :
    massOf K χ D ≤ 2 * massOf K χ B + 2 * massOf K χ Z := by
  have bi := mass_integrable hk hc hb
  have zi := mass_integrable hk hc hz
  unfold massOf
  rw [←integral_const_mul,←integral_const_mul,←integral_add (bi.const_mul 2) (zi.const_mul 2)]
  apply setIntegral_mono_on (mass_integrable hk hc hd)
    ((bi.const_mul _).add (zi.const_mul _)) hk.measurableSet
  intro x hx
  simp only [he hx,Pi.sub_apply,Pi.add_apply]
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (B x) (Z x)) 2
  have z : ‖B x - Z x‖^2 ≤ 2*‖B x‖^2 + 2*‖Z x‖^2 := by
    nlinarith only [e,sq_nonneg (‖B x‖ - ‖Z x‖)]
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (χ x))]


def applyRows (P : C2 → WedgeRows) (Z : C2 → Two) := fun x => P x (Z x)

theorem apply_reg {P : C2 → WedgeRows} {Z : C2 → Two} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (applyRows P Z) x := hp.clm_apply hz

theorem apply_split {P : C2 → WedgeRows} {Z : C2 → Two} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) (v : C2) (l : List C2) :
    jetList (v::l) (applyRows P Z) x =
      jetList l (applyRows P (along v Z)) x + jetList l (applyRows (along v P) Z) x := by
  have g : along v (applyRows P Z) =ᶠ[𝓝 x]
      applyRows P (along v Z) + applyRows (along v P) Z := by
    filter_upwards [(hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hz.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y h k
    have d := (h.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.clm_apply (k.differentiableAt (by simp)).hasFDerivAt).fderiv v
  exact (jet_germ l g).self_of_nhds.trans
    (jet_add l (apply_reg hp (jet_smooth [v] hz)) (apply_reg (jet_smooth [v] hp) hz))

theorem apply_mass {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : Continuous χ) {B : C2 → WedgeRows} {Z : C2 → Two}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {D : ℝ}
    (bound : ∀ a b : List C2, Short a → Short b → a.length + b.length = l.length →
      massOf K χ (applyRows (jetList a B) (jetList b Z)) ≤ D) :
    massOf K χ (jetList l (applyRows B Z)) ≤ 4^l.length * D := by
  induction l generalizing B Z with
  | nil => simpa only [List.length_nil,pow_zero,one_mul,jetList] using
      bound [] [] (by simp [Short]) (by simp [Short]) rfl
  | cons v l ih =>
    obtain ⟨hv,hs⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hl
    have dB := fun x hx => jet_smooth [v] (hb x hx)
    have dZ := fun x hx => jet_smooth [v] (hz x hx)
    have p := ih hb dZ hs (by
      intro a b ha hb' eq
      exact bound a (v::b) ha (hb'.cons hv) (by simp only [List.length_cons];omega))
    have q := ih dB hz hs (by
      intro a b ha hb' eq
      exact bound (v::a) b (ha.cons hv) hb' (by simp [eq,Nat.succ_add]))
    refine (mass_add_le hk hc (fun x hx => jet_smooth l (apply_reg (hb x hx) (dZ x hx)))
      (fun x hx => jet_smooth l (apply_reg (dB x hx) (hz x hx)))
      (fun x hx => jet_smooth (v::l) (apply_reg (hb x hx) (hz x hx)))
      (fun x hx => apply_split (hb x hx) (hz x hx) v l)).trans ?_
    rw [List.length_cons,pow_succ]
    linarith only [p,q]
end Ricci5.Kummer.Forms.IndependentMarking
