import Ricci5.KummerOrbitJet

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


def Short (l : List C2) : Prop := ∀ v ∈ l, ‖v‖ ≤ 1

theorem Short.cons {l : List C2} {v : C2} (h : Short l) (hv : ‖v‖ ≤ 1) :
    Short (v :: l) := by
  simpa [Short] using And.intro hv h

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def massOf (K : Set C2) (χ : C2 → ℝ) (B : C2 → E) :=
  ∫ x in K, (χ x)^2 * ‖B x‖^2 ∂windowHaar

theorem mass_integrable {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : Continuous χ) {B : C2 → E} (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) :
    IntegrableOn (fun x => (χ x)^2 * ‖B x‖^2) K windowHaar :=
  ContinuousOn.integrableOn_compact hk fun x hx =>
    ((hc.continuousAt.pow 2).mul ((hb x hx).continuousAt.norm.pow 2)).continuousWithinAt

theorem mass_add_le {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : Continuous χ) {B Z D : C2 → E}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    (hd : ∀ x ∈ K, ContDiffAt ℝ ∞ D x) (he : EqOn D (B+Z) K) :
    massOf K χ D ≤ 2 * massOf K χ B + 2 * massOf K χ Z := by
  have bi := mass_integrable hk hc hb
  have zi := mass_integrable hk hc hz
  unfold massOf
  rw [←integral_const_mul,←integral_const_mul,←integral_add (bi.const_mul 2) (zi.const_mul 2)]
  apply setIntegral_mono_on (mass_integrable hk hc hd)
    ((bi.const_mul _).add (zi.const_mul _)) hk.measurableSet
  intro x hx
  simp only [he hx,Pi.add_apply]
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B x) (Z x)) 2
  have z : ‖B x + Z x‖^2 ≤ 2*‖B x‖^2 + 2*‖Z x‖^2 := by
    nlinarith only [e,sq_nonneg (‖B x‖ - ‖Z x‖)]
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg (χ x))]

def bilField (W : E →L[ℝ] E →L[ℝ] F) (B Z : C2 → E) := fun x => W (B x) (Z x)

theorem bil_reg (W : E →L[ℝ] E →L[ℝ] F) {B Z : C2 → E} {x : C2}
    (hb : ContDiffAt ℝ ∞ B x) (hz : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (bilField W B Z) x :=
  (W.contDiff.contDiffAt.comp x hb).clm_apply hz

theorem bil_split (W : E →L[ℝ] E →L[ℝ] F) {B Z : C2 → E} {x : C2}
    (hb : ContDiffAt ℝ ∞ B x) (hz : ContDiffAt ℝ ∞ Z x) (v : C2) (l : List C2) :
    jetList (v::l) (bilField W B Z) x =
      jetList l (bilField W B (along v Z)) x + jetList l (bilField W (along v B) Z) x := by
  have g : along v (bilField W B Z) =ᶠ[𝓝 x]
      bilField W B (along v Z) + bilField W (along v B) Z := by
    filter_upwards [(hb.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hz.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y h k
    have d := W.hasFDerivAt.comp y (h.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.clm_apply (k.differentiableAt (by simp)).hasFDerivAt).fderiv v
  exact (jet_germ l g).self_of_nhds.trans
    (jet_add l (bil_reg W hb (jet_smooth [v] hz)) (bil_reg W (jet_smooth [v] hb) hz))

theorem bil_mass (W : E →L[ℝ] E →L[ℝ] F) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : Continuous χ) {B Z : C2 → E}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {D : ℝ}
    (bound : ∀ a b : List C2, Short a → Short b → a.length + b.length = l.length →
      massOf K χ (bilField W (jetList a B) (jetList b Z)) ≤ D) :
    massOf K χ (jetList l (bilField W B Z)) ≤ 4^l.length * D := by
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
    refine (mass_add_le hk hc (fun x hx => jet_smooth l (bil_reg W (hb x hx) (dZ x hx)))
      (fun x hx => jet_smooth l (bil_reg W (dB x hx) (hz x hx)))
      (fun x hx => jet_smooth (v::l) (bil_reg W (hb x hx) (hz x hx)))
      (fun x hx => bil_split W (hb x hx) (hz x hx) v l)).trans ?_
    rw [List.length_cons,pow_succ]
    linarith only [p,q]
end

end Ricci5.Kummer.Forms.IndependentMarking
