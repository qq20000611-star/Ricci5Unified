import Ricci5.KummerExteriorCalculus

/-! Locally exact real two-forms given by evaluations. This construction keeps
the local primitive and its smoothness in one neighbourhood, so it also works
with different primitives in different charts. -/
noncomputable section
open Filter Topology Function
namespace Ricci5.Kummer.Forms

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev PairField (E : Type*) := E → E → E → ℝ

def LocallyExact (B : PairField E) (x : E) : Prop :=
  ∃ α : One E ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) α y ∧ ∀ u v, B y u v=dOne α y ![u,v]

theorem LocallyExact.congr {B C : PairField E} {x : E} (h : LocallyExact B x) (hc : B =ᶠ[𝓝 x] C) :
    LocallyExact C x := by
  obtain ⟨α,hα⟩ := h
  exact ⟨α,hα.mp (hc.mono fun y hy ha => hy ▸ ha)⟩

def pullPair (f : E → V) (B : PairField V) : PairField E :=
  fun x u v => B (f x) (fderiv ℝ f x u) (fderiv ℝ f x v)

theorem LocallyExact.pull {B : PairField V} {f : E → V} {x : E} (h : LocallyExact B (f x))
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y) : LocallyExact (pullPair f B) x := by
  obtain ⟨α,hα⟩ := h
  refine ⟨pullOne f α,?_⟩
  filter_upwards [hf,hf.self_of_nhds.continuousAt.tendsto.eventually hα] with y hF ha
  exact ⟨pullOne_smoothAt hF ha.1,fun u v => (ha.2 _ _).trans (dOne_pull hF ha.1 u v).symm⟩

theorem locallyExact_dOne {α : One E ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) α) (x : E) :
    LocallyExact (fun y u v => dOne α y ![u,v]) x :=
  ⟨α,Eventually.of_forall fun _ => ⟨h.contDiffAt,fun _ _ => rfl⟩⟩

def bundled (B : PairField E) (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ := by
  classical
  exact if h : LocallyExact B x then dOne h.choose x else 0

theorem bundled_apply {B : PairField E} {x : E} (h : LocallyExact B x) (u v : E) :
    bundled B x ![u,v]=B x u v := by
  simp only [bundled,dif_pos h]
  exact (h.choose_spec.self_of_nhds.2 u v).symm

private theorem bundled_germ {B : PairField E} {x : E} (h : LocallyExact B x) :
    ∃ α : One E ℝ, ContDiffAt ℝ (⊤ : ℕ∞) α x ∧ bundled B =ᶠ[𝓝 x] dOne α := by
  obtain ⟨α,hα⟩ := h
  refine ⟨α,hα.self_of_nhds.1,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hα] with y hy
  have hB : LocallyExact B y := ⟨α,hy⟩
  ext v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,bundled_apply hB,hy.self_of_nhds.2]

theorem LocallyExact.closed {B : PairField E} {x : E} (h : LocallyExact B x) :
    extDeriv (bundled B) x=0 := by
  obtain ⟨α,hα,he⟩ := bundled_germ h
  rw [he.extDeriv_eq,dOne_closed hα]

theorem LocallyExact.smooth {B : PairField E} {x : E} (h : LocallyExact B x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (bundled B) x := by
  obtain ⟨α,hα,he⟩ := bundled_germ h
  exact (dOne_smoothAt hα).congr_of_eventuallyEq he

end Ricci5.Kummer.Forms
