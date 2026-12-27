import Ricci5.KummerOpenDerivative
import Ricci5.KummerOpenEstimates

/-! C² compactness with moving evaluation points in an open domain.
The extraction gives one limit on all components of the domain. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ

variable {Ω : Set E} {u : ℕ → E → V} {v : E → V}

structure OpenC2Limit (Ω : Set E) (u : ℕ → E → V) (v : E → V) : Prop where
  reg : ∀ p ∈ Ω, ContDiffAt ℝ 2 v p
  value : ConvergesAround (fun n (x : Ω) => u n x) (fun x => v x)
  first : ConvergesAround (fun n (x : Ω) => D (u n) x) (fun x => D v x)
  second : ConvergesAround (fun n (x : Ω) => D (D (u n)) x) (fun x => D (D v) x)

theorem OpenC2Limit.subseq (h : OpenC2Limit Ω u v) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    OpenC2Limit Ω (u ∘ φ) v :=
  ⟨h.reg,h.value.subseq hm,h.first.subseq hm,h.second.subseq hm⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem OpenC2Bounds.extract (h : OpenC2Bounds Ω u) (ho : IsOpen Ω) (ne : Ω.Nonempty) :
    ∃ (φ : ℕ → ℕ) (v : E → V), StrictMono φ ∧ OpenC2Limit Ω (u ∘ φ) v := by
  have B : ∀ p ∈ Ω, ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n p‖ ≤ C := by
    intro p hp
    obtain ⟨r,C,α,hr,ha,H⟩ := h p hp
    exact ⟨C,H.mono fun _ hn => hn.1⟩
  obtain ⟨φ,v,hφ,hv⟩ := extract_open ne u B h.equi
  have B₁ : ∀ p ∈ Ω, ∃ C : ℝ, ∀ᶠ n in atTop, ‖D (u (φ n)) p‖ ≤ C := by
    intro p hp
    obtain ⟨r,C,α,hr,ha,H⟩ := (h.subseq hφ) p hp
    exact ⟨C,H.mono fun _ hn => (hn.2 _ (mem_ball_self hr)).2.1⟩
  obtain ⟨ψ,d,hψ,hd⟩ := extract_open ne (fun n => D (u (φ n))) B₁ (h.subseq hφ).equi_deriv
  have H := h.subseq (hφ.comp hψ)
  have hv' := hv.subseq hψ
  have e (p) (hp : p∈Ω) : HasFDerivAt v (d p) p :=
    identify_open ho H.differentiable hv' hd hp
  have B₂ : ∀ p ∈ Ω, ∃ C : ℝ, ∀ᶠ n in atTop, ‖D (D (u (φ (ψ n)))) p‖ ≤ C := by
    intro p hp
    obtain ⟨r,C,α,hr,ha,b⟩ := H p hp
    exact ⟨C,b.mono fun _ hn => (hn.2 _ (mem_ball_self hr)).2.2.1⟩
  obtain ⟨ξ,g,hξ,hg⟩ := extract_open ne (fun n => D (D (u (φ (ψ n))))) B₂ H.equi_second
  have H' := H.subseq hξ
  have e' (p) (hp : p∈Ω) : HasFDerivAt d (g p) p :=
    identify_open ho H'.differentiable_deriv (hd.subseq hξ) hg hp
  have dloc (p) (hp : p∈Ω) : D v =ᶠ[𝓝 p] d :=
    by filter_upwards [ho.mem_nhds hp] with y hy; exact (e y hy).fderiv
  have dg (p) (hp : p∈Ω) : HasFDerivAt (D v) (g p) p :=
    (e' p hp).congr_of_eventuallyEq (dloc p hp)
  have cg : ContinuousOn g Ω := continuousOn_iff_continuous_restrict.mpr hg.continuous
  have cv : ContDiffOn ℝ (1+1) v Ω := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
      ⟨fun p hp => (e p hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
    intro p hp
    exact (contDiffAt_one_iff.mpr ⟨g,Ω,ho.mem_nhds hp,cg,dg⟩).contDiffWithinAt
  refine ⟨(φ ∘ ψ) ∘ ξ,v,(hφ.comp hψ).comp hξ,fun p hp =>
    cv.contDiffAt (ho.mem_nhds hp),hv'.subseq hξ,?_,?_⟩
  · rw [show (fun x : Ω => D v x) = fun x : Ω => d x from
      funext fun x => (e _ x.property).fderiv]
    exact hd.subseq hξ
  · rw [show (fun x : Ω => D (D v) x) = fun x : Ω => g x from
      funext fun x => (dg _ x.property).fderiv]
    exact hg

end Ricci5.Kummer.ChartCompactness
