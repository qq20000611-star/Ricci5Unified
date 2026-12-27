import Ricci5.KummerTailC2

/-! A single subsequence for the function, its derivative and its
Hessian. Both derivatives are identified on each fixed subdomain. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ


structure TailC2Limit (u : ℕ → E → V) (v : E → V) : Prop where
  reg : ContDiff ℝ 2 v
  value : ConvergesAround u v
  first : ConvergesAround (fun n => D (u n)) (D v)
  second : ConvergesAround (fun n => D (D (u n))) (D (D v))

theorem TailC2Limit.subseq {u : ℕ → E → V} {v : E → V}
    (h : TailC2Limit u v) {φ : ℕ → ℕ} (hm : StrictMono φ) :
    TailC2Limit (u ∘ φ) v :=
  ⟨h.reg,h.value.subseq hm,h.first.subseq hm,h.second.subseq hm⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem TailC2Bounds.extract {u : ℕ → E → V} (h : TailC2Bounds u) :
    ∃ (φ : ℕ → ℕ) (v : E → V), StrictMono φ ∧ TailC2Limit (u ∘ φ) v := by
  have B : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n p‖ ≤ C := by
    intro p
    obtain ⟨r,C,α,hr,ha,H⟩ := h p
    exact ⟨C,H.mono fun _ hn => hn.1⟩
  obtain ⟨φ,v,hφ,hv,_,_⟩ := extract_on_tails u B h.equi
  have B₁ : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop, ‖D (u (φ n)) p‖ ≤ C := by
    intro p
    obtain ⟨r,C,α,hr,ha,H⟩ := (h.subseq hφ) p
    exact ⟨C,H.mono fun _ hn => (hn.2 _ (mem_ball_self hr)).2.1⟩
  obtain ⟨ψ,d,hψ,hd,_,_⟩ := extract_on_tails (fun n => D (u (φ n))) B₁ (h.subseq hφ).equi_deriv
  have H := h.subseq (hφ.comp hψ)
  have hv' := hv.subseq hψ
  have e : ∀ p, HasFDerivAt v (d p) p := H.differentiable.identify hv' hd
  have Id : D v = d := funext fun p => (e p).fderiv
  have B₂ : ∀ p, ∃ C : ℝ, ∀ᶠ n in atTop, ‖D (D (u (φ (ψ n)))) p‖ ≤ C := by
    intro p
    obtain ⟨r,C,α,hr,ha,b⟩ := H p
    exact ⟨C,b.mono fun _ hn => (hn.2 _ (mem_ball_self hr)).2.2.1⟩
  obtain ⟨ξ,g,hξ,hg,_,_⟩ := extract_on_tails (fun n => D (D (u (φ (ψ n))))) B₂ H.equi_second
  have H' := H.subseq hξ
  have e' : ∀ p, HasFDerivAt d (g p) p := H'.differentiable_deriv.identify (hd.subseq hξ) hg
  have Id' : D d = g := funext fun p => (e' p).fderiv
  refine ⟨(φ ∘ ψ) ∘ ξ,v,(hφ.comp hψ).comp hξ,?_,hv'.subseq hξ,?_,?_⟩
  · change ContDiff ℝ (1+1) v
    refine contDiff_succ_iff_fderiv.mpr ⟨fun p => (e p).differentiableAt,by simp,?_⟩
    rw [Id]
    exact contDiff_one_iff_fderiv.mpr ⟨fun p => (e' p).differentiableAt,Id'.symm ▸ hg.continuous⟩
  · rw [Id]
    exact hd.subseq hξ
  · rw [Id,Id']
    exact hg

end Ricci5.Kummer.ChartCompactness
