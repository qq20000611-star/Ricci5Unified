import Ricci5.KummerTailDeriv

/-! Exhaustion of an open set in a real chart. Early fields are allowed to be
extended arbitrarily outside their own domains, including at the punctures. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.ChartCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => fderiv ℝ

variable {Ω : Set E} {u : ℕ → E → V} {v : E → V}

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem around_on_along (ho : IsOpen Ω)
    (h : ConvergesAround (fun n (x : Ω) => u n x) (fun x => v x))
    {x : ℕ → E} {p : E} (hp : p∈Ω) (hx : Tendsto x atTop (𝓝 p)) :
    Tendsto (fun n => u n (x n)) atTop (𝓝 (v p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨r,hr,H⟩ := h ⟨p,hp⟩ ε he
  filter_upwards [H,hx.eventually (ho.mem_nhds hp),Metric.tendsto_nhds.mp hx r hr] with n hn inside near
  exact hn ⟨x n,inside⟩ near

omit [NormedSpace ℝ E] [NormedSpace ℝ V] in
theorem extract_open [SecondCountableTopology E] [ProperSpace V] (ne : Ω.Nonempty)
    (u : ℕ → E → V) (hb : ∀ p ∈ Ω, ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n p‖ ≤ C)
    (he : TailEquicontinuous (fun n (x : Ω) => u n x)) :
    ∃ (φ : ℕ → ℕ) (v : E → V), StrictMono φ ∧
      ConvergesAround (fun n (x : Ω) => u (φ n) x) (fun x => v x) := by
  classical
  letI : Nonempty Ω := ne.to_subtype
  obtain ⟨φ,d,hm,H,_,_⟩ := extract_on_tails _ (fun p : Ω => hb p p.property) he
  let v := fun x => if hx : x ∈ Ω then d ⟨x,hx⟩ else 0
  have eq : (fun x : Ω => v x) = d := funext fun x => dif_pos x.property
  exact ⟨φ,v,hm,eq.symm ▸ H⟩

theorem identify_open [CompleteSpace V] (ho : IsOpen Ω)
    {d : E → E →L[ℝ] V}
    (hd : ∀ p ∈ Ω, ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y ∈ ball p r, DifferentiableAt ℝ (u n) y)
    (hv : ConvergesAround (fun n (x : Ω) => u n x) (fun x => v x))
    (hg : ConvergesAround (fun n (x : Ω) => D (u n) x) (fun x => d x))
    {p : E} (hp : p ∈ Ω) : HasFDerivAt v (d p) p := by
  obtain ⟨r,hr,H⟩ := hd p hp
  obtain ⟨φ,hφ,reg⟩ := extraction_of_eventually_atTop H
  have conv : TendstoLocallyUniformlyOn (fun n => D (u (φ n))) d atTop Ω :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr (hg.subseq hφ).locallyUniform
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn (ho.inter isOpen_ball)
    (conv.mono inter_subset_left)
    (fun n z hz => (reg n z hz.2).hasFDerivAt)
    (fun z hz => (hv.subseq hφ).pointwise ⟨z,hz.1⟩) ⟨hp,mem_ball_self hr⟩

end Ricci5.Kummer.ChartCompactness
