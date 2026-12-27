import Ricci5.KummerMarkedFieldLimits
import Ricci5.EguchiHansonC1Rigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exclusion of the marked cap alternative for rescaled one-forms on the
Kummer K3. All hypotheses concern the original sequence. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular ChartCompactness

/-- No normalized sequence with globally bounded negative weight, bounded
physical residual Hölder seminorm and vanishing cap rows can concentrate
at a bounded position in the rescaled Eguchi–Hanson cap. -/
theorem exclude_marked_cap {P : ℕ → BackgroundScale} {δ M α : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved}
    (b : Tip) (s : Bool) {z : ℕ → C2} {p : C2} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, CapSite (P n) (y n) b s (z n)) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : ∀ i, PhysicalCapRows P δ α u b i)
    (zero : ∀ i, VanishingCapRows P δ u b i) (hδ : δ<0) : False := by
  obtain ⟨_,w,_,_,glue,growth,hw,_,nonzero⟩ :=
    marked_cap_hodge b s hz sites unit ha sep hb hα hα' rows zero
  have vanish := HodgeOverlap.c1_weighted_zero one_pos hδ (fun i => (hw i).1) glue
    (fun i => (hw i).2) ⟨M,0,fun i q _ => growth i q⟩
  exact nonzero (vanish s p)


/-- Under uniform cap residual control at all sixteen tips, the marked
alternative for a normalized sequence reduces to the punctured flat torus
and the punctured flat cone. -/
theorem unit_concentration_without_cap {P : ℕ → BackgroundScale} {y : ℕ → Resolved}
    {u : ℕ → OneForm} {δ M α : ℝ} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (unit : ∀ n, mass (P n) δ (u n) (y n)=1) (hb : ∀ n, Bounded (P n) δ M (u n))
    (hδ : δ<0) (hα : 0<α) (hα' : α<1)
    (rows : ∀ b i, PhysicalCapRows P δ α u b i) (zero : ∀ b i, VanishingCapRows P δ u b i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (MarkedFlat (P ∘ φ) δ (u ∘ φ) (y ∘ φ) ∨ MarkedCone (P ∘ φ) δ (u ∘ φ) (y ∘ φ)) := by
  obtain ⟨φ,hm,H|H|H⟩ := unit_concentration ha hS sep unit
  · exact ⟨φ,hm,Or.inl H⟩
  · obtain ⟨b,s,z,p,_,hz,sites,_⟩ := H
    exact (exclude_marked_cap (P:=P ∘ φ) (u:=u ∘ φ) b s hz sites (fun n => unit (φ n))
      (ha.comp hm.tendsto_atTop) (sep.comp hm.tendsto_atTop) (fun n => hb (φ n))
      hα hα' (fun i => (rows b i).subseq hm) (fun i p k => (zero b i p k).comp hm.tendsto_atTop) hδ).elim
  · exact ⟨φ,hm,Or.inr H⟩

/-- On each compact set of a fixed rescaled cap chart, the entire family
of affine coefficients tends uniformly to zero. No marked point or lower
normalization of the original forms is required. -/
theorem cap_uniform_zero_on_compact {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (b : Tip) (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : δ<0) (hα : 0<α) (hα' : α<1)
    (rows : ∀ i, PhysicalCapRows P δ α u b i) (zero : ∀ i, VanishingCapRows P δ u b i)
    (i : Bool) {K : Set C2} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => capNormal (P n).a δ (u n) b i) (fun _ => 0) atTop K := by
  have pointwise (p : C2) : Tendsto (fun n => capNormal (P n).a δ (u n) b i p) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
    let φ := ns ∘ θ
    obtain ⟨ψ,w,hm,H,agree,growth⟩ := cap_fields_of_rows (P:=P ∘ φ) (u:=u ∘ φ) b
      (ha.comp hφ.tendsto_atTop) (sep.comp hφ.tendsto_atTop) (fun n => hb (φ n))
      hα hα' (fun s => (rows s).subseq hφ)
    have reg (s : Bool) := cap_limit_hodge (P:=P ∘ (φ ∘ ψ)) (u:=u ∘ (φ ∘ ψ)) b s
      (ha.comp (hφ.comp hm).tendsto_atTop) (sep.comp (hφ.comp hm).tendsto_atTop)
      (fun n => hb (φ (ψ n))) hα hα' ((rows s).subseq (hφ.comp hm))
      (fun q k => (zero s q k).comp (hφ.comp hm).tendsto_atTop) (H s).pointwise
    have vanish := HodgeOverlap.c1_weighted_zero one_pos hδ (fun s => (reg s).1) agree
      (fun s => (reg s).2) ⟨M,0,fun s q _ => growth s q⟩
    exact ⟨θ ∘ ψ,vanish i p ▸ (H i).pointwise p⟩
  have eqcont := cap_equicontinuous ha sep hb hα hα' b i (rows i).normalized
  exact (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (convergesAround_of_pointwise eqcont pointwise).locallyUniform) K hK

end Ricci5.Kummer.Concentration
