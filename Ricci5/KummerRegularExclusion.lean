import Ricci5.KummerRegularHodgeLimit
import Ricci5.KummerCapExclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exclusion of the marked regular-torus branch of the Kummer K3
concentration argument, with assumptions on the unscaled physical sequence. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular Schauder ChartCompactness

theorem regular_converges_zero {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ≤0) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) :
    ConvergesAround (fun n (z : RegularLift) => torusCoeffs (u n) z.val) (fun _ => 0) := by
  apply convergesAround_of_pointwise (regular_equicontinuous ha hS hb hα hα' rows)
  intro p
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let φ := ns ∘ θ
  have eqc := (regular_equicontinuous ha hS hb hα hα' rows).subseq hφ
  obtain ⟨ψ,w,hm,H,_,_⟩ := regular_field (P:=P ∘ φ) (u:=u ∘ φ) p
    (ha.comp hφ.tendsto_atTop) (hS.comp hφ.tendsto_atTop) (fun n => hb (φ n)) eqc
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hm
  have pt (t : Torus) (ht : t∉range halfPeriod) :
      Tendsto (fun n => torusCoeffs (u (τ n)) t) atTop (𝓝 (extendRegular w t)) := by
    rw [extendRegular_at w ht]; exact H.pointwise ⟨t,ht⟩
  have van := regular_limit_zero_of_rows (P:=P ∘ τ) (u:=u ∘ τ)
    (ha.comp hτ.tendsto_atTop) (hS.comp hτ.tendsto_atTop) (fun n => hb _) hδ hδ' hα hα'
    (rows.subseq hτ) (zero.subseq hτ) pt
  exact ⟨θ ∘ ψ,van p.val p.property ▸ pt p.val p.property⟩

theorem regular_uniform_zero_on_compact {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ≤0) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u)
    {K : Set RegularLift} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n (z : RegularLift) => torusCoeffs (u n) z.val) (fun _ => 0) atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (regular_converges_zero ha hS hb hδ hδ' hα hα' rows zero).locallyUniform.tendstoLocallyUniformlyOn

set_option maxHeartbeats 1200000 in
theorem exclude_marked_flat {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {y : ℕ → Resolved} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ≤0) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) :
    ¬ MarkedFlat P δ u y := by
  rintro ⟨t,p,v,ht,hp,sites,vals,_,nz⟩
  have out (n : ℕ) : t n∉range halfPeriod := by
    rintro ⟨b,e⟩; exact (sites n).2.1 ⟨b,congrArg quotientPoint e⟩
  let z (n : ℕ) : RegularLift := ⟨t n,out n⟩
  have center : Tendsto z atTop (𝓝 (⟨p,hp⟩ : RegularLift)) := tendsto_subtype_rng.mpr ht
  have limit := (regular_converges_zero ha hS hb hδ hδ' hα hα' rows zero).along (x:=z) center
  exact nz (tendsto_nhds_unique vals limit)

/-- Under cap and regular-window residual control, a subsequence of marked
unit values can occur only at an intermediate cone scale. Its limit covector
has unit Euclidean squared length. -/
theorem unit_concentration_on_cone {P : ℕ → BackgroundScale} {y : ℕ → Resolved}
    {u : ℕ → OneForm} {δ M α : ℝ} (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (unit : ∀ n, mass (P n) δ (u n) (y n)=1) (hb : ∀ n, Bounded (P n) δ M (u n))
    (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (capRows : ∀ b i, PhysicalCapRows P δ α u b i) (capZero : ∀ b i, VanishingCapRows P δ u b i)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkedCone (P ∘ φ) δ (u ∘ φ) (y ∘ φ) := by
  obtain ⟨φ,hm,H|H⟩ := unit_concentration_without_cap ha hS sep unit hb hδ' hα hα' capRows capZero
  · exact (exclude_marked_flat (P:=P ∘ φ) (u:=u ∘ φ) (ha.comp hm.tendsto_atTop)
      (hS.comp hm.tendsto_atTop) (fun n => hb (φ n)) hδ hδ'.le hα hα' (rows.subseq hm) (zero.subseq hm) H).elim
  · exact ⟨φ,hm,H⟩

end Ricci5.Kummer.Concentration
