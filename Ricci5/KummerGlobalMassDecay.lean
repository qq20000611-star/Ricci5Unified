import Ricci5.KummerConcentrationExclusion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform decay of the actual weighted squared length on the entire
compact resolution. No maximizing site or normalization is assumed. -/
noncomputable section
open Set Filter Topology Function Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

theorem cone_converges_zero {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (data : ConeShellControl P r δ α u b) :
    ConvergesAround (fun n => puncturedCoeffs (r n) δ (u n) b) (fun _ => 0) := by
  have eqc := shell_equicontinuous hr hp ha hb b hα hα' data
  apply convergesAround_of_pointwise eqc
  intro p
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let φ := ns ∘ θ
  obtain ⟨ψ,w,hm,H,charts,_⟩ := cone_field (P:=P ∘ φ) (u:=u ∘ φ) b (hr.comp hφ.tendsto_atTop)
    (fun n => hp (φ n)) (ha.comp hφ.tendsto_atTop) (fun n => hb _) (eqc.subseq hφ)
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hm
  have van := cone_limit_zero_of_rows (P:=P ∘ τ) (u:=u ∘ τ) (hr.comp hτ.tendsto_atTop) (fun n => hp (τ n))
    (ha.comp hτ.tendsto_atTop) (fun n => hb _) b hδ hδ' hα hα' (data.subseq hτ) charts p.val p.property
  have ext : extendPunctured w p.val=w p := dif_pos (show p.val≠0 from p.property)
  have eqn : w p=0 := ext.symm.trans van
  exact ⟨θ ∘ ψ,eqn ▸ H.pointwise p⟩

theorem cap_marks_mass_zero {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : δ<0) (hα : 0<α) (hα' : α<1)
    (rows : ∀ b s, PhysicalCapRows P δ α u b s) (zero : ∀ b s, VanishingCapRows P δ u b s) (marks : CapMarks P y) :
    Tendsto (fun n => mass (P n) δ (u n) (y n)) atTop (𝓝 0) := by
  obtain ⟨b,s,z,p,hz,sites⟩ := marks
  have H := cap_uniform_zero_on_compact b ha sep hb hδ hα hα' (rows b) (zero b) s (isCompact_closedBall p 1)
  have vals : Tendsto (fun n => capNormal (P n).a δ (u n) b s (z n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp H ε hp,hz.eventually (closedBall_mem_nhds p one_pos)] with n hn atZ
    simpa [dist_comm] using hn (z n) atZ
  have vanish : capDensity δ p 0=0 := by
    rw [capDensity,HodgeOverlap.affineDualSquare,show HodgeOverlap.toCoframe p 0=0 by simp [HodgeOverlap.toCoframe],
      (EHMaximum.dualSquare_eq_zero one_pos).mpr rfl,zero_div]
  exact (vanish ▸ cap_density_limit δ hz vals).congr (fun n => (sites n).mass_eq δ (u n))

set_option maxHeartbeats 1200000 in
theorem flat_marks_mass_zero {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ≤0) (hα : 0<α) (hα' : α<1)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) (marks : FlatMarks P y) :
    Tendsto (fun n => mass (P n) δ (u n) (y n)) atTop (𝓝 0) := by
  obtain ⟨t,p,ht,reg,sites⟩ := marks
  have out (n : ℕ) : t n∉range halfPeriod := by
    rintro ⟨b,e⟩; exact (sites n).2.1 ⟨b,congrArg quotientPoint e⟩
  let lift (n : ℕ) : RegularLift := ⟨t n,out n⟩
  have ctr : Tendsto lift atTop (𝓝 (⟨p,reg⟩ : RegularLift)) := tendsto_subtype_rng.mpr ht
  have vals := (regular_converges_zero ha hS hb hδ hδ' hα hα' rows zero).along (x:=lift) ctr
  have lim := torus_density_limit (δ:=δ) ha ht reg vals
  have van : torusDensity δ 0 p 0=0 := by simp [torusDensity,flatNorm]
  rw [van] at lim
  exact lim.congr (fun n => (sites n).mass_eq δ (u n))

theorem cone_marks_mass_zero {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ M α : ℝ}
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (shell : ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0<r n) →
      Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) → ∀ b, ConeShellControl P r δ α u b) (marks : ConeMarks P y) :
    Tendsto (fun n => mass (P n) δ (u n) (y n)) atTop (𝓝 0) := by
  obtain ⟨b,s,r,z,p,hr,ha,hz,pu,_,sites⟩ := marks
  have hp n := (sites n).1
  have nz {v : C2} (h : flatNorm v=1) : v≠0 := by intro e; simp [e,flatNorm] at h
  let lift (n : ℕ) : PuncturedLift := ⟨z n,nz (sites n).2.1⟩
  have ctr : Tendsto lift atTop (𝓝 (⟨p,nz pu⟩ : PuncturedLift)) := tendsto_subtype_rng.mpr hz
  have vals := (cone_converges_zero hr hp ha hb b hδ hδ' hα hα' (shell r hr hp ha b)).along ctr
  have valid (n : ℕ) : lead s (lift n).val≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) (sites n).2.2.1))
  have same := punctured_eq_eventually (P:=P) hr hp δ u b ctr s valid
  have small : Tendsto (fun n => ((P n).a/r n)^4) atTop (𝓝 0) := by simpa using ha.pow 4
  have density := cone_density_limit (δ:=δ) (s:=fun n => (r n)^2/(P n).S) small
    (fun n => by positivity) (fun n => div_nonneg (sq_nonneg _) (P n).hS.le) hz
    (fun n => (sites n).2.1) (vals.congr' same)
  simpa only [show flatNorm (0:C2)=0 by simp [flatNorm]] using density.congr (fun n => (sites n).mass_eq (P:=P n) δ (u n))

/-- Every choice of a possibly moving point has weighted squared length
tending to zero. The only inputs on the fields are measured on the
original Kummer geometry at the three types of physical scales. -/
theorem mass_at_moving_sites_zero {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (capRows : ∀ b s, PhysicalCapRows P δ α u b s) (capZero : ∀ b s, VanishingCapRows P δ u b s)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) (shell : IntermediateShellRows P δ α u)
    (y : ℕ → Resolved) : Tendsto (fun n => mass (P n) δ (u n) (y n)) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨θ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let φ := ns ∘ θ
  obtain ⟨ψ,hm,alt⟩ := classify_sites (P:=P ∘ φ) (y ∘ φ) (hS.comp hφ.tendsto_atTop) (sep.comp hφ.tendsto_atTop)
  let τ := φ ∘ ψ
  have hτ := hφ.comp hm
  refine ⟨θ ∘ ψ,?_⟩
  change Tendsto (fun n => mass (P (τ n)) δ (u (τ n)) (y (τ n))) atTop (𝓝 0)
  rcases alt with flat|cap|cone
  · exact flat_marks_mass_zero (P:=P ∘ τ) (u:=u ∘ τ) (y:=y ∘ τ) (ha.comp hτ.tendsto_atTop)
      (hS.comp hτ.tendsto_atTop) (fun n => hb _) hδ hδ'.le hα hα' (rows.subseq hτ) (zero.subseq hτ) flat
  · exact cap_marks_mass_zero (P:=P ∘ τ) (u:=u ∘ τ) (y:=y ∘ τ) (ha.comp hτ.tendsto_atTop)
      (sep.comp hτ.tendsto_atTop) (fun n => hb _) hδ' hα hα' (fun b s => (capRows b s).subseq hτ)
      (fun b s p k => (capZero b s p k).comp hτ.tendsto_atTop) cap
  · exact cone_marks_mass_zero (P:=P ∘ τ) (u:=u ∘ τ) (y:=y ∘ τ) (fun n => hb _) hδ hδ' hα hα'
      (fun _ hr hp ratio b => shell.control hτ hr hp ratio b) cone

theorem weighted_mass_uniform_zero {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (capRows : ∀ b s, PhysicalCapRows P δ α u b s) (capZero : ∀ b s, VanishingCapRows P δ u b s)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) (shell : IntermediateShellRows P δ α u) :
    TendstoUniformly (fun n y => mass (P n) δ (u n) y) (fun _ => 0) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  let y (n : ℕ) : Resolved := if h : ∃ q, ε≤mass (P n) δ (u n) q then h.choose else bolt 0 Hopf.north
  have lim := mass_at_moving_sites_zero ha hS sep hb hδ hδ' hα hα' capRows capZero rows zero shell y
  filter_upwards [lim.eventually_lt_const he] with n hn q
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (mass_nonneg _ _ _ _)]
  by_contra! large
  have bad : ∃ q, ε≤mass (P n) δ (u n) q := ⟨q,large⟩
  exact (show ε≤mass (P n) δ (u n) (y n) by simpa only [y,dif_pos bad] using bad.choose_spec).not_gt hn

end Ricci5.Kummer.Concentration
