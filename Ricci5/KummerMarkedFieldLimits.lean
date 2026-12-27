import Ricci5.KummerCapDerivativeLimit
import Ricci5.KummerMarkedConcentration

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Identification of the unit marked value with the value of a field on
a whole geometric model. The regular torus and punctured cone use local
equicontinuity; in the cap it is deduced from the physical residual estimate. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular ChartCompactness

theorem cap_field_at_mark {P : ℕ → BackgroundScale} {δ M α : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved}
    (b : Tip) (s : Bool) {z : ℕ → C2} {p : C2} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, CapSite (P n) (y n) b s (z n)) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : ∀ i, PhysicalCapRows P δ α u b i) :
    ∃ (φ : ℕ → ℕ) (w : Bool → C2 → C2), StrictMono φ ∧
      (∀ i, ConvergesAround (fun n => capNormal (P (φ n)).a δ (u (φ n)) b i) (w i)) ∧ HodgeOverlap.Agree w ∧
      (∀ i q, HodgeOverlap.affineDualSquare 1 q (w i q)≤M*(1+fibreSquare q)^(δ/2)) ∧
      capDensity δ p (w s p)=1 ∧ w s p≠0 := by
  obtain ⟨φ,w,hm,H,glue,decay⟩:=cap_fields_of_rows b ha sep hb hα hα' rows
  have center:=hz.comp hm.tendsto_atTop
  have val:=(H s).along center
  have one:=tendsto_nhds_unique (cap_density_limit δ center val)
    (tendsto_const_nhds.congr (fun n => (((sites (φ n)).mass_eq δ (u (φ n))).trans (unit _)).symm))
  refine ⟨φ,w,hm,H,glue,decay,one,?_⟩
  intro zero
  have e : capDensity δ p 0=0 := by simpa using cap_density_smul δ p 0 (0:C2)
  exact zero_ne_one (e.symm.trans (zero ▸ one))

theorem cone_field_at_mark {P : ℕ → BackgroundScale} {δ M : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved} (b : Tip)
    (s : Bool) {r : ℕ → ℝ} {z : ℕ → PuncturedLift} {p : PuncturedLift} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, ConeSite (y n) b s (r n) (z n).val) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (hr : Tendsto r atTop (𝓝 0)) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (eqc : TailEquicontinuous (fun n => puncturedCoeffs (r n) δ (u n) b)) :
    ∃ (φ : ℕ → ℕ) (w : PuncturedLift → C2), StrictMono φ ∧
      ConvergesAround (fun n => puncturedCoeffs (r (φ n)) δ (u (φ n)) b) w ∧
      (∀ i q, lead i q≠0 → Tendsto (fun n => coneNormal (r (φ n)) δ (u (φ n)) b i q) atTop (𝓝 (extendPunctured w q))) ∧
      (∀ q : PuncturedLift, flatNorm (w q)≤M*(flatNorm q.val)^δ) ∧ flatNorm (w p)=1 ∧ w p≠0 := by
  have rp n := (sites n).1
  obtain ⟨φ,w,hm,H,charts,decay⟩:=cone_field b hr rp ha hb eqc
  have center:=hz.comp hm.tendsto_atTop
  have nz n : lead s (z n).val≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) (sites n).2.2.1))
  have eqn:=punctured_eq_eventually (P:=P ∘ φ) (hr.comp hm.tendsto_atTop) (fun n => rp (φ n)) δ (u ∘ φ) b center s (fun n => nz _)
  have val:=(H.along center).congr' eqn
  have ht : Tendsto (fun n => ((P (φ n)).a/r (φ n))^4) atTop (𝓝 0) := by simpa using (ha.comp hm.tendsto_atTop).pow 4
  have lim:=cone_density_limit (δ:=δ) (s:=fun n => (r (φ n))^2/(P (φ n)).S) ht (fun n => by positivity)
    (fun n => div_nonneg (sq_nonneg _) (P (φ n)).hS.le) (continuous_subtype_val.continuousAt.tendsto.comp center)
    (fun n => (sites (φ n)).2.1) val
  have one:=tendsto_nhds_unique lim (tendsto_const_nhds.congr
    fun n => (((sites (φ n)).mass_eq (P:=P (φ n)) δ (u (φ n))).trans (unit _)).symm)
  refine ⟨φ,w,hm,H,charts,decay,one,?_⟩
  intro zero
  simp [zero,flatNorm] at one

theorem regular_field_at_mark {P : ℕ → BackgroundScale} {δ M : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved}
    {z : ℕ → RegularLift} {p : RegularLift} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, FlatSite (P n) (y n) (z n).val) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (eqc : TailEquicontinuous (fun n (z : RegularLift) => torusCoeffs (u n) z.val)) :
    ∃ (φ : ℕ → ℕ) (w : RegularLift → C2), StrictMono φ ∧
      ConvergesAround (fun n (z : RegularLift) => torusCoeffs (u (φ n)) z.val) w ∧
      (∀ z : RegularLift, flatNorm (w z)≤M*(base (quotientPoint z.val))^δ) ∧
      (∀ z t : RegularLift, t.val= -z.val → w t= -w z) ∧ torusDensity δ 0 p.val (w p)=1 ∧ w p≠0 := by
  obtain ⟨φ,w,hm,H,decay,odd⟩:=regular_field p ha hS hb eqc
  have center:=hz.comp hm.tendsto_atTop
  have lim:=torus_density_limit (δ:=δ) (ha.comp hm.tendsto_atTop)
    (continuous_subtype_val.continuousAt.tendsto.comp center) p.property (H.along center)
  have one:=tendsto_nhds_unique lim (tendsto_const_nhds.congr
    fun n => (((sites (φ n)).mass_eq δ (u (φ n))).trans (unit _)).symm)
  refine ⟨φ,w,hm,H,decay,odd,one,?_⟩
  intro zero
  simp [zero,torusDensity,flatNorm] at one

theorem PhysicalCapRows.subseq {P : ℕ → BackgroundScale} {δ α : ℝ} {u : ℕ → OneForm} {b s}
    (h : PhysicalCapRows P δ α u b s) {φ : ℕ → ℕ} (hm : StrictMono φ) : PhysicalCapRows (P ∘ φ) δ α (u ∘ φ) b s := by
  intro p
  obtain ⟨d,J,hd,hJ,H⟩:=h p
  exact ⟨d,J,hd,hJ,hm.tendsto_atTop.eventually H⟩

/-- If the rows vanish in the limit, the nonzero mark is on a single
globally compatible C¹ solution of the unit cap Hodge system. -/
theorem marked_cap_hodge {P : ℕ → BackgroundScale} {δ M α : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved}
    (b : Tip) (s : Bool) {z : ℕ → C2} {p : C2} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, CapSite (P n) (y n) b s (z n)) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : ∀ i, PhysicalCapRows P δ α u b i)
    (zero : ∀ i, VanishingCapRows P δ u b i) :
    ∃ (φ : ℕ → ℕ) (w : Bool → C2 → C2), StrictMono φ ∧
      (∀ i, ConvergesAround (fun n => capNormal (P (φ n)).a δ (u (φ n)) b i) (w i)) ∧ HodgeOverlap.Agree w ∧
      (∀ i q, HodgeOverlap.affineDualSquare 1 q (w i q)≤M*(1+fibreSquare q)^(δ/2)) ∧
      (∀ i,ContDiff ℝ 1 (w i) ∧ ∀ q,HodgeOverlap.residual 1 one_pos (w i) q=0) ∧ capDensity δ p (w s p)=1 ∧ w s p≠0 := by
  obtain ⟨φ,w,hm,H,agree,decay,one,nz⟩:=cap_field_at_mark b s hz sites unit ha sep hb hα hα' rows
  refine ⟨φ,w,hm,H,agree,decay,fun i => ?_,one,nz⟩
  exact cap_limit_hodge (P:=P ∘ φ) (u:=u ∘ φ) b i (ha.comp hm.tendsto_atTop) (sep.comp hm.tendsto_atTop)
    (fun n => hb (φ n)) hα hα' ((rows i).subseq hm) (fun p k => (zero i p k).comp hm.tendsto_atTop) (H i).pointwise

/-- A regularity theorem for weighted C¹ homogeneous fields on the unit
Eguchi–Hanson space would rule out this concentration branch. -/
theorem exclude_cap_of_regularity {P : ℕ → BackgroundScale} {δ M α : ℝ} {u : ℕ → OneForm} {y : ℕ → Resolved}
    (b : Tip) (s : Bool) {z : ℕ → C2} {p : C2} (hz : Tendsto z atTop (𝓝 p))
    (sites : ∀ n, CapSite (P n) (y n) b s (z n)) (unit : ∀ n,mass (P n) δ (u n) (y n)=1)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (rows : ∀ i, PhysicalCapRows P δ α u b i)
    (zero : ∀ i, VanishingCapRows P δ u b i) (hδ : δ<0)
    (reg : ∀ w : Bool → C2 → C2, HodgeOverlap.Agree w →
      (∀ i q, HodgeOverlap.affineDualSquare 1 q (w i q)≤M*(1+fibreSquare q)^(δ/2)) →
      (∀ i,ContDiff ℝ 1 (w i) ∧ ∀ q,HodgeOverlap.residual 1 one_pos (w i) q=0) →
      ∀ i,ContDiff ℝ (⊤ : ℕ∞) (w i)) : False := by
  obtain ⟨φ,w,hm,H,glue,growth,hw,_,nonzero⟩:=marked_cap_hodge b s hz sites unit ha sep hb hα hα' rows zero
  have vanish:=cap_limit_zero (P:=P ∘ φ) (u:=u ∘ φ) (b:=fun _ => b) (ha.comp hm.tendsto_atTop)
    (sep.comp hm.tendsto_atTop) hδ (fun n => hb (φ n)) (fun i => (H i).pointwise)
    (reg w glue growth hw) (fun i => (hw i).2)
  exact nonzero (vanish s p)

end Ricci5.Kummer.Concentration
