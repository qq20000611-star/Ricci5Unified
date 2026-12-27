import Ricci5.KummerConcentrationGeometry
import Ricci5.KummerMarkedDirections
import Ricci5.KummerMarkedMass

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Extraction at a maximum of a section on the compact Kummer K3. The
limiting marked covector has exactly unit model mass in every case. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Annular

def MarkedCap (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm) (y : ℕ → Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (z : ℕ → C2) (p v : C2), Tendsto z atTop (𝓝 p) ∧
    (∀ n, CapSite (P n) (y n) b s (z n)) ∧ Tendsto (fun n => capNormal (P n).a δ (u n) b s (z n)) atTop (𝓝 v) ∧
    capDensity δ p v=1 ∧ v≠0

def MarkedCone (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm) (y : ℕ → Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (r : ℕ → ℝ) (z : ℕ → C2) (p v : C2), Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) ∧ Tendsto z atTop (𝓝 p) ∧ flatNorm p=1 ∧ lead s p≠0 ∧
    (∀ n, ConeSite (y n) b s (r n) (z n)) ∧ Tendsto (fun n => coneNormal (r n) δ (u n) b s (z n)) atTop (𝓝 v) ∧
    flatNorm v=1 ∧ v≠0

def MarkedFlat (P : ℕ → BackgroundScale) (δ : ℝ) (u : ℕ → OneForm) (y : ℕ → Resolved) : Prop :=
  ∃ (t : ℕ → Torus) (p : Torus) (v : C2), Tendsto t atTop (𝓝 p) ∧ p∉range halfPeriod ∧
    (∀ n, FlatSite (P n) (y n) (t n)) ∧ Tendsto (fun n => torusCoeffs (u n) (t n)) atTop (𝓝 v) ∧
    torusDensity δ 0 p v=1 ∧ v≠0

theorem cap_samples {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ : ℝ}
    (mark : CapMarks P y) (unit : ∀ n, mass (P n) δ (u n) (y n)=1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkedCap (P ∘ φ) δ (u ∘ φ) (y ∘ φ) := by
  obtain ⟨b,s,z,p,hz,sites⟩:=mark
  let w n:=capNormal (P n).a δ (u n) b s (z n)
  have hom n (c : ℝ) v : capDensity δ (z n) (c • v)=c^2*capDensity δ (z n) v := cap_density_smul δ _ c v
  have lim (φ : ℕ → ℕ) (hm : StrictMono φ) (a : ℕ → C2) (e : C2) (he : Tendsto a atTop (𝓝 e)) :
      Tendsto (fun n => capDensity δ (z (φ n)) (a n)) atTop (𝓝 (capDensity δ p e)) :=
    cap_density_limit δ (z:=z ∘ φ) (hz.comp hm.tendsto_atTop) he
  obtain ⟨φ,v,hm,hv,one,nz⟩:=extract_unit_covectors (w:=w) (q:=fun n => capDensity δ (z n))
    (Q:=capDensity δ p) hom (fun _ => cap_density_positive) lim
    (fun n => ((sites n).mass_eq δ (u n)).trans (unit n))
  exact ⟨φ,hm,b,s,z ∘ φ,p,v,hz.comp hm.tendsto_atTop,fun n => sites (φ n),hv,one,nz⟩

theorem cone_samples {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ : ℝ}
    (mark : ConeMarks P y) (unit : ∀ n, mass (P n) δ (u n) (y n)=1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkedCone (P ∘ φ) δ (u ∘ φ) (y ∘ φ) := by
  obtain ⟨b,s,r,z,p,hr,hrel,hz,hp,hl,sites⟩:=mark
  let t n:=((P n).a/r n)^4
  let k n:=(r n)^2/(P n).S
  let q n:=coneDensity δ (t n) (k n) (z n)
  have h₀ : Tendsto t atTop (𝓝 0) := by simpa [t] using hrel.pow 4
  have hom n (c : ℝ) w : q n (c • w)=c^2*q n w := by simp only [q,coneDensity,normalizedConeDual,coneDual_smul,mul_div_assoc]
  obtain ⟨φ,v,hm,hv,one,nz⟩:=extract_unit_covectors hom (Q:=flatNorm) (fun _ => flatNorm_positive)
    (fun φ hm v e he => cone_density_limit (h₀.comp hm.tendsto_atTop) (fun _ => by dsimp [t]; positivity)
      (fun n => div_nonneg (sq_nonneg _) (P (φ n)).hS.le) (hz.comp hm.tendsto_atTop) (fun n => (sites (φ n)).2.1) he)
    (fun n => ((sites n).mass_eq (P:=P n) δ (u n)).trans (unit n))
  exact ⟨φ,hm,b,s,r ∘ φ,z ∘ φ,p,v,hr.comp hm.tendsto_atTop,hrel.comp hm.tendsto_atTop,
    hz.comp hm.tendsto_atTop,hp,hl,fun n => sites _,hv,one,nz⟩

theorem flat_samples {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (mark : FlatMarks P y)
    (unit : ∀ n, mass (P n) δ (u n) (y n)=1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ MarkedFlat (P ∘ φ) δ (u ∘ φ) (y ∘ φ) := by
  obtain ⟨t,p,ht,hp,sites⟩:=mark
  have hom n (c : ℝ) w : torusDensity δ (P n).a (t n) (c • w)=c^2*torusDensity δ (P n).a (t n) w := by
    simp only [torusDensity,flatNorm_scale,mul_div_assoc]
  have hb:=base_pos_regular (regular_of_not_half hp)
  have pos (v : C2) (hv : v≠0) : 0<torusDensity δ 0 p v :=
    div_pos (flatNorm_positive hv) (Real.rpow_pos_of_pos (by positivity) _)
  obtain ⟨φ,v,hm,hv,one,nz⟩:=extract_unit_covectors hom pos
    (fun φ hm v e he => torus_density_limit (ha.comp hm.tendsto_atTop) (ht.comp hm.tendsto_atTop) hp he)
    (fun n => ((sites n).mass_eq δ (u n)).trans (unit n))
  exact ⟨φ,hm,t ∘ φ,p,v,ht.comp hm.tendsto_atTop,hp,fun n => sites _,hv,one,nz⟩

theorem unit_concentration {P : ℕ → BackgroundScale} {y : ℕ → Resolved} {u : ℕ → OneForm} {δ : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hsep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0)) (unit : ∀ n, mass (P n) δ (u n) (y n)=1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (MarkedFlat (P ∘ φ) δ (u ∘ φ) (y ∘ φ) ∨
      MarkedCap (P ∘ φ) δ (u ∘ φ) (y ∘ φ) ∨ MarkedCone (P ∘ φ) δ (u ∘ φ) (y ∘ φ)) := by
  obtain ⟨ψ,hm,H|H|H⟩:=classify_sites y hS hsep
  · obtain ⟨φ,hφ,h⟩:=flat_samples (u:=u ∘ ψ) (ha.comp hm.tendsto_atTop) H (fun n => unit (ψ n))
    exact ⟨ψ ∘ φ,hm.comp hφ,Or.inl h⟩
  · obtain ⟨φ,hφ,h⟩:=cap_samples (u:=u ∘ ψ) H (fun n => unit (ψ n))
    exact ⟨ψ ∘ φ,hm.comp hφ,Or.inr (Or.inl h)⟩
  · obtain ⟨φ,hφ,h⟩:=cone_samples (u:=u ∘ ψ) H (fun n => unit (ψ n))
    exact ⟨ψ ∘ φ,hm.comp hφ,Or.inr (Or.inr h)⟩

/-- No Hodge equation, regularity of a limiting field or preselected sequence
of coordinate values is assumed. The radii are those of the geometric family. -/
theorem normalized_concentration {P : ℕ → BackgroundScale} {R : ℕ → ℝ} (hR : Tendsto R atTop (𝓝 0))
    (ha : ∀ n,(P n).a=R n^8) (hS : ∀ n,(P n).S=R n^2) (δ : ℝ) {u : ℕ → OneForm}
    (hc : ∀ n, ContinuousInCharts (u n)) (hn : ∀ n,u n≠0) :
    ∃ (c : ℕ → ℝ) (y : ℕ → Resolved) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, 0<c n ∧ Bounded (P n) δ 1 (c n • u n) ∧ mass (P n) δ (c n • u n) (y n)=1) ∧
      let v n:=c (φ n) • u (φ n)
      MarkedFlat (P ∘ φ) δ v (y ∘ φ) ∨ MarkedCap (P ∘ φ) δ v (y ∘ φ) ∨ MarkedCone (P ∘ φ) δ v (y ∘ φ) := by
  choose c y cp norm one using fun n => normalize_maximum (P n) δ (hc n) (hn n)
  obtain ⟨a0,sep⟩:=family_cap_scales hR ha hS
  have s0 : Tendsto (fun n => (P n).S) atTop (𝓝 0) := by simpa [hS] using hR.pow 2
  obtain ⟨φ,hm,H⟩:=unit_concentration a0 s0 sep one
  exact ⟨c,y,φ,hm,fun n => ⟨cp n,norm n,one n⟩,H⟩

end Ricci5.Kummer.Concentration
