import Ricci5.KummerMarkedConeHodge
import Ricci5.KummerConeC1Rigidity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exclusion of all three possible concentration scales for the weighted
static one-form problem, using residual hypotheses on the original
Kummer sequence and its physical rescalings. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

theorem cone_limit_zero_of_rows {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (data : ConeShellControl P r δ α u b)
    {w : C2 → C2} (hv : ∀ s q, lead s q≠0 → Tendsto (fun n => coneNormal (r n) δ (u n) b s q) atTop (𝓝 (w q))) :
    ∀ q : C2, q≠0 → w q=0 := by
  let f (j : I) (x : E) := coneVector w x j
  have cls := cone_limit_classical hr hp ha hb b hα hα' data hv
  have reg (j : I) (x : E) (hx : x≠0) : ContDiffAt ℝ 1 (f j) x :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) j).contDiff.contDiffAt.comp x (cls x hx).1
  have eqn (x : E) (hx : x≠0) : FlatCone.rows (fun i j => LocalMetric.partialDeriv (f j) i x)=0 := by
    funext k
    change coordinateRows f k x=0
    have d : DifferentiableAt ℝ (vectorize f) x := (cls x hx).1.differentiableAt (by norm_num)
    exact (flatJetRow_vectorize d k).symm.trans ((cls x hx).2 k)
  exact shell_limit_zero (b:=fun _ => b) hr hp ha hδ hδ' hb hv
    (fun j x hx => (FlatCone.smooth_of_c1_hodge reg eqn j hx).of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞)≤⊤))) eqn

/-- Test the actual four shell rows at each fixed unit center of a valid
lift and at every intermediate scale of every subsequence. A radius and a
Hölder bound may be chosen for that particular test. -/
def IntermediateShellRows (P : ℕ → BackgroundScale) (δ α : ℝ) (u : ℕ → OneForm) : Prop :=
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0<r n) →
    Tendsto (fun n => (P (φ n)).a/r n) atTop (𝓝 0) → ∀ b s z, flatNorm z=1 → lead s z≠0 →
    PhysicalShellRows (P ∘ φ) r δ α (u ∘ φ) b s z ∧ VanishingShellRows (P ∘ φ) r δ (u ∘ φ) b s z

theorem IntermediateShellRows.control {P δ α u} (H : IntermediateShellRows P δ α u) {φ : ℕ → ℕ} (hm : StrictMono φ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n)
    (ha : Tendsto (fun n => (P (φ n)).a/r n) atTop (𝓝 0)) (b : Tip) :
    ConeShellControl (P ∘ φ) r δ α (u ∘ φ) b := by
  intro c hc s z hz hl
  apply H φ hm (fun n => c*r n) _ (fun n => mul_pos hc (hp n)) _ b s z hz hl
  · simpa using hr.const_mul c
  · simpa only [div_mul_eq_div_div_swap,zero_div] using ha.div_const c

theorem exclude_marked_cone {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {y : ℕ → Resolved} {δ M α : ℝ}
    (unit : ∀ n, mass (P n) δ (u n) (y n)=1) (hb : ∀ n, Bounded (P n) δ M (u n))
    (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (shell : ∀ (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) → (∀ n, 0<r n) →
      Tendsto (fun n => (P n).a/r n) atTop (𝓝 0) → ∀ b, ConeShellControl P r δ α u b) :
    ¬ MarkedCone P δ u y := by
  rintro ⟨b,s,r,z,p,_,hr,ha,hz,pu,_,sites,_,_,_⟩
  have hp n := (sites n).1
  have nz {v : C2} (H : flatNorm v=1) : v≠0 := by intro eq; simp [eq,flatNorm] at H
  let lift (n : ℕ) : PuncturedLift := ⟨z n,nz (sites n).2.1⟩
  let point : PuncturedLift := ⟨p,nz pu⟩
  have center : Tendsto lift atTop (𝓝 point) := tendsto_subtype_rng.mpr hz
  have phys := shell r hr hp ha b
  obtain ⟨φ,w,hm,_,charts,_,_,_,nonzero⟩ := marked_cone_hodge b s center sites unit hr ha hb hα hα' phys
  have vanish := cone_limit_zero_of_rows (P:=P ∘ φ) (u:=u ∘ φ) (hr.comp hm.tendsto_atTop)
    (fun n => hp (φ n)) (ha.comp hm.tendsto_atTop) (fun n => hb _) b hδ hδ' hα hα' (phys.subseq hm) charts p (nz pu)
  exact nonzero (by simpa [extendPunctured,nz pu,point] using vanish)

/-- There is no sequence of weighted unit marks on the compact Kummer
resolution satisfying these three sets of physical residual bounds. -/
theorem no_unit_concentration {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hδ : -2<δ) (hδ' : δ<0) (hα : 0<α) (hα' : α<1)
    (capRows : ∀ b s, PhysicalCapRows P δ α u b s) (capZero : ∀ b s, VanishingCapRows P δ u b s)
    (rows : PhysicalWindowRows P δ α u) (zero : VanishingWindowRows P δ u) (shell : IntermediateShellRows P δ α u) :
    ¬ ∃ y : ℕ → Resolved, ∀ n, mass (P n) δ (u n) (y n)=1 := by
  rintro ⟨y,unit⟩
  obtain ⟨φ,hm,H⟩ := unit_concentration_on_cone ha hS sep unit hb hδ hδ' hα hα' capRows capZero rows zero
  exact exclude_marked_cone (P:=P ∘ φ) (u:=u ∘ φ) (y:=y ∘ φ) (fun n => unit (φ n)) (fun n => hb (φ n))
    hδ hδ' hα hα' (fun _ hr hp ratio b => shell.control hm hr hp ratio b) H

end Ricci5.Kummer.Concentration
