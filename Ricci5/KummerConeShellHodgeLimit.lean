import Ricci5.KummerConeShellEstimates
import Ricci5.KummerRegularHodgeLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Passing all four rows of the K3 operator to the flat Hodge system on
a fixed rescaled shell, without assuming smoothness of the limit. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

def shellVector (z : C2) (w : C2 → C2) (x : E) : E := coneComponent (w (z+complexCoordinates x))

theorem shell_window_jet {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) {z : C2} (hz : z∈centers) (hl : lead s z≠0)
    (hα : 0<α) (hα' : α<1) (data : PhysicalShellRows P r δ α u b s z)
    {w : C2 → C2} (hv : ∀ q : C2, lead s q≠0 → Tendsto (fun n => coneNormal (r n) δ (u n) b s q) atTop (𝓝 (w q))) :
    ContDiffAt ℝ 1 (shellVector z w) 0 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, DifferentiableAt ℝ (vectorize (shellReal (r (φ n)) δ b s z (u (φ n)))) 0) ∧
      Tendsto (fun n => fderiv ℝ (vectorize (shellReal (r (φ n)) δ b s z (u (φ n)))) 0)
        atTop (𝓝 (fderiv ℝ (shellVector z w) 0)) := by
  obtain ⟨h,A,hh,hA,loc,est⟩ := shell_derivative_bounds hr hp ha hb b s hz hl hα hα' data
  apply interior_jet_limit_on hh hα hA _ est
  intro x hx
  have nz := loc x (closedBall_subset_closedBall (half_le_self hh.le) (ball_subset_closedBall hx))
  rw [shell_location] at nz
  have cont : Continuous (fun v : C2 => coneComponent v) := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [coneComponent,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons] <;> fun_prop
  exact ((cont.tendsto _).comp (hv _ nz)).congr (fun n => funext fun j => (shell_components _ _ _ _ _ _ x j).symm)

theorem shell_center_physical (P : BackgroundScale) (r δ : ℝ) (u : OneForm) (b : Tip) (s : Bool)
    (z : C2) {h : ℝ} (hh : 0<h) (H : (LocalPatch.shell b s r z).regularOn P u h) (k : I) :
    chartVariableRows (coefficients P.a P.S r z) (shellReal r δ b s z u) k 0 =
      (LocalPatch.shell b s r z).rows P δ u k 0 := by
  obtain ⟨O,ho,inc,hs⟩ := H
  let w := fun q => multiplier r δ • inLift u b s q
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w O := (contDiffOn_const (c:=multiplier r δ)).smul hs
  have inside := inc 0 (mem_closedBall_self hh.le)
  have diff := (hw _ inside).contDiffAt (ho.mem_nhds inside)
  rw [←shell_local_normalized]
  exact chart_rows (w:=w) (diff.differentiableAt (by simp)) k

theorem shell_limit_classical {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) {z : C2} (hz : z∈centers) (hl : lead s z≠0)
    (hα : 0<α) (hα' : α<1) (data : PhysicalShellRows P r δ α u b s z) (zero : VanishingShellRows P r δ u b s z)
    {w : C2 → C2} (hv : ∀ q : C2, lead s q≠0 → Tendsto (fun n => coneNormal (r n) δ (u n) b s q) atTop (𝓝 (w q))) :
    ContDiffAt ℝ 1 (shellVector z w) 0 ∧ ∀ k, flatJetRow k (fderiv ℝ (shellVector z w) 0)=0 := by
  obtain ⟨hc,φ,hm,df,lim⟩ := shell_window_jet hr hp ha hb b s hz hl hα hα' data hv
  obtain ⟨h,J,hh,_,reg⟩ := data
  refine ⟨hc,fun k => ?_⟩
  let f (n : ℕ) := shellReal (r (φ n)) δ b s z (u (φ n))
  let a (n : ℕ) := coefficients (P (φ n)).a (P (φ n)).S (r (φ n)) z
  let D := fderiv ℝ (shellVector z w) 0
  have grad (j i : I) : Tendsto (fun n => chartGrad (f n) j i 0) atTop (𝓝 (D (Pi.single i 1) j)) := by
    have ent : Continuous (fun L : E →L[ℝ] E => L (Pi.single i 1) j) :=
      (continuous_apply j).comp ((ContinuousLinearMap.apply ℝ E (Pi.single i 1)).continuous)
    apply ((ent.tendsto D).comp lim).congr
    intro n
    apply vector_entry
    intro l
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I => ℝ) l).differentiableAt.comp 0 (df n)
  have term (j i : I) : Tendsto (fun n => a n k j i 0*chartGrad (f n) j i 0) atTop (𝓝 0) := by
    simpa only [a,Function.comp_apply,zero_mul] using ((shell_coefficient_tendsto_zero hp ha hz k j i).comp hm.tendsto_atTop).mul (grad j i)
  have err : Tendsto (fun n => chartError (a n) (f n) k 0) atTop (𝓝 0) := by
    unfold chartError
    simpa using (tendsto_finset_sum Finset.univ (fun j _ => tendsto_finset_sum Finset.univ (fun i _ => term j i)))
  have flat : Tendsto (fun n => coordinateRows (f n) k 0) atTop (𝓝 (flatJetRow k D)) :=
    (((flatJetRow_continuous k).tendsto D).comp lim).congr (fun n => flatJetRow_vectorize (df n) k)
  have result : Tendsto (fun n => chartVariableRows (a n) (f n) k 0) atTop (𝓝 (flatJetRow k D)) := by
    simpa only [chartVariableRows,add_zero] using flat.add err
  apply tendsto_nhds_unique result
  apply ((zero k).comp hm.tendsto_atTop).congr'
  filter_upwards [hm.tendsto_atTop.eventually reg] with n hn
  exact (shell_center_physical _ _ _ _ _ _ _ hh hn.1 k).symm

end Ricci5.Kummer.Concentration
