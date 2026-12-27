import Ricci5.KummerOrbitTangentFour

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {f : ℕ → E → F} {g : E → F} {z : ℕ → E} {x : E}

structure JetCluster (k : ℕ) (f : ℕ → E → F) (z : ℕ → E) : Prop where
  source : ∀ᶠ n in atTop, ContDiffAt ℝ k (f n) (z n)
  jets : ∃ L : FormalMultilinearSeries ℝ E F, ∀ i : ℕ, i ≤ k →
    Tendsto (fun n => iteratedFDeriv ℝ i (f n) (z n)) atTop (𝓝 (L i))

theorem JetCluster.fixed (h : ContDiffAt ℝ k g x) (hz : Tendsto z atTop (𝓝 x)) :
    JetCluster k (fun _ => g) z :=
  ⟨(JetAlong.fixed h hz).source,ftaylorSeries ℝ g x,(JetAlong.fixed h hz).jets⟩

theorem JetCluster.value (h : JetCluster k f z) :
    ∃ y, Tendsto (fun n => f n (z n)) atTop (𝓝 y) := by
  obtain ⟨L,a⟩ := h.jets
  refine ⟨continuousMultilinearCurryFin0 ℝ E F (L 0),?_⟩
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
    using ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (a 0 (by omega))

theorem JetCluster.prod {p : ℕ → E → G} (a : JetCluster k f z) (b : JetCluster k p z) :
    JetCluster k (fun n y => (f n y,p n y)) z := by
  obtain ⟨L,l⟩ := a.jets
  obtain ⟨R,r⟩ := b.jets
  refine ⟨?_,fun i => (L i).prod (R i),?_⟩
  · filter_upwards [a.source,b.source] with n hn hn' using hn.prodMk hn'
  intro i hi
  have hi' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  refine (((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G).continuous.tendsto
    _).comp ((l i hi).prodMk_nhds (r i hi))).congr' ?_
  filter_upwards [a.source,b.source] with n hn hn' using (iteratedFDeriv_prodMk hn hn' hi').symm

theorem JetCluster.comp {p : ℕ → F → G}
    (b : JetCluster k p (fun n => f n (z n))) (a : JetCluster k f z) :
    JetCluster k (fun n => p n ∘ f n) z := by
  obtain ⟨L,l⟩ := a.jets
  obtain ⟨R,r⟩ := b.jets
  refine ⟨?_,R.taylorComp L,?_⟩
  · filter_upwards [a.source,b.source] with n hn hn' using hn'.comp _ hn
  intro i hi
  have hi' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  suffices h : Tendsto (fun n => (ftaylorSeries ℝ (p n) (f n (z n))).taylorComp
      (ftaylorSeries ℝ (f n) (z n)) i) atTop (𝓝 (R.taylorComp L i)) by
    apply h.congr'
    filter_upwards [a.source,b.source] with n hn hn' using (iteratedFDeriv_comp hn' hn hi').symm
  apply tendsto_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  exact (B.continuous_uncurry_of_multilinear.tendsto _).comp
    ((r _ (c.length_le.trans hi)).prodMk_nhds (tendsto_pi_nhds.mpr
      fun j => l _ ((c.partSize_le j).trans hi)))

theorem JetCluster.congr {p : ℕ → E → F} (a : JetCluster k f z)
    (b : ∀ᶠ n in atTop, p n =ᶠ[𝓝 (z n)] f n) : JetCluster k p z := by
  obtain ⟨L,l⟩ := a.jets
  refine ⟨?_,L,?_⟩
  · filter_upwards [a.source,b] with n hn h using hn.congr_of_eventuallyEq h
  intro i hi
  apply (l i hi).congr'
  filter_upwards [b] with n hn using (hn.iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds.symm


theorem SpatialBound.four {B : C2 → E} {D : ℝ} (h : SpatialBound B D) (dp : 0 ≤ D)
    {x : C2} (hx : x ∈ modeBall) (i : ℕ) (hi : i ≤ 4) : ‖iteratedFDeriv ℝ i B x‖ ≤ D := by
  by_cases l : i ≤ 3
  · exact (h.2 i l x hx).1
  rw [show i = 3+1 by omega,←norm_fderiv_iteratedFDeriv]
  apply norm_fderiv_le_of_lip' ℝ dp
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simpa only [Real.rpow_one,dist_eq_norm] using (h.2 3 le_rfl y hy).2 x hx 1 ⟨one_pos,le_rfl⟩

theorem cluster_of_bounds [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {D : ℝ}
    (sm : ∀ᶠ n in atTop, ContDiffAt ℝ k (f n) (z n))
    (bd : ∀ᶠ n in atTop, ∀ i ≤ k, ‖iteratedFDeriv ℝ i (f n) (z n)‖ ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ JetCluster k (f ∘ φ) (z ∘ φ) := by
  let A := fun i : Fin (k+1) => ContinuousMultilinearMap ℝ (fun _ : Fin i.val => E) F
  let J : ℕ → ∀ i, A i := fun n i => iteratedFDeriv ℝ i.val (f n) (z n)
  have fd (j : ℕ) : FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) := by
    induction j with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
    | succ j ih => exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F).symm.toLinearEquiv.finiteDimensional
  let (i : Fin (k+1)) : ProperSpace (A i) := FiniteDimensional.proper ℝ _
  have cp := isCompact_univ_pi (fun i : Fin (k+1) => isCompact_closedBall (0:A i) D)
  have h : ∀ᶠ n in atTop, J n ∈ univ.pi (fun i => closedBall (0:A i) D) := by
    filter_upwards [bd] with n hn
    intro i _
    exact mem_closedBall_zero_iff.mpr (hn i.val (by omega))
  obtain ⟨L,_,φ,m,t⟩ := cp.tendsto_subseq' h.frequently
  refine ⟨φ,m,m.tendsto_atTop.eventually sm,fun i => if hi : i ≤ k then L ⟨i,by omega⟩ else 0,?_⟩
  intro i hi
  simp only [dite_eq_left hi]
  exact tendsto_pi_nhds.mp t ⟨i,by omega⟩

end Ricci5.Kummer.Forms.IndependentMarking
