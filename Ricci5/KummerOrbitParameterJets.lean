import Ricci5.KummerOrbitParameterContinuous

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

/-- Spatial derivatives along moving base points, with no parameter differentiation. -/
structure JetAlong (k : ℕ) (f : ℕ → E → F) (g : E → F) (z : ℕ → E) (x : E) : Prop where
  target : ContDiffAt ℝ k g x
  source : ∀ᶠ n in atTop, ContDiffAt ℝ k (f n) (z n)
  jets : ∀ i : ℕ, i ≤ k → Tendsto (fun n => iteratedFDeriv ℝ i (f n) (z n))
    atTop (𝓝 (iteratedFDeriv ℝ i g x))

theorem JetAlong.fixed (h : ContDiffAt ℝ k g x) (hz : Tendsto z atTop (𝓝 x)) :
    JetAlong k (fun _ => g) g z x :=
  ⟨h,hz.eventually (h.eventually (by simp)),fun _ hi =>
    (h.continuousAt_iteratedFDeriv (by exact_mod_cast hi)).tendsto.comp hz⟩

theorem JetAlong.value (h : JetAlong k f g z x) :
    Tendsto (fun n => f n (z n)) atTop (𝓝 (g x)) := by
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
    using ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp (h.jets 0 (by omega))

theorem JetAlong.prod {p : ℕ → E → G} {q : E → G}
    (a : JetAlong k f g z x) (b : JetAlong k p q z x) :
    JetAlong k (fun n y => (f n y,p n y)) (fun y => (g y,q y)) z x := by
  refine ⟨a.target.prodMk b.target,?_,?_⟩
  · filter_upwards [a.source,b.source] with n hn hn' using hn.prodMk hn'
  intro i hi
  have hi' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  rw [iteratedFDeriv_prodMk a.target b.target hi']
  refine (((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin i => E) F G).continuous.tendsto
    _).comp ((a.jets i hi).prodMk_nhds (b.jets i hi))).congr' ?_
  filter_upwards [a.source,b.source] with n hn hn' using (iteratedFDeriv_prodMk hn hn' hi').symm

theorem JetAlong.comp {p : ℕ → F → G} {q : F → G}
    (b : JetAlong k p q (fun n => f n (z n)) (g x)) (a : JetAlong k f g z x) :
    JetAlong k (fun n => p n ∘ f n) (q ∘ g) z x := by
  refine ⟨b.target.comp x a.target,?_,?_⟩
  · filter_upwards [a.source,b.source] with n hn hn' using hn'.comp _ hn
  intro i hi
  have hi' : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast hi
  rw [iteratedFDeriv_comp b.target a.target hi']
  suffices h : Tendsto (fun n => (ftaylorSeries ℝ (p n) (f n (z n))).taylorComp
      (ftaylorSeries ℝ (f n) (z n)) i) atTop
      (𝓝 ((ftaylorSeries ℝ q (g x)).taylorComp (ftaylorSeries ℝ g x) i)) by
    apply h.congr'
    filter_upwards [a.source,b.source] with n hn hn' using (iteratedFDeriv_comp hn' hn hi').symm
  apply tendsto_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  exact (B.continuous_uncurry_of_multilinear.tendsto _).comp
    ((b.jets _ (c.length_le.trans hi)).prodMk_nhds (tendsto_pi_nhds.mpr
      fun j => a.jets _ ((c.partSize_le j).trans hi)))


theorem JetAlong.congr {p : ℕ → E → F} {q : E → F} (a : JetAlong k f g z x)
    (b : ∀ᶠ n in atTop, p n =ᶠ[𝓝 (z n)] f n) (c : q =ᶠ[𝓝 x] g) :
    JetAlong k p q z x := by
  refine ⟨a.target.congr_of_eventuallyEq c,?_,?_⟩
  · filter_upwards [a.source,b] with n hn h using hn.congr_of_eventuallyEq h
  intro i hi
  rw [(c.iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds]
  apply (a.jets i hi).congr'
  filter_upwards [b] with n hn using ((hn.iteratedFDeriv (𝕜:=ℝ) i).eq_of_nhds).symm

theorem spatial_jet_limit [CompleteSpace F] {v : ℕ → C2 → F} {w : C2 → F} {L : ℝ}
    (lp : 0 ≤ L) (bd : ∀ n, SpatialBound (v n) L)
    (cv : ∀ y ∈ modeBall, Tendsto (fun n => v n y) atTop (𝓝 (w y)))
    {y : C2} (hy : y ∈ modeBall) {r : ℕ → C2} (hr : Tendsto r atTop (𝓝 y)) :
    JetAlong 3 v w r y := by
  have op : IsOpen modeBall := isOpen_ball
  have lip (i : ℕ) (hi : i ≤ 3) (n : ℕ) (a : C2) (ha : a ∈ modeBall)
      (b : C2) (hb : b ∈ modeBall) :
      dist (iteratedFDeriv ℝ i (v n) a) (iteratedFDeriv ℝ i (v n) b) ≤ L * dist a b := by
    rw [dist_eq_norm]
    simpa only [Real.rpow_one] using ((bd n).2 i hi a ha).2 b hb 1 ⟨zero_lt_one,le_rfl⟩
  have step (i : ℕ) (hi : i < 3)
      (h : TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (v n))
        (iteratedFDeriv ℝ i w) atTop modeBall) :=
    lip_derivative_limit op lp (fun n a ha =>
      ((bd n).1.contDiffAt (op.mem_nhds ha)).differentiableAt_iteratedFDeriv
        (m:=i) (by exact_mod_cast hi)) (by
          intro n a ha b hb
          rw [fderiv_iteratedFDeriv,Function.comp_apply,Function.comp_apply,
            (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).isometry.dist_eq]
          exact lip (i+1) hi n a ha b hb) h
  have lim (i : ℕ) (hi : i ≤ 3) :
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (v n))
        (iteratedFDeriv ℝ i w) atTop modeBall := by
    induction i with
    | zero =>
      apply lip_local_limit op lp (lip 0 hi)
      intro a ha
      exact ((continuousMultilinearCurryFin0 ℝ C2 F).symm.continuous.tendsto _).comp (cv a ha)
    | succ i ih =>
      apply lip_local_limit op lp (lip _ hi)
      intro a ha
      exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => C2) F).symm.continuous.tendsto
        _).comp ((step i hi (ih (by omega))).2 a ha)
  have reg : ContDiffOn ℝ (↑(3:ℕ)) w modeBall := by
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn op.uniqueDiffOn).mpr
    constructor
    · intro i hi
      apply ContinuousOn.congr _ (iteratedFDerivWithin_of_isOpen i op)
      apply (lim i hi).continuousOn
      exact (Eventually.of_forall fun n a ha =>
        (((bd n).1.contDiffAt (op.mem_nhds ha)).continuousAt_iteratedFDeriv
          (by exact_mod_cast hi)).continuousWithinAt).frequently
    · intro i hi
      exact (step i hi (lim i hi.le)).1.congr (iteratedFDerivWithin_of_isOpen i op)
  refine ⟨reg.contDiffAt (op.mem_nhds hy),?_,?_⟩
  · filter_upwards [hr.eventually (op.mem_nhds hy)] with n hn
    exact (bd n).1.contDiffAt (op.mem_nhds hn)
  intro i hi
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have h : Tendsto (fun n => L * dist (r n) y) atTop (𝓝 0) := by
    simpa using (hr.dist (tendsto_const_nhds (x:=y))).const_mul L
  filter_upwards [hr.eventually (op.mem_nhds hy),h.eventually (gt_mem_nhds (half_pos ep)),
    Metric.tendsto_nhds.mp ((lim i hi).tendsto_at hy) _ (half_pos ep)] with n hn hb hc
  exact lt_of_le_of_lt (dist_triangle _ (iteratedFDeriv ℝ i (v n) y) _)
    ((add_lt_add ((lip i hi n _ hn _ hy).trans_lt hb) hc).trans_eq (add_halves ε))

end Ricci5.Kummer.Forms.IndependentMarking
