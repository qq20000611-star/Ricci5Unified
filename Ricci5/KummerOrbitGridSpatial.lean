import Ricci5.KummerOrbitGridInterior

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

set_option synthInstance.maxHeartbeats 500000
local instance instGridSpatialTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Labels}
    {V : Labels → C2 → E} {x : C2} {u : Labels} {l : List ModeIncrement}

theorem spatial_partial_smooth (sm : ContDiffAt ℝ ∞ (uncurry V) (u,x)) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun z : Labels × C2 => iteratedFDeriv ℝ k (V z.1) z.2) (u,x) := by
  induction k with
  | zero =>
    exact sm.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ C2 E).symm : _ →L[ℝ] C2 [×0]→L[ℝ] E)
  | succ k ih =>
    let A := fun z : Labels × C2 => iteratedFDeriv ℝ k (V z.1)
    have a : ContDiffAt ℝ ∞ (uncurry A) ((u,x),x) :=
      ih.comp (f:=fun z : (Labels × C2) × C2 => (z.1.1,z.2)) ((u,x),x) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have b := ContDiffAt.fderiv (g:=Prod.snd) a (contDiffAt_snd (n:=∞)) (by simp)
    exact b.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => C2) E).symm :
        _ →L[ℝ] C2 [×(k+1)]→L[ℝ] E)

theorem ModeGrid.spatial (grid : ModeGrid S l u) (sm : ∀ a ∈ S, ContDiffAt ℝ ∞ (V a) x)
    (k : ℕ) :
    iteratedFDeriv ℝ k (modeDelta l V u) x =
      modeDelta l (fun a => iteratedFDeriv ℝ k (V a) x) u := by
  induction l generalizing S V with
  | nil => rfl
  | cons w l ih =>
    have h (a) (ha : a ∈ w.domain S) : ContDiffAt ℝ ∞ (w.diff V a) x :=
      ((sm _ ha.2).sub (sm _ ha.1)).const_smul w.t⁻¹
    rw [modeDelta,modeDelta,ih (S:=w.domain S) grid h]
    apply ModeGrid.congr (S:=w.domain S) grid
    intro a ha
    have p := (sm _ ha.2).of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)
    have q := (sm _ ha.1).of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)
    have pq : ContDiffAt ℝ k (V (w.move a) - V a) x := p.sub q
    change iteratedFDeriv ℝ k (w.t⁻¹ • (V (w.move a) - V a)) x = _
    rw [iteratedFDeriv_const_smul_apply pq,iteratedFDeriv_sub_apply p q]
    rfl

theorem grid_derivative_bound {f : Labels → E} (op : IsOpen S)
    (sm : ContDiffOn ℝ ∞ f S) (hu : u ∈ S) {n : ℕ} {K : ℝ}
    (h : ∀ t, ModeGrid S t u → t.length = n → ‖modeDelta t f u‖ ≤ K) :
    ‖iteratedFDeriv ℝ n f u‖ ≤ K := by
  apply grid_frechet_bound (sm.contDiffAt (op.mem_nhds hu))
  intro l sh len
  exact modeDelta_jet op sm hu sh (fun t g e => h t g (e.trans len))


variable {ι : Type} {T : ι → Set Labels} {F : ι → Labels → C2 → E} {δ : ι → ℝ}
    {n k : ℕ} {r : ℝ}

structure GridSample {ι : Type} (T : ι → Set Labels) (n : ℕ) where
  idx : ι
  steps : List ModeIncrement
  base : Labels
  len : steps.length = n
  grid : ModeGrid (T idx) steps base

def MixedInteriorBounds (T : ι → Set Labels) (δ : ι → ℝ) (F : ι → Labels → C2 → E)
    (n k : ℕ) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ u ∈ T i, ∀ j ≤ k, ∀ x ∈ ball (0:C2) r,
    ‖iteratedFDeriv ℝ n (fun a => iteratedFDeriv ℝ j (F i a) x) u‖ ≤ C * δ i ∧
    ∀ y ∈ ball (0:C2) r, ∀ α ∈ Ioc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun a => iteratedFDeriv ℝ j (F i a) x) u -
        iteratedFDeriv ℝ n (fun a => iteratedFDeriv ℝ j (F i a) y) u‖ ≤ C * δ i * dist x y ^ α

theorem grid_to_mixed (op : ∀ i, IsOpen (T i))
    (sm : ∀ i a, a ∈ T i → ∀ x ∈ ball (0:C2) r, ContDiffAt ℝ ∞ (uncurry (F i)) (a,x))
    (bd : WeightedInterior (fun g : GridSample T n => δ g.idx)
      (fun g => modeDelta g.steps (F g.idx) g.base) r k) :
    MixedInteriorBounds T δ F n k r := by
  obtain ⟨C,cp,h⟩ := bd
  refine ⟨C,cp,?_⟩
  intro i u hu j hj x hx
  let A := fun z a => iteratedFDeriv ℝ j (F i a) z
  have reg (z) (hz : z ∈ ball (0:C2) r) : ContDiffOn ℝ ∞ (A z) (T i) := by
    intro a ha
    exact ((spatial_partial_smooth (sm i a ha z hz) j).comp
      (f:=fun v : Labels => (v,z)) a (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have sp (z) (hz : z ∈ ball (0:C2) r) (a) (ha : a ∈ T i) : ContDiffAt ℝ ∞ (F i a) z :=
    (sm i a ha z hz).comp (f:=fun y : C2 => (a,y)) z (contDiffAt_const.prodMk contDiffAt_id)
  constructor
  · apply grid_derivative_bound (op i) (reg x hx) hu
    intro t g e
    rw [← g.spatial (sp x hx)]
    exact (h ⟨i,t,u,e,g⟩ j hj x hx).1
  intro y hy α ha
  have d (z) (hz : z ∈ ball (0:C2) r) : ContDiffAt ℝ n (A z) u :=
    ((reg z hz).contDiffAt ((op i).mem_nhds hu)).of_le (by simp)
  rw [← iteratedFDeriv_sub_apply (d x hx) (d y hy)]
  apply grid_derivative_bound (op i) ((reg x hx).sub (reg y hy)) hu
  intro t g e
  change ‖modeDelta t (A x - A y) u‖ ≤ _
  rw [modeDelta_sub,Pi.sub_apply]
  unfold A
  rw [← g.spatial (sp x hx),← g.spatial (sp y hy)]
  exact (h ⟨i,t,u,e,g⟩ j hj x hx).2 y hy α ha


/-- All mixed derivatives of the actual anti-self-dual representatives in the contracted
chart. The frame hypothesis is uniform over all grids, including repeated chart indices. -/
theorem omega_mixed_interior {P : ι → BackgroundScale} {R : ι → ℝ}
    {m D d : ℝ} {s : ∀ i, Labels → ModeSlice (P i) (R i)} {z : ι → ScaleChart m D}
    {Q N W : ℕ → ℝ} (wp : ∀ j, 0 ≤ W j)
    (act : ∀ i a, a ∈ ball (0:Labels) d → (z i).site.active (s i a).M)
    (joint : ∀ i, (z i).site.jointTriple (s i) (ball 0 d))
    (reg : ∀ i, ModeJoint (s i) (ball 0 d) (z i).site)
    (frame : ∀ i, ModeFrameOrders (s i) (ball 0 d) (z i).site Q N)
    (mass : ∀ i, WeightedModeMass (s i) (ball 0 d) (z i) W)
    (cb : ∀ j, GridJets (fun _ : GridSample (fun _ : ι => ball 0 d) n => ball 0 d)
      (fun g a => (z g.idx).site.familyFrame (s g.idx) a ∘ modeContraction) j)
    (b : ι → Tip) (hr : r ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
    MixedInteriorBounds (fun _ : ι => ball 0 d) (fun i => normalWeight (z i) (b i))
      (fun i a => (z i).site.omega (s i) (b i) a ∘ modeContraction) n k r := by
  let T := fun _ : ι => ball (0:Labels) d
  let B := fun i => (z i).site.familyFrame (s i)
  let V := fun i => (z i).site.omega (s i) (b i)
  have mem (i a) (ha : a ∈ T i) (x) (hx : x ∈ modeBall) : B i a x ∈ unitRegion (Q 0) := by
    let t := (z i).site
    apply gram_region t.i ((s i a).sol.local_gram t.i t.o t.hr t.ht (act i a ha hx))
    have bd (j) : ‖B i a x j‖ ≤ Q 0 := by
      simpa only [norm_iteratedFDeriv_zero] using (frame i a ha x hx 0).1 j
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (bd 0))).mpr bd
  have sm (i a) (ha : a ∈ T i) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (B i a) x :=
    (joint i a ha x hx).comp (f:=fun y : C2 => (a,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)
  have sys (i) := (joint i).normal (act i) (b i)
  apply grid_to_mixed (fun _ => isOpen_ball)
  · intro i a ha x hx
    have h := ((reg i (b i)).2.1).contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show (a,modeContraction x) ∈ T i ×ˢ ball 0 (1/4) from
          ⟨ha,modeContraction_inside (ball_subset_ball hr.2.le hx)⟩))
    exact h.comp (f:=fun p : Labels × C2 => (p.1,modeContraction p.2)) (a,x)
      (contDiffAt_fst.prodMk (modeContraction_smooth.contDiffAt.comp _ contDiffAt_snd))
  · have bd := grid_weighted_interior (S:=fun _ : GridSample T n => ball 0 d)
      (B:=fun g => B g.idx) (V:=fun g => V g.idx)
      (fun g => normalWeight_pos (z g.idx) (b g.idx)) wp
      (fun g => mem g.idx) (fun g => sm g.idx) cb
      (fun g a ha => (sys g.idx a ha).1)
      (fun g a ha x hx => (capSymbol_zero_iff _ _).mp ((sys g.idx a ha).2 x hx))
      (fun g => (mass g.idx (b g.idx)).1) (n:=n) (l:=GridSample.steps) (u:=GridSample.base)
      GridSample.len GridSample.grid hr k
    simp only [modeDelta_contract]
    exact bd

end Ricci5.Kummer.Forms.IndependentMarking
