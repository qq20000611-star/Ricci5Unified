import Ricci5.KummerB1Substitution

/-! Tensor derivatives in the gluing parameters, taken before evaluation in any moving frame. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

variable [FlatShape] {c C : ℝ} {d : ModeConstants c C}
    {φ : Labels → Labels} {U : Set Labels} {M : ℕ → ℝ} {u p : Labels}
    {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R}

def inputJet (φ : Labels → Labels) (i : ModeChart d) (l : List Labels) (u : Labels) (x : C2) :=
  labelJet l (fun v => i.tensor (φ v) x) u

theorem Substitution.tensor_smooth (h : Substitution φ U d.ball M)
    (i : ModeChart d) (hu : u ∈ U) {x : C2} (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (uncurry (i.tensor ∘ φ)) (u,x) :=
  (i.tensor_regular (φ u) (h.maps hu) x hx).comp
    (f:=fun r : Labels × C2 => (φ r.1,r.2)) (u,x)
    (((h.smooth u hu).comp _ contDiffAt_fst).prodMk contDiffAt_snd)

theorem Substitution.jet_smooth (h : Substitution φ U d.ball M)
    (i : ModeChart d) (hu : u ∈ U) (l : List Labels) {x : C2} (hx : x ∈ modeBall) :
    ContDiffAt ℝ ∞ (inputJet φ i l u) x := by
  have t := (relativeJet_smooth l (h.tensor_smooth i hu hx)).comp
    (f:=fun z : C2 => (u,z)) x (contDiffAt_const.prodMk contDiffAt_id)
  apply t.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hx] with z hz
  have sm : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (uncurry (i.tensor ∘ φ)) (t,z) :=
    Filter.Eventually.mono (h.op.mem_nhds hu) fun t ht => h.tensor_smooth i ht hz
  exact (relativeJet_slice l sm).self_of_nhds.symm

theorem Substitution.label_eq (h : Substitution φ U d.ball M) (i : ModeChart d)
    (hu : u ∈ U) {x : C2} (hx : x ∈ modeBall) {y : Resolved} (hy : y ∈ i.z.site.region)
    (ex : modeContraction x = i.z.site.coord y) (l : List Labels) (j : Fin 3) (v w : C2) :
    tensorLabel (i.s ∘ φ) i.b j l u y (i.z.site.basis hy v) (i.z.site.basis hy w) =
      tailEval j v w (inputJet φ i l u x) := by
  have sm : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (fun r => i.tensor (φ r) x) t := by
    filter_upwards [h.op.mem_nhds hu] with t ht
    exact (h.tensor_smooth i ht hx).comp (f:=fun r : Labels => (r,x)) t
      (contDiffAt_id.prodMk contDiffAt_const)
  refine Eq.trans ?_ (labelJet_linear l (tailEval j v w) sm).self_of_nhds
  apply (labelJet_germ l _).self_of_nhds
  filter_upwards [h.op.mem_nhds hu] with t ht
  simp only [Function.comp_apply,ModeChart.tensor,ex]
  exact (ModeSite.tensorRead_pair (i.ctrl.active _ (h.maps ht)) (i.s (φ t)).sol _ hy j v w).symm

theorem Substitution.square_eq (h : Substitution φ U d.ball M) (i : ModeChart d)
    (hu : u ∈ U) {x : C2} (hx : x ∈ ball (0:C2) (1/4))
    {y : Resolved} (hy : y ∈ i.z.site.region)
    (ex : modeContraction x = i.z.site.coord y) (l : List Labels) (j : Fin 3)
    {E : Module.Basis (Fin 4) ℝ (RTangent y)}
    (he : (i.s (φ u)).M.MetricBasis (i.s (φ u)).A (i.s (φ u)).seq y E) :
    labelSquare (i.s ∘ φ) i.b j l u y E =
      tailSquare (i.frame (φ u) x) (inputJet φ i l u x) j := by
  let L := (i.z.site.basis hy).symm.toLinearEquiv.toLinearMap
  let T := (tailPair (inputJet φ i l u x) j).compl₁₂ L L
  have hx' := modeDisk_sub (ball_subset_closedBall hx)
  have e (v w : RTangent y) : tensorLabel (i.s ∘ φ) i.b j l u y v w = T v w := by
    have eq := h.label_eq i hu hx' hy ex l j ((i.z.site.basis hy).symm v)
      ((i.z.site.basis hy).symm w)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at eq
    exact eq
  have un := unitRegion_unit (i.frame_mem (h.maps hu) hx)
  let F := (tailBasis un).map (i.z.site.basis hy).toLinearEquiv
  have fe (q) : F q = i.z.site.basis hy (tailAxes (i.frame (φ u) x) q) := by
    simp only [F,Module.Basis.map_apply,tailBasis_apply]
    rfl
  have hf : (i.s (φ u)).M.MetricBasis (i.s (φ u)).A (i.s (φ u)).seq y F := by
    have hw := un
    simp only [ModeChart.frame,Function.comp_apply,ModeSite.familyFrame,ex] at hw
    intro q k
    rw [fe,fe,ModeSite.metric (i.ctrl.active _ (h.maps hu)) (i.s (φ u)).sol hy hw]
    have r := tailAxes_metric un q k
    simp only [ModeChart.frame,Function.comp_apply,ModeSite.familyFrame,ex] at r ⊢
    exact r
  unfold labelSquare
  simp_rw [e]
  rw [he.square_eq hf]
  unfold tailSquare
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← e,fe,fe,h.label_eq i hu hx' hy ex]

theorem Substitution.square_continuous (h : Substitution φ U d.ball M)
    (g : ControlledModes d p s) (hu : u ∈ U) (b : Tip) (j : Fin 3) (l : List Labels)
    {E : TangentBases} (he : (s (φ u)).orthonormal E) :
    Continuous (fun y => labelSquare (s ∘ φ) b j l u y (E y)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨z,za,hp,zy,w,act⟩ := g.cover y
  let i : ModeChart d := ⟨P,R,s,z,b,g.estimates z za hp w act⟩
  have cen := z.center_site
  rw [zy] at cen
  let x := fun t => (8:ℝ) • z.site.coord t
  have cx : ContinuousAt x y := (continuousAt_const (y:=(8:ℝ))).smul (z.site.coord_continuous cen.1)
  have hx : x y ∈ ball (0:C2) (1/4) := by
    simp only [x,cen.2,smul_zero]
    exact mem_ball_self (by norm_num)
  have cont : ContinuousAt (fun z => tailSquare (i.frame (φ u) z) (inputJet φ i l u z) j) (x y) := by
    have cf := (i.frame_control _ (h.maps hu) _ hx).1.continuousAt
    have ct := (h.jet_smooth i hu l (modeDisk_sub (ball_subset_closedBall hx))).continuousAt
    have hw := unitRegion_unit (i.frame_mem (h.maps hu) hx)
    unfold tailSquare
    exact tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun k _ =>
      (((tailEval_continuous hw j q k).comp cf).clm_apply ct).pow 2
  apply (cont.comp cx).congr_of_eventuallyEq
  filter_upwards [z.site.open_region.mem_nhds cen.1,cx (isOpen_ball.mem_nhds hx)] with t ht xt
  exact h.square_eq i hu xt ht (modeContraction_inv _) l j (he t)

end Length
end Ricci5.Kummer.Forms.IndependentMarking
