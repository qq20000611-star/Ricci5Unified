import Ricci5.KummerOrbitChartJetPost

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
local instance instChartJetMixedTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set Labels} {F : ι → Labels → C2 → E} {δ : ι → ℝ}

theorem common_list_directions {N : ℕ}
    (l : List C2) (hs : Short l) (hl : l.length ≤ N) :
    ∃ n : ℕ, n ≤ N ∧ n = l.length ∧ ∃ v : Fin n → C2, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ f : C2 → E, ContDiffOn ℝ ∞ f modeBall → ∀ x ∈ modeBall, jetList l f x = iteratedFDeriv ℝ n f x v := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0,by omega,rfl,0,by simp,fun _ _ _ _ => (iteratedFDeriv_zero_apply _).symm⟩
  | append_singleton l w ih =>
    have sh : Short l := fun z hz => hs z (List.mem_append_left _ hz)
    have len : l.length < N := by simp at hl;omega
    obtain ⟨n,_,en,v,hv,e⟩ := ih sh len.le
    refine ⟨n+1,by omega,by simp [en],Fin.cons w v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hs w (by simp)
      | succ i => simpa using hv i
    intro f h x hx
    have eq : jetList l f =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ n f y v :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ modeBall from isOpen_ball.mem_nhds hx)
        fun y hy => e f h y hy
    have d := (h.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m:=n) (by exact_mod_cast (WithTop.coe_lt_top n))
    rw [d.iteratedFDeriv_succ_apply_left',Fin.tail_cons,Fin.cons_zero,jet_append]
    exact DFunLike.congr_fun eq.fderiv_eq w



theorem chart_control_of_mixed (op : IsOpen S)
    (sm : ∀ i a, a ∈ S → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (uncurry (F i)) (a,x))
    (bd : ∀ n k, MixedInteriorBounds (fun _ => S) δ F n k (1/4)) :
    ∃ H : ℕ → ℕ → ℝ, ∀ i, ChartJetControl S (F i) (fun n k => H n k * δ i) := by
  choose H _ cap using bd
  refine ⟨H,?_⟩
  intro i u hu x hx
  have bx := modeDisk_sub (ball_subset_closedBall hx)
  have s (a) (ha : a ∈ S) : ContDiffOn ℝ ∞ (F i a) modeBall := by
    intro y hy
    exact ((sm i a ha y hy).comp (f:=fun w : C2 => (a,w)) y
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  refine ⟨(s u hu).contDiffAt (isOpen_ball.mem_nhds bx),?_⟩
  intro k t sh len
  obtain ⟨j,le,_,v,hv,eq⟩ := common_list_directions (E:=E) t sh len
  let L : (C2 [×j]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ v
  let f := fun a => iteratedFDeriv ℝ j (F i a) x
  have df (a) (ha : a ∈ S) : ContDiffAt ℝ ∞ f a :=
    (spatial_partial_smooth (sm i a ha x bx) j).comp (f:=fun w : Labels => (w,x)) a
      (contDiffAt_id.prodMk contDiffAt_const)
  have e : (fun a => jetList t (F i a) x) =ᶠ[𝓝 u] L ∘ f := by
    filter_upwards [op.mem_nhds hu] with a ha
    exact eq _ (s a ha) _ bx
  refine ⟨(L.contDiff.contDiffAt.comp u (df u hu)).congr_of_eventuallyEq e,?_⟩
  intro n
  rw [(e.iteratedFDeriv ℝ n).self_of_nhds]
  apply grid_frechet_bound (L.contDiff.contDiffAt.comp u (df u hu))
  intro l hl el
  have reg : ∀ᶠ a in 𝓝 u, ContDiffAt ℝ ∞ f a :=
    (show ∀ᶠ a in 𝓝 u, a ∈ S from op.mem_nhds hu).mono fun a ha => df a ha
  rw [(labelJet_linear l L reg).self_of_nhds]
  change ‖labelJet l f u v‖ ≤ _
  exact ((labelJet l f u).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun a _ => hv a))).trans
        ((grid_label_bound (df u hu) hl).trans (by rw [el];exact (cap n k i u hu j le x hx).1)))


variable {f : Labels → C2 → E} {H : ℕ → ℕ → ℝ}

theorem ChartJetControl.delta_holder (h : ChartJetControl S f H)
    (op : IsOpen S) (cv : Convex ℝ S) {u : Labels} {l : List ModeIncrement}
    (g : ModeGrid S l u) {r : ℝ} (hr : r ≤ 1/4) (k : ℕ) :
    ModeBound (modeDelta l f u) r k (H l.length (k+1)) := by
  let V := modeDelta l f u
  have sm : ContDiffOn ℝ ∞ V (ball (0:C2) (1/4)) :=
    fun x hx => (g.space_reg fun a ha => (h a ha x hx).1).contDiffWithinAt
  have sub : ball (0:C2) r ⊆ ball 0 (1/4) := ball_subset_ball hr
  intro j hj x hx
  have bx := sub hx
  constructor
  · apply multi_norm_of_unit_ball
    intro v hv
    obtain ⟨t,sh,len,eq⟩ := smooth_direction_list isOpen_ball sm v hv
    rw [eq x bx]
    exact h.delta op cv g bx (k+1) t sh (by omega)
  intro y hy α ha
  have by' := sub hy
  apply multi_norm_of_unit_ball
  intro v hv
  obtain ⟨t,sh,len,eq⟩ := smooth_direction_list isOpen_ball sm v hv
  rw [_root_.sub_apply,eq x bx,eq y by']
  have hp : 0 ≤ H l.length (k+1) := (norm_nonneg _).trans
    (h.delta op cv g bx (k+1) t sh (by omega))
  have df (z) (hz : z ∈ ball (0:C2) (1/4)) :=
    (jet_smooth t (sm.contDiffAt (isOpen_ball.mem_nhds hz))).differentiableAt (by simp)
  have bound (z) (hz : z ∈ ball (0:C2) (1/4)) :
      ‖fderiv ℝ (jetList t V) z‖ ≤ H l.length (k+1) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hp
    intro w hw
    have sh' : Short (t ++ [w]) := by
      intro a h'
      rcases List.mem_append.mp h' with m|m
      · exact sh _ m
      rw [List.mem_singleton.mp m]
      exact hw.le
    have b := h.delta op cv g hz (k+1) _ sh' (by simp [len,hj])
    rw [jet_append] at b
    exact b
  apply ((convex_ball (0:C2) (1/4)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) df bound by' bx).trans
  rw [← dist_eq_norm]
  apply mul_le_mul_of_nonneg_left _ hp
  have lt : dist x y ≤ 1 := by linarith [dist_triangle_right x y 0,mem_ball.mp bx,mem_ball.mp by']
  simpa using Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x:=x) (y:=y)) lt ha.1.le ha.2

theorem chart_mixed_of_normalized (op : IsOpen S) (cv : Convex ℝ S) (dp : ∀ i, 0 < δ i)
    (sm : ∀ i a, a ∈ S → ∀ x ∈ modeBall, ContDiffAt ℝ ∞ (uncurry (F i)) (a,x))
    (h : ∀ i, ChartJetControl S (fun a => (δ i)⁻¹ • F i a) H)
    (n k : ℕ) {r : ℝ} (hr : r ≤ 1/4) :
    MixedInteriorBounds (fun _ => S) δ F n k r := by
  have sub : ball (0:C2) r ⊆ modeBall := ball_subset_ball (by linarith)
  apply grid_to_mixed (fun _ => op) (fun i a ha x hx => sm i a ha x (sub hx))
  refine ⟨|H n (k+1)|,abs_nonneg _,?_⟩
  intro g
  let i := g.idx
  let t := g.steps
  let V := modeDelta t (F i) g.base
  have b := (h i).delta_holder op cv g.grid hr k
  let L := (δ i)⁻¹ • LinearMap.id (R:=ℝ) (M:=C2 → E)
  have e : modeDelta t (fun a => (δ i)⁻¹ • F i a) g.base = (δ i)⁻¹ • V :=
    congrFun (modeDelta_linear L t (F i)) g.base
  rw [show g.steps = t from rfl,e,show t.length = n from g.len] at b
  have d (x) (hx : x ∈ ball (0:C2) r) : ContDiffAt ℝ ∞ V x :=
    g.grid.space_reg fun a ha => (sm i a ha x (sub hx)).comp
      (f:=fun y : C2 => (a,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  intro j hj x hx
  obtain ⟨p,q⟩ := b j hj x hx
  have a := dp i
  rw [iteratedFDeriv_const_smul_apply ((d x hx).of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,mul_comm] at p
  refine ⟨p.trans (mul_le_mul_of_nonneg_right (le_abs_self _) a.le),?_⟩
  intro y hy α ha
  have w := q y hy α ha
  rw [iteratedFDeriv_const_smul_apply ((d x hx).of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((d y hy).of_le (by simp)),← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),inv_mul_le_iff₀ a,← mul_assoc,mul_comm (δ i)] at w
  exact w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) a.le)
    (Real.rpow_nonneg dist_nonneg _))


theorem ChartJetControl.contract (h : ChartJetControl S f H) (op : IsOpen S) :
    ChartJetControl S (fun a => f a ∘ modeContraction) H := by
  intro u hu x hx
  have m := modeContraction_inside (modeDisk_sub (ball_subset_closedBall hx))
  refine ⟨(h u hu _ m).1.comp x modeContraction_smooth.contDiffAt,?_⟩
  intro n t sh le
  obtain ⟨p,q⟩ := (h u hu _ m).2 n t sh le
  let c := (1/8:ℝ)^t.length
  have e : (fun a => jetList t (f a ∘ modeContraction) x) =ᶠ[𝓝 u]
      c • (fun a => jetList t (f a) (modeContraction x)) := by
    filter_upwards [op.mem_nhds hu] with a ha
    exact jet_zoom_at t 0 x (1/8) (h a ha _ m).1
  refine ⟨(p.const_smul c).congr_of_eventuallyEq e,?_⟩
  intro j
  rw [(e.iteratedFDeriv ℝ j).self_of_nhds,iteratedFDeriv_const_smul_apply (p.of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by unfold c;positivity : 0 ≤ c)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (q j)

end Ricci5.Kummer.Forms.IndependentMarking
