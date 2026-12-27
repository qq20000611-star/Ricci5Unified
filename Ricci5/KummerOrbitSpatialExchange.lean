import Ricci5.KummerOrbitResponseEnergy

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ}
  {F G : Labels × C2 → E} {p : Labels}

def spaceDiff (v : C2) (F : Labels × C2 → E) (z : Labels × C2) :=
  fderiv ℝ (fun y => F (z.1,y)) z.2 v

theorem SpatialJets.gradient (h : SpatialJets F d) :
    SpatialJets (fun z => fderiv ℝ (fun y => F (z.1,y)) z.2) d := by
  constructor
  · intro u hu x hx
    exact (((h.sm u hu).contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right
      (m:=∞) (by simp)).contDiffWithinAt
  intro k
  have e := (continuousMultilinearCurryRightEquiv' ℝ k C2 E).continuous.comp_continuousOn (h.ct (k+1))
  apply e.congr
  intro z _
  simp only [Function.comp_apply,iteratedFDeriv_succ_eq_comp_right,LinearIsometryEquiv.apply_symm_apply]

theorem SpatialJets.direction (h : SpatialJets F d) (v : C2) : SpatialJets (spaceDiff v F) d :=
  h.gradient.post (g:=fun L => L v) (fun _ _ => contDiffAt_id.clm_apply contDiffAt_const)
    (fun _ _ => rfl)

theorem SpatialJets.uniform_space_slope (h : SpatialJets F d)
    {u : ℝ → Labels} (cu : Continuous u) {K : Set ℝ} (hk : IsCompact K)
    (sub : MapsTo u K (ball (0:Labels) d)) {x : C2} (hx : x ∈ modeBall) (v : C2) :
    TendstoUniformlyOn (fun s : ℝ => fun t => s⁻¹ • (F (u t,x+s • v) - F (u t,x)))
      (fun t => spaceDiff v F (u t,x)) (𝓝[≠] 0) K := by
  obtain ⟨r,rp,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  let B := closedBall x r
  have m : x ∈ B := mem_closedBall_self rp.le
  have ct := h.gradient.continuous.mono (show (u '' K) ×ˢ B ⊆ spatialDomain d from
    prod_mono (mapsTo_iff_image_subset.mp sub) inc)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let D := ε/(1+‖v‖)
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨δ,lt,bd⟩ := Metric.uniformContinuousOn_iff.mp
    (((hk.image cu).prod (isCompact_closedBall x r)).uniformContinuousOn_of_continuous ct) D dp
  have l : Tendsto (fun s : ℝ => x+s • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const v)
  let R := min r (δ/2)
  have rp' : 0 < R := lt_min rp (half_pos lt)
  filter_upwards [l.eventually (closedBall_mem_nhds _ rp'),self_mem_nhdsWithin] with s hs sn
  intro t ht
  have i : closedBall x R ⊆ B := closedBall_subset_closedBall (min_le_left _ _)
  let f := fun y => F (u t,y)
  have a := (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le' (𝕜:=ℝ) (f:=f)
    (φ:=fderiv ℝ f x) (C:=D)
    (fun y hy => ((h.sm _ (sub ht)).contDiffAt (isOpen_ball.mem_nhds (inc (i hy)))).differentiableAt (by simp))
    (by
      intro y hy
      rw [←dist_eq_norm]
      apply le_of_lt
      apply bd (u t,y) ⟨mem_image_of_mem _ ht,i hy⟩ (u t,x) ⟨mem_image_of_mem _ ht,m⟩
      rw [Prod.dist_eq,dist_self]
      exact max_lt lt ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self lt))))
    (mem_closedBall_self rp'.le) hs
  have nz : s ≠ 0 := sn
  rw [add_sub_cancel_left,map_smul,norm_smul] at a
  rw [dist_comm,dist_eq_norm]
  change ‖s⁻¹ • (f (x+s • v) - f x) - fderiv ℝ f x v‖ < ε
  rw [←inv_smul_smul₀ nz (fderiv ℝ f x v),←smul_sub,norm_smul,norm_inv,
    inv_mul_lt_iff₀ (norm_pos_iff.mpr nz)]
  refine a.trans_lt ?_
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr nz)
  exact (mul_lt_mul_of_pos_left (by linarith : ‖v‖ < 1+‖v‖) dp).trans_eq
    (div_mul_cancel₀ _ (by positivity))


def LineLaw (F G : Labels × C2 → E) (p : Labels) (d : ℝ) : Prop :=
  ∀ (u : Labels) (t : ℝ), u+t • p ∈ ball (0:Labels) d → ∀ x ∈ modeBall,
    HasDerivAt (fun s : ℝ => F (u+s • p,x)) (G (u+t • p,x)) t

theorem MixedJets.line (h : MixedJets F d) (p : Labels) :
    LineLaw F (fun z => fderiv ℝ F z (p,0)) p d := by
  intro u t ht x hx
  have c : HasDerivAt (fun s : ℝ => (u+s • p,x)) (p,(0:C2)) t := by
    have q : HasDerivAt (fun s : ℝ => u+s • p) p t := by
      simpa using ((hasDerivAt_id' t).smul_const p).const_add u
    exact q.prodMk (hasDerivAt_const t x)
  have df := (h.diff (u+t • p,x) ⟨ht,hx⟩).hasFDerivAt
  have hh := df.comp_hasDerivAt t c
  exact hh

theorem LineLaw.direction (e : LineLaw F G p d) (f : SpatialJets F d) (g : SpatialJets G d)
    (v : C2) : LineLaw (spaceDiff v F) (spaceDiff v G) p d := by
  intro u t ht x hx
  let w := fun s : ℝ => u+s • p
  have cw : Continuous w := by unfold w; fun_prop
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (cw.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (show w t ∈ ball (0:Labels) d from ht)))
  let q := fun (s a : ℝ) => s⁻¹ • (F (w a,x+s • v) - F (w a,x))
  let l := fun (s a : ℝ) => s⁻¹ • (G (w a,x+s • v) - G (w a,x))
  have a : MapsTo w (closedBall t r) (ball (0:Labels) d) := sub
  have j := f.uniform_space_slope cw (isCompact_closedBall t r) a hx v
  have k := g.uniform_space_slope cw (isCompact_closedBall t r) a hx v
  refine hasDerivAt_of_tendstoUniformlyOn (f:=q) (f':=l) (g:=fun s => spaceDiff v F (w s,x))
    isOpen_ball (k.mono ball_subset_closedBall) ?_
    (fun s hs => j.tendsto_at (ball_subset_closedBall hs)) (mem_ball_self rp)
  have cv : Tendsto (fun s : ℝ => x+s • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const v)
  filter_upwards [cv.eventually (isOpen_ball.mem_nhds hx)] with s hs
  intro y hy
  have m := e u y (a (ball_subset_closedBall hy))
  exact ((m _ hs).sub (m _ hx)).const_smul _

theorem LineLaw.jets (e : LineLaw F G p d) (f : SpatialJets F d) (g : SpatialJets G d)
    (l : List C2) :
    LineLaw (fun z => jetList l (fun y => F (z.1,y)) z.2)
      (fun z => jetList l (fun y => G (z.1,y)) z.2) p d := by
  induction l generalizing F G with
  | nil => exact e
  | cons v l ih => exact ih (e.direction f g v) (f.direction v) (g.direction v)

end Ricci5.Kummer.Forms.IndependentMarking
