import Ricci5.KummerOrbitSlopeCauchy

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Labels → E} {u : Labels}

def StrictLines (f : Labels → E) (u : Labels) : Prop :=
  ∀ p : Labels, Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (f (z.1+z.2 • p)-f z.1))
    (𝓝 u ×ˢ stepFilter) (𝓝 (lineDeriv ℝ f u p))

theorem StrictLines.line (q : StrictLines f u) (p : Labels) :
    HasLineDerivAt ℝ f (lineDeriv ℝ f u p) u p :=
  hasLineDerivAt_iff_tendsto_slope_zero.mpr
    ((q p).comp (tendsto_const_nhds.prodMk tendsto_id))

theorem StrictLines.add (q : StrictLines f u) (p r : Labels) :
    lineDeriv ℝ f u (p+r) = lineDeriv ℝ f u p + lineDeriv ℝ f u r := by
  have c : Tendsto (fun t : ℝ => (u,t)) (𝓝[≠] 0) (𝓝 u ×ˢ 𝓝[≠] 0) :=
    tendsto_const_nhds.prodMk tendsto_id
  have b : Tendsto (fun t : ℝ => u+t • p) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  apply tendsto_nhds_unique ((q (p+r)).comp c)
  apply (((q p).comp c).add ((q r).comp (b.prodMk tendsto_id))).congr
  intro t
  simp only [Function.comp_apply,id_eq,smul_add,←add_assoc,smul_sub]
  abel

def StrictLines.derivative (q : StrictLines f u) : Labels →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := lineDeriv ℝ f u
    map_add' := q.add
    map_smul' := fun _ _ => lineDeriv_smul }

theorem line_shift {p : Labels} {t : ℝ} {w : E}
    (h : HasLineDerivAt ℝ f w (u+t • p) p) :
    HasDerivAt (fun s : ℝ => f (u+s • p)) w t := by
  have l : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
  have m : HasDerivAt (fun s : ℝ => f (u+t • p+s • p)) w (t-t) := by
    rw [sub_self];exact h
  have a := m.scomp (h:=fun s : ℝ => s-t) t l
  simpa only [Function.comp_def,sub_smul,add_sub_cancel,one_smul,
    show ∀ s : ℝ, u + t • p + (s • p - t • p) = u+s • p from fun s => by abel] using a

theorem line_to_fderiv {D : Labels → Labels →L[ℝ] E} (c : ContinuousAt D u)
    (h : ∀ᶠ y in 𝓝 u, ∀ p, HasLineDerivAt ℝ f (D y p) y p) :
    HasFDerivAt f (D u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε ep
  obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((c.eventually (ball_mem_nhds _ ep)).and h)
  filter_upwards [closedBall_mem_nhds (0:Labels) rp] with p hp
  have m (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : u+s • p ∈ closedBall u r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_zero_iff.mp hp)
  have t := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=fun s : ℝ => f (u+s • p)-s • D u p)
    (f':=fun s : ℝ => D (u+s • p) p-D u p) (C:=ε*‖p‖) (by
      intro s hs
      have q : HasDerivAt (fun t : ℝ => t • D u p) (D u p) s := by
        simpa using (hasDerivAt_id' s).smul_const (D u p)
      exact ((line_shift ((sub (m s hs)).2 p)).sub q).hasDerivWithinAt) (by
      intro s hs
      have b := mem_ball.mp (sub (m s ⟨hs.1,hs.2.le⟩)).1
      rw [dist_eq_norm] at b
      exact ((D (u+s • p)-D u).le_opNorm p).trans (mul_le_mul_of_nonneg_right b.le (norm_nonneg _)))
  simpa only [one_smul,zero_smul,add_zero,sub_zero,sub_right_comm] using t


theorem line_differentiable (q : ∀ᶠ y in 𝓝 u, StrictLines f y)
    (ct : ∀ p, ContinuousAt (fun y => lineDeriv ℝ f y p) u) : DifferentiableAt ℝ f u := by
  classical
  let D := fun y => if h : StrictLines f y then h.derivative else 0
  have e (y) (hy : StrictLines f y) (p) : D y p = lineDeriv ℝ f y p := by
    unfold D
    rw [dite_eq_left hy]
    rfl
  have c : ContinuousAt D u := by
    apply continuousAt_clm_apply.mpr
    intro p
    apply (ct p).congr_of_eventuallyEq
    filter_upwards [q] with y hy using e y hy p
  apply (line_to_fderiv (f:=f) c ?_).differentiableAt
  filter_upwards [q] with y hy
  intro p
  rw [e y hy]
  exact hy.line p

variable {d : ℝ} {F : Labels × C2 → E}

def paramLine (F : Labels × C2 → E) (p : Labels) (z : Labels × C2) :=
  lineDeriv ℝ (fun u => F (u,z.2)) z.1 p

theorem joint_of_lines (h : SpatialJets F d)
    (q : ∀ z ∈ spatialDomain d, StrictLines (fun u => F (u,z.2)) z.1)
    (ct : ∀ p, ContinuousOn (paramLine F p) (spatialDomain d)) :
    ContDiffOn ℝ 1 F (spatialDomain d) := by
  have df (z) (hz : z ∈ spatialDomain d) : DifferentiableAt ℝ (fun u => F (u,z.2)) z.1 := by
    apply line_differentiable
    · filter_upwards [isOpen_ball.mem_nhds hz.1] with u hu using q (u,z.2) ⟨hu,hz.2⟩
    · intro p
      have c : ContinuousAt (fun u : Labels => (u,z.2)) z.1 := continuousAt_id.prodMk_nhds continuousAt_const
      exact ((ct p).continuousAt ((spatialDomain_open d).mem_nhds hz)).comp
        (f:=fun u : Labels => (u,z.2)) c
  refine joint_cOne (spatialDomain_open d) (fun u x => F (u,x)) ?_ (fun z hz =>
    ((h.sm _ hz.1).contDiffAt (isOpen_ball.mem_nhds hz.2)).differentiableAt (by simp)) (h.ct 1)
  intro z hz
  refine ⟨df z hz,?_⟩
  apply continuousAt_clm_apply.mpr
  intro p
  apply ((ct p).continuousAt ((spatialDomain_open d).mem_nhds hz)).congr_of_eventuallyEq
  filter_upwards [(spatialDomain_open d).mem_nhds hz] with y hy
  exact ((df y hy).hasFDerivAt.hasLineDerivAt p).lineDeriv.symm

end Ricci5.Kummer.Forms.IndependentMarking
