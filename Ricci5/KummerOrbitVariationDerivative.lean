import Ricci5.KummerOrbitVariationBanach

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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X : Labels → E} {S : Set Labels} {u : Labels}

theorem UniformChords.slope (q : UniformChords X S) (hu : S ∈ 𝓝 u) (p : Labels) :
    Tendsto (fun z : Labels × ℝ => z.2⁻¹ • (X (z.1 + z.2 • p) - X z.1))
      (𝓝 u ×ˢ 𝓝[≠] (0:ℝ)) (𝓝 (lineDeriv ℝ X u p)) := by
  let F := fun z : Labels × ℝ => z.2⁻¹ • (X (z.1 + z.2 • p) - X z.1)
  let l := 𝓝 u ×ˢ 𝓝[≠] (0:ℝ)
  have a : Tendsto Prod.fst l (𝓝 u) := tendsto_fst
  have b : Tendsto Prod.snd l (𝓝[≠] (0:ℝ)) := tendsto_snd
  have t : Tendsto (fun z : Labels × ℝ => z.1 + z.2 • p) l (𝓝 u) := by
    simpa using a.add ((b.mono_right nhdsWithin_le_nhds).smul_const p)
  have ca : Cauchy (Filter.map F l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε ep
    let e := ε/(‖p‖+1)
    have pe : 0 < e := by unfold e;positivity
    obtain ⟨δ,dp,h⟩ := q e pe
    let U := S ∩ ball u δ
    have m : U ∈ 𝓝 u := inter_mem hu (ball_mem_nhds u dp)
    let V := {z : Labels × ℝ | z.1 ∈ U ∧ z.1 + z.2 • p ∈ U ∧ z.2 ≠ 0}
    have mem : V ∈ l := inter_mem (a m) (inter_mem (t m) (b self_mem_nhdsWithin))
    refine ⟨F '' V,image_mem_map mem,?_⟩
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    have eq (x : Labels × ℝ) (hx : x ∈ V) :
        x.2⁻¹ • (x.1 + x.2 • p - x.1) = p := by
      rw [add_sub_cancel_left,inv_smul_smul₀ hx.2.2]
    have bd := h u (mem_of_mem_nhds hu) _ hz.1.1 hz.1.2 _ hz.2.1.1 hz.2.1.2
      _ hw.1.1 hw.1.2 _ hw.2.1.1 hw.2.1.2 _ _ ((eq z hz).trans (eq w hw).symm)
    rw [eq z hz] at bd
    rw [dist_eq_norm]
    exact bd.trans_lt ((mul_lt_mul_of_pos_left (lt_add_one ‖p‖) pe).trans_eq
      (div_mul_cancel₀ ε (by positivity : ‖p‖+1 ≠ 0)))
  obtain ⟨d,hd⟩ := CompleteSpace.complete ca
  have lim : Tendsto F l (𝓝 d) := hd
  have h : HasLineDerivAt ℝ X d u p := hasLineDerivAt_iff_tendsto_slope_zero.mpr
    (lim.comp (tendsto_const_nhds.prodMk tendsto_id))
  rw [h.lineDeriv]
  exact lim


theorem UniformChords.add (q : UniformChords X S) (hu : S ∈ 𝓝 u) (p r : Labels) :
    lineDeriv ℝ X u (p+r) = lineDeriv ℝ X u p + lineDeriv ℝ X u r := by
  have c : Tendsto (fun t : ℝ => (u,t)) (𝓝[≠] 0) (𝓝 u ×ˢ 𝓝[≠] 0) :=
    tendsto_const_nhds.prodMk tendsto_id
  have b : Tendsto (fun t : ℝ => u+t • p) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  apply tendsto_nhds_unique ((q.slope hu (p+r)).comp c)
  apply (((q.slope hu p).comp c).add ((q.slope hu r).comp (b.prodMk tendsto_id))).congr
  intro t
  simp only [Function.comp_apply,id_eq,smul_add,←add_assoc,smul_sub]
  abel

def UniformChords.derivative (q : UniformChords X S) (hu : S ∈ 𝓝 u) : Labels →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := lineDeriv ℝ X u
    map_add' := q.add hu
    map_smul' := fun _ _ => lineDeriv_smul }

theorem UniformChords.strict (q : UniformChords X S) (hu : S ∈ 𝓝 u) :
    HasStrictFDerivAt X (q.derivative hu) u := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε ep
  obtain ⟨δ,dp,h⟩ := q ε ep
  have m : S ∩ ball u δ ∈ 𝓝 u := inter_mem hu (ball_mem_nhds u dp)
  filter_upwards [prod_mem_nhds m m] with a ha
  let p := a.1-a.2
  have t : Tendsto (fun r : ℝ => u+r • p) (𝓝[≠] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  have l : Tendsto (fun r : ℝ => r⁻¹ • (X (u+r • p)-X u)) (𝓝[≠] 0)
      (𝓝 (lineDeriv ℝ X u p)) :=
    (q.slope hu p).comp (tendsto_const_nhds.prodMk tendsto_id)
  apply le_of_tendsto ((tendsto_const_nhds (x:=X a.1-X a.2)).sub l).norm
  filter_upwards [t.eventually m,self_mem_nhdsWithin] with r hr rn
  have eq : (1:ℝ) • (a.1-a.2) = r⁻¹ • (u+r • p-u) := by
    rw [one_smul,add_sub_cancel_left,inv_smul_smul₀ (show r ≠ 0 from rn)]
  have hu' := mem_of_mem_nhds m
  simpa only [one_smul] using h u hu'.1 _ ha.2.1 ha.2.2 _ ha.1.1 ha.1.2
    u hu'.1 hu'.2 _ hr.1 hr.2 _ _ eq


theorem UniformChords.cOne (q : UniformChords X S) {U : Set Labels}
    (op : IsOpen U) (sub : U ⊆ S) : ContDiffOn ℝ 1 X U := by
  have m (u) (hu : u ∈ U) : S ∈ 𝓝 u := mem_of_superset (op.mem_nhds hu) sub
  have diff (u) (hu : u ∈ U) := (q.strict (m u hu)).hasFDerivAt
  rw [show (1:WithTop ℕ∞) = 0+1 from (zero_add _).symm,
    contDiffOn_succ_iff_fderiv_of_isOpen op,contDiffOn_zero]
  refine ⟨fun u hu => (diff u hu).differentiableAt.differentiableWithinAt,by simp,?_⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨δ,dp,h⟩ := q _ (half_pos ep)
  have mm := inter_mem (op.mem_nhds hx) (ball_mem_nhds x dp)
  filter_upwards [mm] with y hy
  rw [dist_eq_norm,(diff y hy.1).fderiv,(diff x hx).fderiv]
  apply lt_of_le_of_lt _ (half_lt_self ep)
  apply ContinuousLinearMap.opNorm_le_bound _ (half_pos ep).le
  intro p
  have slope (v : Labels) (hv : v ∈ U) :
      Tendsto (fun t : ℝ => t⁻¹ • (X (v+t • p) - X v)) (𝓝[≠] 0)
        (𝓝 (q.derivative (m v hv) p)) :=
    (q.slope (m v hv) p).comp (tendsto_const_nhds.prodMk tendsto_id)
  have near (v : Labels) : Tendsto (fun t : ℝ => v+t • p) (𝓝[≠] 0) (𝓝 v) := by
    simpa using (tendsto_const_nhds (x:=v)).add
      ((tendsto_id.mono_right (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ) (a:=0))).smul_const p)
  apply le_of_tendsto ((slope y hy.1).sub (slope x hx)).norm
  filter_upwards [(near y).eventually (inter_mem (m y hy.1) (isOpen_ball.mem_nhds hy.2)),
    (near x).eventually (inter_mem (m x hx) (ball_mem_nhds x dp)),self_mem_nhdsWithin]
    with t ht hk tn
  have eq (v : Labels) : t⁻¹ • (v+t • p-v) = p := by
    rw [add_sub_cancel_left,inv_smul_smul₀ (show t ≠ 0 from tn)]
  have b := h x (sub hx) y (sub hy.1) hy.2 _ ht.1 ht.2 x (sub hx) (mem_ball_self dp)
    _ hk.1 hk.2 _ _ ((eq y).trans (eq x).symm)
  rwa [eq y] at b

end Ricci5.Kummer.Forms.IndependentMarking
