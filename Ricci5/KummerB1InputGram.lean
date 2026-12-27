import Ricci5.KummerB1Substitution

/-! Smoothness of the family and Gram matrix derivatives in the input coordinates. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
open PeriodChart
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

namespace Length

variable [FlatShape] {c C : ℝ} {d : ModeConstants c C}
    {φ : Labels → Labels} {U : Set Labels} {M : ℕ → ℝ} {u p : Labels}
    {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R}

/-- Joint smoothness of tensors and modes in a single chart at each point. -/
def JointOn (l : ℝ) (d : ModeConstants c C) (s : Labels → ModeSlice P R) (U : Set Labels) : Prop :=
  ∀ y, ∃ z : ScaleChart (relativeFloor c) (shiftFactor c C),
    z.a = R^8 ∧ z.M.atlas = P ∧ z.y = y ∧ z.width d.θ ∧ z.site.active z.M.collarAtlas ∧
    z.site.coord y = 0 ∧ ModeJoint s U z.site ∧
    ∀ u ∈ U, ∀ x ∈ ball (0:C2) (1/4),
      ContDiffAt ℝ ∞ (fun q : Labels × C2 => expand l (z.site.familyFrame s q.1 q.2)) (u,x) ∧
      ContDiffAt ℝ ∞ (fun q : Labels × C2 =>
        l^2 • metricEntries (z.site.familyFrame s q.1 q.2)) (u,x)

theorem Substitution.joint (h : Substitution φ U d.ball M)
    {l : ℝ} (g : Joint l d s) : JointOn l d (s ∘ φ) U := by
  let T := fun z : Labels × C2 => (φ z.1,z.2)
  have sm (u) (hu : u ∈ U) (x : C2) : ContDiffAt ℝ ∞ T (u,x) :=
    ((h.smooth u hu).comp _ contDiffAt_fst).prodMk contDiffAt_snd
  intro y
  obtain ⟨z,za,ma,zy,zw,act,cen,mo,reg⟩ := g y
  refine ⟨z,za,ma,zy,zw,act,cen,?_,?_⟩
  · have tsm : ContDiffOn ℝ ∞ T (U ×ˢ ball 0 (1/4)) := fun z hz =>
      (sm z.1 hz.1 z.2).contDiffWithinAt
    have m : MapsTo T (U ×ˢ ball 0 (1/4)) (d.ball ×ˢ ball 0 (1/4)) :=
      fun _ e => ⟨h.maps e.1,e.2⟩
    intro i
    have a₁ := (mo i).1.comp tsm m
    have a₂ := (mo i).2.1.comp tsm m
    have a₃ := (mo i).2.2.comp tsm m
    simp only [Function.comp_def,T] at a₁ a₂ a₃ ⊢
    exact ⟨a₁,a₂,a₃⟩
  intro v hv x hx
  have r := reg (φ v) (h.maps hv) x hx
  have c₁ := r.1.comp (v,x) (sm v hv x)
  have c₂ := r.2.comp (v,x) (sm v hv x)
  exact ⟨c₁,c₂⟩

theorem inputGram (d : ModeConstants c C) (ε : ℝ) (M : ℕ → ℝ)
    {l : ℝ} (hl : 0 < l) (hC : 0 < C) :
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧
    ∀ {φ U}, Substitution φ U d.ball M →
    ∀ {P : BackgroundScale} {R : ℝ} {s : Labels → ModeSlice P R} {p : Labels},
    GluingFamily d ε p s → ∀ E : Labels → TangentBases,
    (∀ v ∈ U, isFrame l (s (φ v)) (E v)) → ∀ v ∈ U, ∀ n i k,
      ‖iteratedFDeriv ℝ n (fun z => gram l (s (φ z)) (E z) i k -
        (if i = k then 1 else 0)) v‖ ≤ L n * (l*R^8)^4 := by
  obtain ⟨K,_,bound⟩ := gram_rate d ε hC
  refine ⟨fun n => frechetCompCost M K n / l^4,
    fun _ => div_pos (frechetCompCost_pos _ _ _) (pow_pos hl _),?_⟩
  intro φ U h P R s p g E he v hv n i k
  let f := fun z => prescribedGram (R^8) p z i k - (if i = k then 1 else 0)
  have sm : ContDiffAt ℝ ∞ f (φ v) := by
    unfold f prescribedGram
    exact (contDiffAt_const.add ((gramPolynomial_smooth i k).contDiffAt.comp _
      ((relativePeriod_smooth (R^8) p).contDiffAt.of_le le_top))).sub contDiffAt_const
  have m : (fun z => gram l (s (φ z)) (E z) i k - (if i = k then 1 else 0)) =ᶠ[𝓝 v]
      f ∘ φ := by
    filter_upwards [h.op.mem_nhds hv] with z hz
    rw [gram_eq hl,g.actual_gram (h.maps hz) _ ((frame_iff hl _ _).mp (he z hz))]
    rfl
  rw [(m.iteratedFDeriv ℝ n).self_of_nhds]
  apply (h.weighted (B:=K) hv sm (by positivity : 0 ≤ (R^8)^4)
    (fun t => bound g _ (h.maps hv) t i k) n).trans_eq
  field_simp

end Length
end Ricci5.Kummer.Forms.IndependentMarking
