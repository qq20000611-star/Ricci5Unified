import Ricci5.KummerOrbitLinkCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


theorem link_frame_jets {η : ℝ} (hp : 0 < η) (D : ℝ) (m : ℕ) (s : Bool) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) (b : Tip)
      (p : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      (M.tip b).scale.a/r ≤ D →
      ∀ x : C2, let z := zoom (frameCenter p r) θ θ x
      ‖z‖ ≤ 2 → η ≤ ‖z.2‖ →
      ∀ l : List C2, Short l → l.length ≤ m →
      ‖jetList l (M.scaledFrame (.cap b s) p θ (θ*r^2)) x‖ ≤ G := by
  let δ := Real.sqrt (η/4)
  have hd : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  let K := linkSet δ η (linkBound δ D)
  obtain ⟨G,hg,bd⟩ := compact_affine_jets (linkSet_compact δ η (linkBound δ D)) m
    (linkValue_smooth s hd hp)
  refine ⟨G,hg,?_⟩
  intro M b p r θ hr ht hi x z hz sep l short len
  have nz := norm_pos_iff.mp (hp.trans_le sep)
  have rad : 2*δ^2 < radiusSq z := by
    rw [show δ^2 = η/4 from Real.sq_sqrt (by positivity),radiusSq,CapMetric.weight]
    nlinarith only [sep,hp,mul_nonneg (norm_nonneg z.2) (Complex.normSq_nonneg z.1)]
  apply frame_norm_read hg
  intro j v w hv hw
  let u := linkData (M.tip b) r δ z.2 j v w
  let o := (u,frameCenter p r)
  let A := (0 : C2 →L[ℝ] LinkData).prod (stretchMap θ θ)
  have small (y : C2) (hy : ‖y‖ ≤ 1) : ‖A y‖ ≤ 1 := by
    have e : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    change ‖((0:LinkData),stretchMap θ θ y)‖ ≤ 1
    rw [Prod.norm_def,max_le_iff,norm_zero]
    exact ⟨zero_le_one,stretch_bound e e hy⟩
  let g := zoom (frameCenter p r) θ θ
  have add (y : C2) : o + A y = (u,g y) := by simp [o,A,g,zoom]
  have mem : o + A x ∈ K := by
    rw [add]
    exact linkSet_mem (M.tip b) hd hr hi hz sep j hv hw
  let F := M.scaledFrame (.cap b s) p θ (θ*r^2)
  have ge : frameRead j v w ∘ F =ᶠ[𝓝 x] fun y => linkValue s (o + A y) := by
    simp only [add,show F = _ from M.scaledFrame_unit (.cap b s) p ht.1 hr]
    exact (link_value_germ M b s hr hd nz rad j v w).comp_tendsto
      ((zoom_smooth _ _ _).continuous.continuousAt (x:=x))
  rw [← jet_linear l (frameRead j v w) (M.scaledFrame_smooth _ _ _ _ x),
    (jet_germ l ge).self_of_nhds]
  exact bd o A small x mem l short len

theorem away_frame_bound {η : ℝ} (hp : 0 < η) (D : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) {a θ : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ≤ D*a) →
    M.AwayFrameBound a G θ η := by
  obtain ⟨G₀,p₀,h₀⟩ := link_frame_jets hp D 8 false
  obtain ⟨G₁,_,h₁⟩ := link_frame_jets hp D 8 true
  refine ⟨max G₀ G₁,le_max_of_le_left p₀,?_⟩
  intro M a θ ha ht upper b s p hs _ r x hx sep l short len
  have ar : a ≤ r := radius_lower ha _
  have rp := ha.trans_le ar
  have dp := pos_of_mul_pos_left ((M.tip b).scale.ha.trans_le (upper b)) ha.le
  have hi : (M.tip b).scale.a/r ≤ D :=
    (div_le_iff₀ rp).mpr ((upper b).trans (mul_le_mul_of_nonneg_left ar dp.le))
  have hz := mem_closedBall_zero_iff.mp (frameRegion_mem ha b s p hs ht hx).1.2
  cases s
  · exact (h₀ M b p.val rp ht hi x hz sep l short len).trans (le_max_left _ _)
  · exact (h₁ M b p.val rp ht hi x hz sep l short len).trans (le_max_right _ _)

theorem uniform_cap_frame {d : ℝ} (hd : 0 < d) (D : ℝ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ (M : IndependentMarking) {a θ : ℝ}, 0 < a →
    θ ∈ Ioc (0:ℝ) (1/64) → (∀ b, (M.tip b).scale.a ∈ Icc (d*a) (D*a)) →
    M.CapFrameBound a Z θ := by
  obtain ⟨G,gp,reduce⟩ := cap_frame_from_away hd D
  obtain ⟨L,_,away⟩ := away_frame_bound (boltWidth_pos hd) D
  exact ⟨max G L,le_max_of_le_left gp,fun M _ _ ha ht strip =>
    reduce M ha ht strip (away M ha ht (fun b => (strip b).2))⟩

end Ricci5.Kummer.Forms.IndependentMarking
