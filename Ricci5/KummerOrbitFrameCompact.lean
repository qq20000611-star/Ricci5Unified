import Ricci5.KummerOrbitPrescribedFrame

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-- The scale ratio and the rescaled fibre cannot vanish together. -/
def frameRegion : Set (ℝ × C2) :=
  (Icc (0:ℝ) 1 ×ˢ closedBall (0:C2) 2) ∩ {z | 1/4 ≤ z.1 + ‖z.2.2‖}

theorem frameRegion_compact : IsCompact frameRegion :=
  (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd.snd.norm))

def frameCenter (p : C2) (ρ : ℝ) : C2 := (p.1,(ρ^2)⁻¹ • p.2)

theorem frameRegion_mem {a : ℝ} (ha : 0 < a) (b : Tip) (s : Bool) (p : affineDomain)
    (hs : ‖p.val.1‖ ≤ 1) {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) (1/64))
    {x : C2} (hx : x ∈ closedBall (0:C2) 2) :
    let ρ := radiusAt a (chartParam b s p)
    (a/ρ,zoom (frameCenter p.val ρ) θ θ x) ∈ frameRegion := by
  intro ρ
  have ar : a ≤ ρ := radius_lower ha _
  have rp := ha.trans_le ar
  obtain ⟨_,w,h⟩ := cap_radius_bounds ha b s p
  change ‖p.val.2‖ ≤ ρ^2 at w
  change ρ^2 ≤ a^2 + radiusSq p.val at h
  let o := frameCenter p.val ρ
  have oe : ‖o.2‖ = ‖p.val.2‖ / ρ^2 := by
    change ‖(ρ^2)⁻¹ • p.val.2‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_eq_inv_mul]
  have ob : ‖o‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff,oe]
    exact ⟨hs,(div_le_one (by positivity)).mpr w⟩
  have low : 1 ≤ a/ρ + 2*‖o.2‖ := by
    have ub : radiusSq p.val ≤ ‖p.val.2‖ * 2 := by
      unfold radiusSq CapMetric.weight
      rw [Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg p.val.1]) (norm_nonneg _)
    rw [oe]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ar ha.le]
  have d : ‖stretchMap θ θ x‖ ≤ 1/32 := by
    change ‖θ • x‖ ≤ 1/32
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_le_mul ht.2 (mem_closedBall_zero_iff.mp hx) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  refine ⟨⟨⟨div_nonneg ha.le rp.le,(div_le_one rp).mpr ar⟩,
    mem_closedBall_zero_iff.mpr ((norm_add_le o _).trans ((add_le_add ob d).trans (by norm_num)))⟩,?_⟩
  change 1/4 ≤ a/ρ + ‖o.2 + (stretchMap θ θ x).2‖
  have e := norm_sub_le (o.2 + (stretchMap θ θ x).2) (stretchMap θ θ x).2
  rw [add_sub_cancel_right] at e
  linarith only [low,div_nonneg ha.le rp.le,(norm_snd_le _).trans d,e]

theorem compact_affine_jets {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Set D} (hk : IsCompact K) (m : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : D → E},
    (∀ z ∈ K, ContDiffAt ℝ ∞ B z) →
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (o : D) (A : C2 →L[ℝ] D), (∀ v, ‖v‖ ≤ 1 → ‖A v‖ ≤ 1) →
      ∀ x, o + A x ∈ K → ∀ l : List C2, Short l → l.length ≤ m →
      ‖jetList l (fun y => B (o + A y)) x‖ ≤ J := by
  induction m with
  | zero =>
    intro E _ _ B sm
    obtain ⟨J,bd⟩ := hk.exists_bound_of_continuousOn
      (show ContinuousOn B K from fun z hz => (sm z hz).continuousAt.continuousWithinAt)
    refine ⟨max 0 J,le_max_left _ _,?_⟩
    intro o A _ x hx l _ len
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact (bd _ hx).trans (le_max_right _ _)
  | succ m ih =>
    intro E _ _ B sm
    obtain ⟨G,bg⟩ := hk.exists_bound_of_continuousOn
      (show ContinuousOn B K from fun z hz => (sm z hz).continuousAt.continuousWithinAt)
    have ds : ∀ z ∈ K, ContDiffAt ℝ ∞ (fderiv ℝ B) z :=
      fun z hz => (sm z hz).fderiv_right (by simp)
    obtain ⟨J,jp,bd⟩ := ih ds
    refine ⟨max G J,le_max_of_le_right jp,?_⟩
    intro o A ha x hx l hs len
    cases l with
    | nil => exact (bg _ hx).trans (le_max_left _ _)
    | cons v l =>
      obtain ⟨hv,ls⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hs
      let g := fun y => o + A y
      let L := ContinuousLinearMap.apply ℝ E (A v)
      have sg : ContDiff ℝ ∞ g := contDiff_const.add A.contDiff
      have ge : along v (B ∘ g) =ᶠ[𝓝 x] L ∘ (fderiv ℝ B ∘ g) := by
        have ev : ∀ᶠ z in 𝓝 (g x), DifferentiableAt ℝ B z :=
          ((sm _ hx).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono
            fun _ h => h.differentiableAt (by simp)
        filter_upwards [sg.continuous.continuousAt.eventually ev] with z hz
        unfold along
        rw [fderiv_comp _ hz (sg.differentiable (by simp) _)]
        simp [g,fderiv_const_add,L]
      change ‖jetList l (along v (B ∘ g)) x‖ ≤ _
      rw [(jet_germ l ge).self_of_nhds,jet_linear l L ((ds _ hx).comp x sg.contDiffAt)]
      exact ((jetList l (fderiv ℝ B ∘ g) x).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (ha v hv)).trans
          ((bd o A ha x hx l ls (by simpa using len)).trans (le_max_right _ _)))

theorem liftTwo_width {θ : ℝ} (ht : 0 < θ) (t : ℝ) (B : Two) :
    liftTwo θ (θ*t) B = liftTwo 1 t B := by
  have e (v : C2) : stretchMap θ (θ*t) v = θ • stretchMap 1 t v := by
    change (θ • v.1,(θ*t) • v.2) = (θ • (1:ℝ) • v.1,θ • t • v.2)
    rw [one_smul,mul_smul]
  ext p
  change (θ*(θ*t))⁻¹ * B (fun j => stretchMap θ (θ*t) (p j)) =
    (1*t)⁻¹ * B (fun j => stretchMap 1 t (p j))
  simp only [e]
  rw [B.map_smul_univ (fun _ => θ) (fun j => stretchMap 1 t (p j)),Fin.prod_univ_two,
    smul_eq_mul,← mul_assoc θ θ t,mul_inv,one_mul]
  rw [← mul_assoc _ (θ * θ),mul_right_comm (θ*θ)⁻¹ t⁻¹ (θ*θ),inv_mul_cancel₀ (by positivity),one_mul]

def unitFrame (M : IndependentMarking) (i : ChartIndex) (ρ : ℝ) (z : C2) : ChartTriple :=
  fun j => liftTwo 1 (ρ^2) (M.markedTest (component j) i (stretchMap 1 (ρ^2) z))

theorem scaledFrame_unit (M : IndependentMarking) (i : ChartIndex) (p : C2)
    {θ ρ : ℝ} (ht : 0 < θ) (hr : 0 < ρ) :
    M.scaledFrame i p θ (θ*ρ^2) =
      M.unitFrame i ρ ∘ zoom (frameCenter p ρ) θ θ := by
  funext x j
  have e : stretchMap 1 (ρ^2) (zoom (frameCenter p ρ) θ θ x) = zoom p θ (θ*ρ^2) x := by
    change ((1:ℝ) • (p.1 + θ • x.1),ρ^2 • ((ρ^2)⁻¹ • p.2 + θ • x.2)) =
      (p.1 + θ • x.1,p.2 + (θ*ρ^2) • x.2)
    rw [one_smul,smul_add,smul_inv_smul₀ (by positivity),← mul_smul,mul_comm (ρ^2)]
  simp only [scaledFrame,Function.comp_apply,unitFrame,e,liftTwo_width ht]

/-- Parameters may vary from point to point but must be frozen in each germ.
The bound is chosen before the marking, scale and chart width. -/
theorem capFrameBound_of_model {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hk : IsCompact K) (B : P × ℝ × C2 → ChartTriple)
    (sm : ∀ z ∈ K ×ˢ frameRegion, ContDiffAt ℝ ∞ B z) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) {a θ : ℝ}, 0 < a →
      θ ∈ Ioc (0:ℝ) (1/64) →
      (∀ (b : Tip) (s : Bool) (p : affineDomain), ‖p.val.1‖ ≤ 1 →
        radiusSq p.val < (3*coreRadius/4)^2 →
        let ρ := radiusAt a (chartParam b s p)
        ∀ x ∈ closedBall (0:C2) 2, ∃ u ∈ K,
          M.unitFrame (.cap b s) ρ =ᶠ[𝓝 (zoom (frameCenter p.val ρ) θ θ x)]
            fun z => B (u,a/ρ,z)) →
      M.CapFrameBound a G θ := by
  obtain ⟨G,gp,bd⟩ := compact_affine_jets (hk.prod frameRegion_compact) 8 sm
  refine ⟨G,gp,?_⟩
  intro M a θ ha ht model b s p hs hp t x hx l hl len
  obtain ⟨u,hu,eq⟩ := model b s p hs hp x hx
  let ρ := radiusAt a (chartParam b s p)
  let o := (u,a/ρ,frameCenter p.val ρ)
  let A : C2 →L[ℝ] P × ℝ × C2 := (0 : C2 →L[ℝ] P).prod
    ((0 : C2 →L[ℝ] ℝ).prod (stretchMap θ θ))
  have small (v : C2) (hv : ‖v‖ ≤ 1) : ‖A v‖ ≤ 1 := by
    have e : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    change ‖((0:P),(0:ℝ),stretchMap θ θ v)‖ ≤ 1
    simpa [Prod.norm_def] using stretch_bound e e hv
  have add (y : C2) : o + A y = (u,a/ρ,zoom (frameCenter p.val ρ) θ θ y) := by
    simp [A,o,zoom]
  have mem : o + A x ∈ K ×ˢ frameRegion := by
    rw [add]
    exact ⟨hu,frameRegion_mem ha b s p hs ht hx⟩
  have ge : M.scaledFrame (.cap b s) p.val θ t =ᶠ[𝓝 x] fun y => B (o + A y) := by
    simp only [add]
    have rp : 0 < ρ := ha.trans_le (radius_lower ha _)
    rw [show t = θ*ρ^2 from rfl,scaledFrame_unit M _ _ ht.1 rp]
    exact eq.comp_tendsto (zoom_smooth _ _ _).continuous.continuousAt
  rw [(jet_germ l ge).self_of_nhds]
  exact bd o A small x mem l hl len

end Ricci5.Kummer.Forms.IndependentMarking
