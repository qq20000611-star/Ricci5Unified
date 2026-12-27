import Ricci5.KummerOrbitFrameCompact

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
open CapScale

theorem stretch_dilate (r : ℝ) (x : C2) : stretchMap 1 (r^2) x = dilate r x := by
  change ((1:ℝ) • x.1,_) = _
  simp [dilate]

theorem dilate_ratio {a : ℝ} (ha : 0 < a) (r : ℝ) (x : C2) :
    dilate a (dilate (r/a) x) = dilate r x := by
  simp only [dilate,← mul_smul,← mul_pow,mul_div_cancel₀ _ ha.ne']

theorem bolt_energy (N : Marking) {r : ℝ} {z : C2}
    (hz : radiusSq (dilate r z) < N.scale.a^2) (v : C2) :
    backgroundEnergy N.scale.a N.scale.S (dilate r z) (dilate r v) =
      N.scale.a^2 * unitEnergy (dilate (r/N.scale.a) z) (dilate (r/N.scale.a) v) := by
  have h := hz.trans_le N.fits
  rw [← dilate_ratio N.scale.ha r z,dilate_radius] at h
  have e := core_energy N.scale.ha N.scale.hS h (dilate (r/N.scale.a) v)
  rw [dilate_derivative,dilate_ratio N.scale.ha,dilate_ratio N.scale.ha] at e
  exact e

def boltIm (d : ℝ) (z v w : C2) :=
  (unitEnergy (dilate d z) (dilate d (v-Complex.I • w)) -
   unitEnergy (dilate d z) (dilate d (v+Complex.I • w))) / 4

theorem bolt_pair (N : Marking) {r : ℝ} {z : C2}
    (hz : radiusSq (dilate r z) < N.scale.a^2) (v w : C2) :
    ((metricFrame N.scale.a N.scale.S (dilate r z)).pair (dilate r v) (dilate r w)).im =
      N.scale.a^2 * boltIm (r/N.scale.a) z v w := by
  let H := metricFrame N.scale.a N.scale.S (dilate r z)
  have im (u t : C2) : (H.pair u t).im =
      (H.square (u-Complex.I • t)-H.square (u+Complex.I • t))/4 := by
    have h := congrArg Complex.im (H.polarization u t)
    simp [Complex.mul_im] at h
    linarith only [h]
  have sq (u : C2) : H.square (dilate r u) = _ :=
    (chartFrame_square N.scale.a N.scale.S (.cap 0 false) (dilate r z) (dilate r u)).trans
      (bolt_energy N hz u)
  have sub : dilate r v - Complex.I • dilate r w = dilate r (v-Complex.I • w) := by
    ext <;> simp [dilate,Complex.real_smul]; ring
  have add : dilate r v + Complex.I • dilate r w = dilate r (v+Complex.I • w) := by
    ext <;> simp [dilate,Complex.real_smul]; ring
  rw [im,sub,add,sq,sq,boltIm]
  ring

abbrev BoltData := ℝ × ℝ × ℝ × ℝ × C2 × C2

def boltValue : BoltData × C2 → ℝ
  | ((d,i,j,k,v,w),z) => i * boltIm d z v w + j*(area v w).re + k*(area v w).im

def boltData (N : Marking) (s : Bool) (r : ℝ) (j : Fin 3) (v w : C2) : BoltData :=
  let e := star N.rotation * component j * N.rotation
  let t : ℝ := if s then 1/2 else -(1/2)
  (r/N.scale.a,(N.scale.a/r)^2 * e.imI,t*e.imJ,t*e.imK,v,w)

theorem bolt_value (M : IndependentMarking) (b : Tip) (s : Bool) {r : ℝ} (hr : 0 < r)
    {z : C2} (hz : radiusSq (dilate r z) < (M.tip b).scale.a^2)
    (j : Fin 3) (v w : C2) :
    M.unitFrame (.cap b s) r z j ![v,w] = boltValue (boltData (M.tip b) s r j v w,z) := by
  let N := M.tip b
  have ar : area (dilate r v) (dilate r w) = ((r^2:ℝ):ℂ) * area v w := by
    simp [area,dilate,Complex.real_smul]; ring
  rw [unitFrame,liftTwo_eval,stretch_dilate,stretch_dilate,stretch_dilate]
  change _ * bundled (N.field (component j) (.cap b s)) (dilate r z) ![_,_] = _
  rw [bundled_apply (N.field_exact _ _ _)]
  change _ * capField N.scale N.rotation (component j) b s _ _ _ = _
  rw [cap_inner _ _ _ _ _ hz,reference_value]
  simp only [chartFrame,bolt_pair (M.tip b) hz,ChartIndex.areaForm,chartForm,ar]
  unfold boltData
  generalize star (M.tip b).rotation * component j * (M.tip b).rotation = q
  cases s <;> simp [boltValue,-Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] <;>
    field_simp

theorem boltValue_smooth : ContDiff ℝ ∞ boltValue := by
  have de : ContDiff ℝ ∞ (fun p : ℝ × C2 => dilate p.1 p.2) := by
    unfold dilate
    fun_prop
  have en := unitEnergy_smooth
  have u {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {d : X → ℝ} {z : X → C2} (hd : ContDiff ℝ ∞ d) (hz : ContDiff ℝ ∞ z) :
      ContDiff ℝ ∞ (fun x => dilate (d x) (z x)) := de.comp (hd.prodMk hz)
  have e {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {z v : X → C2} (hz : ContDiff ℝ ∞ z) (hv : ContDiff ℝ ∞ v) :
      ContDiff ℝ ∞ (fun x => unitEnergy (z x) (v x)) := en.comp (hz.prodMk hv)
  have re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have im : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  unfold boltValue boltIm area
  fun_prop (disch := simp)

local instance boltTwoFinite : FiniteDimensional ℝ Two := two_finite
def frameRead (j : Fin 3) (v w : C2) : ChartTriple →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun B => B j ![v,w]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem frame_norm_read {B : ChartTriple} {G : ℝ} (hg : 0 ≤ G)
    (h : ∀ j v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → ‖frameRead j v w B‖ ≤ G) :
    ‖B‖ ≤ G := by
  apply (pi_norm_le_iff_of_nonneg hg).mpr
  intro j
  apply (B j).opNorm_le_bound hg
  intro m
  let u := fun i => ‖m i‖⁻¹ • m i
  have small (i) : ‖u i‖ ≤ 1 := by
    by_cases e : m i = 0
    · simp [u,e]
    exact (norm_smul_inv_norm e).le
  have bd : ‖B j u‖ ≤ G := by
    have hu : u = ![u 0,u 1] := by funext i; fin_cases i <;> rfl
    rw [hu]
    exact h j (u 0) (u 1) (small 0) (small 1)
  have eq : m = fun i => ‖m i‖ • u i := by
    funext i
    by_cases e : m i = 0
    · simp [e]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr e) _).symm
  calc
    ‖B j m‖ = ‖B j (fun i => ‖m i‖ • u i)‖ := congrArg (fun l => ‖B j l‖) eq
    _ ≤ _ := by
      rw [(B j).map_smul_univ (fun i => ‖m i‖) u,norm_smul,Real.norm_of_nonneg
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)),mul_comm]
      exact mul_le_mul_of_nonneg_right bd (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem boltData_bound (N : Marking) (s : Bool) {r D : ℝ} (hr : 0 < r)
    (h : r/N.scale.a ≤ D) (k : N.scale.a/r ≤ D) (j : Fin 3)
    {v w : C2} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖boltData N s r j v w‖ ≤ max D (max (D^2) 1) := by
  let e := star N.rotation * component j * N.rotation
  have unit : Quaternion.normSq e = 1 := by
    rw [show e = _ from rfl,map_mul,map_mul,Quaternion.normSq_star,N.unit]
    fin_cases j <;> norm_num [component,imaginary,Quaternion.normSq_def']
  rw [Quaternion.normSq_def'] at unit
  have i : |e.imI| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have l : |e.imJ| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have m : |e.imK| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  let t : ℝ := if s then 1/2 else -(1/2)
  have ts : |t| ≤ 1 := by unfold t; split <;> norm_num
  have ap := N.scale.ha
  have d : 1 ≤ max D (max (D^2) 1) := le_max_of_le_right (le_max_right _ _)
  change ‖(r/N.scale.a,(N.scale.a/r)^2*e.imI,t*e.imJ,t*e.imK,v,w)‖ ≤ _
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos hr ap),
    abs_of_nonneg (sq_nonneg (N.scale.a/r))]
  exact ⟨h.trans (le_max_left _ _), ((mul_le_of_le_one_right (sq_nonneg _) i).trans
    (pow_le_pow_left₀ (div_pos ap hr).le k 2)).trans (le_max_of_le_right (le_max_left _ _)),
    (mul_le_of_le_one_right (abs_nonneg _) l).trans (ts.trans d),
    (mul_le_of_le_one_right (abs_nonneg _) m).trans (ts.trans d),
    ⟨(norm_fst_le v).trans (hv.trans d),(norm_snd_le v).trans (hv.trans d)⟩,
    (norm_fst_le w).trans (hw.trans d),(norm_snd_le w).trans (hw.trans d)⟩

/-- Uniform through the exceptional curve, with no condition on the rotation
beyond the marking axioms. The spatial order is arbitrary. -/
theorem bolt_frame_jets (D : ℝ) (m : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (M : IndependentMarking) (b : Tip) (s : Bool)
      (p : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      r/(M.tip b).scale.a ≤ D → (M.tip b).scale.a/r ≤ D →
      ∀ x : C2, let z := zoom (frameCenter p r) θ θ x
      ‖z‖ ≤ 2 → radiusSq (dilate r z) < (M.tip b).scale.a^2 →
      ∀ l : List C2, Short l → l.length ≤ m →
      ‖jetList l (M.scaledFrame (.cap b s) p θ (θ*r^2)) x‖ ≤ G := by
  let R := max D (max (D^2) 1)
  let K := closedBall (0:BoltData) R ×ˢ closedBall (0:C2) 2
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨G,hg,bd⟩ := compact_affine_jets hk m (B:=boltValue)
    (fun _ _ => boltValue_smooth.contDiffAt)
  refine ⟨G,hg,?_⟩
  intro M b s p r θ hr ht lo hi x z hz inner l short len
  apply frame_norm_read hg
  intro j v w hv hw
  let u := boltData (M.tip b) s r j v w
  let o := (u,frameCenter p r)
  let A := (0 : C2 →L[ℝ] BoltData).prod (stretchMap θ θ)
  have small (y : C2) (hy : ‖y‖ ≤ 1) : ‖A y‖ ≤ 1 := by
    have e : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    change ‖((0:BoltData),stretchMap θ θ y)‖ ≤ 1
    rw [Prod.norm_def,max_le_iff,norm_zero]
    exact ⟨zero_le_one,stretch_bound e e hy⟩
  let g := zoom (frameCenter p r) θ θ
  have add (y : C2) : o + A y = (u,g y) := by simp [o,A,g,zoom]
  have mem : o + A x ∈ K := by
    rw [add]
    exact ⟨mem_closedBall_zero_iff.mpr (boltData_bound _ _ hr lo hi j hv hw),
      mem_closedBall_zero_iff.mpr hz⟩
  let F := M.scaledFrame (.cap b s) p θ (θ*r^2)
  have ge : frameRead j v w ∘ F =ᶠ[𝓝 x] fun y => boltValue (o + A y) := by
    have co : Continuous (fun y => radiusSq (dilate r (g y))) :=
      radiusSq_continuous.comp ((dilate_continuous r).comp (zoom_smooth _ _ _).continuous)
    filter_upwards [co.continuousAt.eventually (gt_mem_nhds inner)] with y hy
    rw [add,Function.comp_apply,show F = _ from M.scaledFrame_unit (.cap b s) p ht.1 hr]
    exact bolt_value M b s hr (z:=g y) hy j v w
  rw [← jet_linear l (frameRead j v w) (M.scaledFrame_smooth _ _ _ _ x),
    (jet_germ l ge).self_of_nhds]
  exact bd o A small x mem l short len

end Ricci5.Kummer.Forms.IndependentMarking
