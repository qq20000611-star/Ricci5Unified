import Ricci5.KummerOrbitPrescribedAway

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

open Annular

def linkEnergy (t s : ℝ) (x v : C2) :=
  flatEnergy (momentumN t s (flatNorm x)) (densityN t s (flatNorm x)) x v

theorem linkEnergy_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t s : E → ℝ} {x v : E → C2} {p : E}
    (ht : ContDiffAt ℝ ∞ t p) (hs : ContDiffAt ℝ ∞ s p)
    (hx : ContDiffAt ℝ ∞ x p) (hv : ContDiffAt ℝ ∞ v p)
    (tp : 0 ≤ t p) (xp : 0 < flatNorm (x p)) :
    ContDiffAt ℝ ∞ (fun y => linkEnergy (t y) (s y) (x y) (v y)) p := by
  have f := flatNorm_smooth.contDiffAt.comp p hx
  have q := (momentum_smoothAt (z:=(t p,s p,flatNorm (x p))) tp xp).comp p
    (ht.prodMk (hs.prodMk f))
  have d := (slope_smoothAt (z:=(s p,flatNorm (x p))) xp).comp p (hs.prodMk f)
  have sc : ContDiff ℝ ∞ (star : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold linkEnergy flatEnergy densityN
  apply ContDiffAt.add
  · apply (q.div (f.pow 2) (pow_ne_zero _ xp.ne')).mul
    apply normSq_smooth.contDiffAt.comp p
    unfold area
    fun_prop
  · apply ((contDiffAt_const.add (ht.mul d)).div q (momentum_posN tp xp _).ne').mul
    apply normSq_smooth.contDiffAt.comp p
    unfold radialLinear
    fun_prop

theorem twist_rescale {a r : ℝ} (_hr : 0 < r) (q : ℍ) (x : C2) :
    twist a q (r • x) = r • twist (a/r) q x := by
  have tr : transition a (r • quat x) = transition (a/r) (quat x) := by
    unfold transition
    rw [Quaternion.normSq_smul,div_pow]
    congr 2
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    ring
  simp only [twist,map_smul,turn,tr,mul_smul_comm]

theorem twist_rescale_deriv {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {q : ℍ}
    (hq : Quaternion.normSq q = 1) (hb : -(1/2:ℝ) ≤ q.re) (x v : C2) :
    fderiv ℝ (twist a q) (r • x) (r • v) = r • fderiv ℝ (twist (a/r) q) x v := by
  let L := r • ContinuousLinearMap.id ℝ C2
  have eq : twist a q ∘ L = L ∘ twist (a/r) q := funext (twist_rescale hr q)
  have he := congrArg (fun f => fderiv ℝ f x) eq
  simp only [fderiv_comp x ((twist_smooth ha hq hb).differentiable (by simp) _)
    (L.differentiable _),fderiv_comp x (L.differentiable _)
    ((twist_smooth (div_pos ha hr) hq hb).differentiable (by simp) _),L.fderiv] at he
  exact DFunLike.congr_fun he v

theorem link_energy_scale (P : BackgroundScale) {r : ℝ} (hr : 0 < r) (x v : C2) :
    coneEnergy P (r • x) (r • v) =
      r^2 * linkEnergy ((P.a/r)^4) (r^2/P.S) x v := by
  rw [energy_scale P hr]
  have ar : area x (r • v) = (r:ℂ)*area x v := by simp [area,Complex.real_smul]; ring
  have ra : radialLinear x (r • v) = (r:ℂ)*radialLinear x v := by
    simp [radialLinear,Complex.real_smul]; ring
  simp only [shellEnergy,linkEnergy,flatEnergy,ar,ra,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

abbrev LinkCoeff := ℝ × ℝ × ℝ

def linkForm (t s : ℝ) (e : LinkCoeff) (x v w : C2) :=
  e.1 * ((linkEnergy t s x (v-Complex.I • w) - linkEnergy t s x (v+Complex.I • w))/4)
    + e.2.1*(area v w).re + e.2.2*(area v w).im

def linkCoeff (e : ℍ) : LinkCoeff := (e.imI,e.imJ,e.imK)

theorem cone_scale (P : BackgroundScale) {r : ℝ} (hr : 0 < r) (e : ℍ) (x v w : C2) :
    cone P e (r • x) (r • v) (r • w) =
      r^2 * linkForm ((P.a/r)^4) (r^2/P.S) (linkCoeff e) x v w := by
  have ar : area (r • v) (r • w) = ((r^2:ℝ):ℂ)*area v w := by
    simp [area,Complex.real_smul]; ring
  rw [cone,smul_comm Complex.I r,← smul_sub,← smul_add,link_energy_scale P hr,
    link_energy_scale P hr,ar]
  simp only [linkForm,linkCoeff,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

def linkMarked (h t s : ℝ) (q : ℍ) (e : LinkCoeff) (x v w : C2) :=
  linkForm t s e (twist h q x) (fderiv ℝ (twist h q) x v) (fderiv ℝ (twist h q) x w)

theorem link_cap {b δ : ℝ} (dp : 0 < δ) (hb : 2*δ^2 < b) (t s : ℝ) :
    momentumN t s b = momentumN t (min s (δ^2)⁻¹) b ∧
    densityN t s b = densityN t (min s (δ^2)⁻¹) b := by
  rcases le_total s (δ^2)⁻¹ with h|h
  · rw [min_eq_left h]; exact ⟨rfl,rfl⟩
  have bp : 0 ≤ b := by nlinarith
  have big : 2 < (δ^2)⁻¹*b := (lt_inv_mul_iff₀ (by positivity)).mpr (by linarith)
  have far := big.trans_le (mul_le_mul_of_nonneg_right h bp)
  rw [min_eq_right h,(momentum_flat bp far t).1,(momentum_flat bp big t).1,
    (momentum_flat bp far t).2,(momentum_flat bp big t).2]
  exact ⟨rfl,rfl⟩

theorem link_marked_scale (N : Marking) {r δ : ℝ} (hr : 0 < r) (dp : 0 < δ)
    {x : C2} (hx : 2*δ^2 < flatNorm x) (e : ℍ) (v w : C2) :
    markedCone N.scale N.rotation e (r • x) (r • v) (r • w) =
      r^2 * linkMarked (max (N.scale.a/r) δ) ((N.scale.a/r)^4)
        (min (r^2/N.scale.S) (δ^2)⁻¹) (star N.rotation)
        (linkCoeff (star N.rotation * e * N.rotation)) x v w := by
  let q := star N.rotation
  have hq : Quaternion.normSq q = 1 := (Quaternion.normSq_star _).trans N.unit
  have hb : -(1/2:ℝ) ≤ q.re := by simpa [q] using N.band
  let a := N.scale.a/r
  have ge : twist a q =ᶠ[𝓝 x] twist (max a δ) q := by
    rcases le_total a δ with h|h
    · rw [max_eq_right h]
      have ap := div_pos N.scale.ha hr
      exact (twist_outer_germ ap hq (x:=x) (by nlinarith [pow_le_pow_left₀ ap.le h 2])).trans
        (twist_outer_germ dp hq hx).symm
    rw [max_eq_left h]
  have cap := link_cap dp (hx.trans_eq (twist_norm (max a δ) hq hb x).symm)
    (a^4) (r^2/N.scale.S)
  unfold markedCone
  dsimp only
  rw [twist_rescale hr,twist_rescale_deriv N.scale.ha hr hq hb,
    twist_rescale_deriv N.scale.ha hr hq hb,cone_scale _ hr]
  unfold linkMarked linkForm linkEnergy
  rw [ge.self_of_nhds,ge.fderiv_eq (𝕜:=ℝ),cap.1,cap.2]

theorem linkMarked_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h t s : E → ℝ} {q : E → ℍ} {e : E → LinkCoeff} {x v w : E → C2} {p : E}
    (hh : ContDiffAt ℝ ∞ h p) (ht : ContDiffAt ℝ ∞ t p) (hs : ContDiffAt ℝ ∞ s p)
    (hq : ContDiffAt ℝ ∞ q p) (he : ContDiffAt ℝ ∞ e p)
    (hx : ContDiffAt ℝ ∞ x p) (hv : ContDiffAt ℝ ∞ v p) (hw : ContDiffAt ℝ ∞ w p)
    (hp : 0 < h p) (tp : 0 ≤ t p) (qu : Quaternion.normSq (q p) = 1)
    (qb : -(1/2:ℝ) ≤ (q p).re) (xp : 0 < flatNorm (x p)) :
    ContDiffAt ℝ ∞ (fun y => linkMarked (h y) (t y) (s y) (q y) (e y) (x y) (v y) (w y)) p := by
  have a : ContDiffAt ℝ ∞ (fun y => twist (h y) (q y) (x y)) p :=
    quat.symm.contDiff.contDiffAt.comp p (turn_smoothAt hh hp hq (quat.contDiff.contDiffAt.comp p hx) qu qb)
  have b : ContDiffAt ℝ ∞ (Function.uncurry (fun y => twist (h y) (q y))) (p,x p) :=
    quat.symm.contDiff.contDiffAt.comp _ (turn_smoothAt (hh.comp _ contDiffAt_fst) hp
      (hq.comp _ contDiffAt_fst) (quat.contDiff.contDiffAt.comp _ contDiffAt_snd) qu qb)
  have d := ContDiffAt.fderiv (f:=fun y => twist (h y) (q y)) b hx (by simp)
  have l := d.clm_apply hv
  have k := d.clm_apply hw
  have m := k.const_smul Complex.I
  have pos : 0 < flatNorm (twist (h p) (q p) (x p)) := by rwa [twist_norm _ qu qb]
  have ar : ContDiffAt ℝ ∞ (fun y => area (fderiv ℝ (twist (h y) (q y)) (x y) (v y))
      (fderiv ℝ (twist (h y) (q y)) (x y) (w y))) p :=
    (l.fst.mul k.snd).sub (l.snd.mul k.fst)
  exact ((he.fst.mul (((linkEnergy_smooth ht hs a (l.sub m) tp pos).sub
    (linkEnergy_smooth ht hs a (l.add m) tp pos)).div_const 4)).add
      (he.snd.fst.mul (Complex.reCLM.contDiff.contDiffAt.comp p ar))).add
      (he.snd.snd.mul (Complex.imCLM.contDiff.contDiffAt.comp p ar))

end Ricci5.Kummer.Forms.IndependentMarking
