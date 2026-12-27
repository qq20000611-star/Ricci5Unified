import Ricci5.KummerOrbitLinkLift

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 480000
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

def linkSet (δ η R : ℝ) : Set (LinkData × C2) :=
  closedBall 0 R ∩ {p | δ ≤ p.1.1} ∩ {p | 0 ≤ p.1.2.1} ∩
  {p | Quaternion.normSq p.1.2.2.2.1 = 1} ∩ {p | -(1/2:ℝ) ≤ p.1.2.2.2.1.re} ∩
  {p | p.1.2.2.2.2.2.1 ^ 2 = p.2.2} ∩ {p | η ≤ ‖p.2.2‖}

theorem linkSet_compact (δ η R : ℝ) : IsCompact (linkSet δ η R) := by
  unfold linkSet
  apply IsCompact.inter_right _ (isClosed_le continuous_const (by fun_prop))
  apply IsCompact.inter_right _ (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsCompact.inter_right _ (isClosed_le continuous_const (Quaternion.continuous_re.comp (by fun_prop)))
  apply IsCompact.inter_right _ (isClosed_eq (Quaternion.continuous_normSq.comp (by fun_prop)) continuous_const)
  apply IsCompact.inter_right _ (isClosed_le continuous_const (by fun_prop))
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem linkPull_smooth (s : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h t u : E → ℝ} {q : E → ℍ} {e : E → LinkCoeff} {α : E → ℂ}
    {z v w : E → C2} {p : E}
    (hh : ContDiffAt ℝ ∞ h p) (ht : ContDiffAt ℝ ∞ t p) (hu : ContDiffAt ℝ ∞ u p)
    (hq : ContDiffAt ℝ ∞ q p) (he : ContDiffAt ℝ ∞ e p) (ha : ContDiffAt ℝ ∞ α p)
    (hz : ContDiffAt ℝ ∞ z p) (hv : ContDiffAt ℝ ∞ v p) (hw : ContDiffAt ℝ ∞ w p)
    (hp : 0 < h p) (tp : 0 ≤ t p) (qu : Quaternion.normSq (q p) = 1)
    (qb : -(1/2:ℝ) ≤ (q p).re) (eq : α p ^ 2 = (z p).2) (nz : (z p).2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => pullPair (linkLift s (α y))
      (linkMarked (h y) (t y) (u y) (q y) (e y)) (z y) (v y) (w y)) p := by
  have a := linkLift_smooth s ha hz eq nz
  have d : ContDiffAt ℝ ∞ (Function.uncurry (fun y => linkLift s (α y))) (p,z p) :=
    linkLift_smooth s (α:=α ∘ Prod.fst) (ha.comp _ contDiffAt_fst) contDiffAt_snd eq nz
  have df := ContDiffAt.fderiv (f:=fun y => linkLift s (α y)) d hz (by simp)
  have pos : 0 < flatNorm (linkLift s (α p) (z p)) := by
    rw [linkLift_norm s eq nz]; exact radiusSq_pos nz
  exact linkMarked_smooth hh ht hu hq he a (df.clm_apply hv) (df.clm_apply hw) hp tp qu qb pos

theorem linkValue_smooth (s : Bool) {δ η R : ℝ} (hd : 0 < δ) (hp : 0 < η)
    (p : LinkData × C2) (mem : p ∈ linkSet δ η R) : ContDiffAt ℝ ∞ (linkValue s) p := by
  obtain ⟨⟨⟨⟨⟨⟨_,h⟩,t⟩,q⟩,b⟩,eq⟩,n⟩ := mem
  have nz : p.2.2 ≠ 0 := norm_pos_iff.mp (hp.trans_le n)
  have f : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  exact linkPull_smooth s f.fst f.snd.fst f.snd.snd.fst f.snd.snd.snd.fst
    f.snd.snd.snd.snd.fst f.snd.snd.snd.snd.snd.fst contDiffAt_snd
    f.snd.snd.snd.snd.snd.snd.fst f.snd.snd.snd.snd.snd.snd.snd
    (hd.trans_le h) t q b eq nz

def linkBound (δ D : ℝ) := max (max D δ) (max (D^4) (max (δ^2)⁻¹ 2))

theorem linkSet_mem (N : Marking) {δ η D r : ℝ} (hd : 0 < δ) (hr : 0 < r)
    (hi : N.scale.a/r ≤ D) {z : C2} (hz : ‖z‖ ≤ 2) (sep : η ≤ ‖z.2‖)
    (j : Fin 3) {v w : C2} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (linkData N r δ z.2 j v w,z) ∈ linkSet δ η (linkBound δ D) := by
  have qu : Quaternion.normSq (star N.rotation) = 1 := (Quaternion.normSq_star _).trans N.unit
  have band : -(1/2:ℝ) ≤ (star N.rotation).re := by simpa using N.band
  refine ⟨⟨⟨⟨⟨⟨mem_closedBall_zero_iff.mpr ?_,le_max_right (N.scale.a/r) δ⟩,by
    change 0 ≤ (N.scale.a/r)^4; positivity⟩,qu⟩,band⟩,linkRoot_sq hr _⟩,sep⟩
  let R := linkBound δ D
  have two : 2 ≤ R := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have one : 1 ≤ R := by linarith
  have nq : ‖star N.rotation‖ ≤ R := by
    rw [Quaternion.normSq_eq_norm_mul_self] at qu
    nlinarith only [qu,one]
  let e := star N.rotation * component j * N.rotation
  have unit : Quaternion.normSq e = 1 := by
    unfold e
    rw [map_mul,map_mul,qu,N.unit]
    fin_cases j <;> norm_num [component,imaginary,Quaternion.normSq_def']
  rw [Quaternion.normSq_def'] at unit
  have co : ‖linkCoeff e‖ ≤ R := by
    simp only [linkCoeff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith only [unit,one,sq_nonneg e.re,sq_nonneg e.imI,sq_nonneg e.imJ,sq_nonneg e.imK]
  have rt : ‖linkRoot r z.2‖ ≤ R := by
    have a := (norm_snd_le z).trans hz
    have l := congrArg norm (linkRoot_sq hr z.2)
    rw [norm_pow] at l
    nlinarith only [a,l,two]
  have ap := div_pos N.scale.ha hr
  have sp := N.scale.hS
  have hb : ‖max (N.scale.a/r) δ‖ ≤ R := by
    rw [Real.norm_eq_abs,abs_of_pos (lt_max_of_lt_right hd)]
    exact (max_le_max hi (le_refl δ)).trans (le_max_left _ _)
  have tb : ‖(N.scale.a/r)^4‖ ≤ R := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (pow_le_pow_left₀ ap.le hi 4).trans (le_max_of_le_right (le_max_left _ _))
  have sb : ‖min (r^2/N.scale.S) (δ^2)⁻¹‖ ≤ R := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (min_le_right _ _).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  unfold linkData
  rw [Prod.norm_def,max_le_iff]
  refine ⟨?_,hz.trans two⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨hb,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨tb,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨sb,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨nq,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨co,?_⟩
  rw [Prod.norm_def,max_le_iff]
  refine ⟨rt,?_⟩
  rw [Prod.norm_def,max_le_iff]
  exact ⟨hv.trans one,hw.trans one⟩

end Ricci5.Kummer.Forms.IndependentMarking
