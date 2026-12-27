import Ricci5.KummerOrbitGramRadial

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


open scoped Matrix.Norms.Operator
open PoleFrame
open private entry from Ricci5.KummerPeriodRelabel

abbrev GramInput := (ℝ × Labels) × (Period × ℝ)

def gramOuter (x : GramInput) : Fin 3 → Period :=
  let A := frame (argument x.1)
  fun i j => (A * scatter x.1.2 * Aᵀ) i j

def gramInner (x : GramInput) : Fin 3 → Period :=
  let A := frame (argument x.1)
  fun i j => (A * shellMatrix x.2.1 x.2.2 * Aᵀ) i j

theorem gram_profiles_eq {M : IndependentMarking} {R : ℝ} {p u : Labels} {s : Tip → Bool}
    (h : M.Realizes (relativePeriod (R^8) p u) s)
    {y : Resolved} {b : Tip} {z : ℝ}
    (e : M.wedgeDensity y = (1:Mat) + R^28 • shellMatrix ((p+u) b) z)
    (reg : Regular (-((R^8)^4),p+u)) (i : Fin 3) :
    let x : GramInput := ((-((R^8)^4),p+u),((p+u) b,z))
    M.axisGram (normalizer (R^8) (p+u)) y i =
      (1:Mat) i + R^32 • gramOuter x i + R^28 • gramInner x i := by
  let A := normalizer (R^8) (p+u)
  have hn : A * (1 + (-((R^8)^4)) • scatter (p+u)) * Aᵀ = 1 := reg.2.2.2.1
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    neg_smul,←sub_eq_add_neg,←pow_mul] at hn
  have f : A*Aᵀ = 1 + R^32 • (A*scatter (p+u)*Aᵀ) := sub_eq_iff_eq_add.mp hn
  intro x
  rw [M.axis_gram h,e,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,f]
  rfl

theorem gram_product_smooth {x : GramInput} (a : Regular x.1)
    (B : GramInput → Mat) (hb : ∀ i j, ContDiffAt ℝ ∞ (fun w => B w i j) x) :
    ContDiffAt ℝ ∞ (fun w : GramInput => fun i j =>
      (frame (argument w.1) * B w * (frame (argument w.1))ᵀ) i j) x := by
  have af : ContDiffAt ℝ ∞ (fun w : GramInput => frame (argument w.1)) x :=
    (a.2.2.2.2.2.comp x.1 argument_smooth.contDiffAt).of_le (by simp) |>.comp x contDiffAt_fst
  have e (i j) : ContDiffAt ℝ ∞ (fun w : GramInput => frame (argument w.1) i j) x :=
    (entry i j).contDiff.contDiffAt.comp x af
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum (fun l _ => (ContDiffAt.sum (fun k _ => (e i k).mul (hb k l))).mul (e j l))

theorem gram_profiles_smooth {x : GramInput} (a : Regular x.1) (hp : 0 < magnitude x.2.1) :
    ContDiffAt ℝ ∞ gramOuter x ∧ ContDiffAt ℝ ∞ gramInner x := by
  constructor
  · apply gram_product_smooth a (fun w => scatter w.1.2)
    intro i j
    exact (entry i j).contDiff.contDiffAt.comp x (scatter_smooth.contDiffAt.of_le
      (by simp : (∞ : WithTop ℕ∞) ≤ ⊤) |>.comp x (contDiffAt_fst.snd))
  · apply gram_product_smooth a (fun w => shellMatrix w.2.1 w.2.2)
    exact fun i j => (shellMatrix_smooth hp x.2.2 i j).comp (f:=Prod.snd) x contDiffAt_snd


theorem gram_profiles_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ x : GramInput,
      |x.1.1| ≤ r → ‖x.1.2‖ ≤ C → magnitude x.2.1 ∈ Icc c C →
      x.2.2 ∈ Icc 0 (2*shellCeiling C) →
      Regular x.1 ∧ ContDiffAt ℝ ∞ gramOuter x ∧ ContDiffAt ℝ ∞ gramInner x ∧
      ‖fderiv ℝ gramOuter x‖ ≤ B ∧ ‖fderiv ℝ gramInner x‖ ≤ B := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  let S := (Icc (-r) r ×ˢ closedBall (0:Labels) C) ×ˢ
    (annulus c C ×ˢ Icc 0 (2*shellCeiling C))
  have cp : IsCompact S := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod
    ((compact_annulus _ _).prod isCompact_Icc)
  have sm (x : GramInput) (hx : x ∈ S) :=
    gram_profiles_smooth (x:=x) (reg _ (abs_le.mpr hx.1.1) _ (mem_closedBall_zero_iff.mp hx.1.2))
      (hc.trans_le hx.2.1.1)
  have ct : ContinuousOn (fun x => ‖fderiv ℝ gramOuter x‖ + ‖fderiv ℝ gramInner x‖) S := by
    intro x hx
    exact ((((sm x hx).1.fderiv_right (m:=∞) (by simp)).continuousAt.norm).add
      (((sm x hx).2.fderiv_right (m:=∞) (by simp)).continuousAt.norm)).continuousWithinAt
  obtain ⟨L,bd⟩ := cp.bddAbove_image ct
  refine ⟨r,max L 1,rp,one_pos.trans_le (le_max_right _ _),?_⟩
  intro x hr hq hp hz
  have hx : x ∈ S := ⟨⟨abs_le.mp hr,mem_closedBall_zero_iff.mpr hq⟩,hp,hz⟩
  have t : ‖fderiv ℝ gramOuter x‖ + ‖fderiv ℝ gramInner x‖ ≤ max L 1 :=
    (bd (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  exact ⟨reg _ hr _ hq,(sm x hx).1,(sm x hx).2,
    (le_add_of_nonneg_right (norm_nonneg _)).trans t,(le_add_of_nonneg_left (norm_nonneg _)).trans t⟩

def gramPath (R : ℝ) (p : Labels) (b : Tip) (z : ℝ) (v : Labels) : GramInput :=
  ((-((R^8)^4),p+v),((p+v) b,z))

theorem gramPath_deriv (R : ℝ) (p u : Labels) (b : Tip) (z : ℝ) :
    DifferentiableAt ℝ (gramPath R p b z) u ∧
    ∀ v : Labels, ‖fderiv ℝ (gramPath R p b z) u v‖ ≤ ‖v‖ := by
  have a := (hasFDerivAt_id (𝕜:=ℝ) u).const_add p
  have d := ((hasFDerivAt_const (𝕜:=ℝ) (-((R^8)^4)) u).prodMk a).prodMk
    ((((ContinuousLinearMap.proj b : Labels →L[ℝ] Period).hasFDerivAt).comp u a).prodMk
      (hasFDerivAt_const z u))
  refine ⟨d.differentiableAt,?_⟩
  intro v
  have e : fderiv ℝ (gramPath R p b z) u v = ((0,v),(v b,0)) := DFunLike.congr_fun d.fderiv v
  rw [e,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  simp [norm_le_pi_norm v b]

end Ricci5.Kummer.Forms.IndependentMarking
