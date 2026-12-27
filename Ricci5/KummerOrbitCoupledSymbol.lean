import Ricci5.KummerOrbitCoupledKernel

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


set_option synthInstance.maxHeartbeats 160000
local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem totalPf_cont : Continuous totalPf :=
  continuous_finsetSum _ fun i _ => pf_continuous.comp (continuous_apply i)

theorem totalPf_scale (t : ℝ) (D : ChartTriple) : totalPf (t • D) = t^2 * totalPf D := by
  simp only [totalPf,Pi.smul_apply,pf_homogeneous,Finset.mul_sum]

def coupledCost (P Q : CoupledRows) (D B : ChartTriple) :=
  ‖P D - Q B‖^2 + ‖B‖^2

theorem coupledCost_nonneg (P Q : CoupledRows) (D B : ChartTriple) :
    0 ≤ coupledCost P Q D B := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coupledCost_scale (P Q : CoupledRows) (D B : ChartTriple) (t : ℝ) :
    coupledCost P Q (t • D) (t • B) = t^2 * coupledCost P Q D B := by
  rw [coupledCost,coupledCost,map_smul,map_smul,←smul_sub,norm_smul,norm_smul,
    Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,mul_add]

/-- Uniform on compact sets of coefficients. The negative Pfaffian term
cancels after integrating a compactly supported exact two-form. -/
theorem uniform_coupled_symbol {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (P Q : S → CoupledRows) (hp : Continuous P) (hq : Continuous Q)
    (kn : ∀ x, coupledNegative (P x)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x D B,
      ε * ‖D‖^2 + totalPf D ≤ C * coupledCost (P x) (Q x) D B := by
  let _ := two_finite
  let K : Set (S × ChartTriple × ChartTriple) := univ ×ˢ Metric.sphere 0 1
  have cp : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  let f (z : S × ChartTriple × ChartTriple) := totalPf z.2.1
  let g (z : S × ChartTriple × ChartTriple) := coupledCost (P z.1) (Q z.1) z.2.1 z.2.2
  have cf : Continuous f := totalPf_cont.comp continuous_snd.fst
  have cg : Continuous g := by unfold g coupledCost; fun_prop
  have gn (z) : 0 ≤ g z := coupledCost_nonneg _ _ _ _
  let U (n : ℕ) := {z | f z < ((n:ℝ)+1) * g z}
  have op (n) : IsOpen (U n) := isOpen_lt cf (continuous_const.mul cg)
  have cov : K ⊆ ⋃ n, U n := by
    intro z hz
    apply mem_iUnion.mpr
    rcases (gn z).eq_or_lt with e|pos
    · have h : ‖P z.1 z.2.1 - Q z.1 z.2.2‖^2 + ‖z.2.2‖^2 = 0 := e.symm
      obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
      have b0 := norm_eq_zero.mp (sq_eq_zero_iff.mp b)
      have p0 : P z.1 z.2.1 = 0 := by
        simpa [b0] using norm_eq_zero.mp (sq_eq_zero_iff.mp a)
      have ne : z.2.1 ≠ 0 := by
        intro he
        have he' : z.2 = 0 := Prod.ext he b0
        simpa [he'] using hz.2
      exact ⟨0,(kn _ _ p0 ne).trans_le (mul_nonneg (by positivity) (gn _))⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (f z / g z)
    exact ⟨n,(div_lt_iff₀ pos).mp (hn.trans (lt_add_one _))⟩
  have mono : Monotone U := by
    intro i j ij z hi
    exact lt_of_lt_of_le hi (mul_le_mul_of_nonneg_right
      (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.add_le_add_right ij 1) (gn z))
  obtain ⟨n,cover⟩ := cp.elim_directed_cover U op cov mono.directed_le
  let C := (n:ℝ)+1
  have cpos : 0 < C := by unfold C;positivity
  have gap : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ε ≤ C * g z - f z := by
    rcases K.eq_empty_or_nonempty with e|ne
    · exact ⟨1,one_pos,by simp [e]⟩
    obtain ⟨z,hz,hmin⟩ := cp.exists_isMinOn ne (((continuous_const (y:=C)).mul cg).sub cf).continuousOn
    exact ⟨_,sub_pos.mpr (cover hz),fun _ h => hmin h⟩
  obtain ⟨ε,ep,bd⟩ := gap
  refine ⟨ε,C,ep,cpos,?_⟩
  intro x D B
  let w := (D,B)
  by_cases ew : w = 0
  · have d0 : D = 0 := congrArg Prod.fst ew
    have b0 : B = 0 := congrArg Prod.snd ew
    simp [d0,b0,coupledCost,totalPf,formPf,pf]
  have wp := norm_pos_iff.mpr ew
  let t := ‖w‖⁻¹
  have tp : 0 < t := inv_pos.mpr wp
  have hz : (x,t • w) ∈ K := ⟨mem_univ _,by simp [t,norm_smul,wp.ne']⟩
  have lo := bd _ hz
  change ε ≤ C * coupledCost (P x) (Q x) (t • D) (t • B) - totalPf (t • D) at lo
  rw [coupledCost_scale,totalPf_scale] at lo
  have dl : ‖D‖ ≤ ‖w‖ := norm_fst_le w
  have l : t * ‖D‖ ≤ 1 := (inv_mul_le_iff₀ wp).mpr (by simpa using dl)
  have u := mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg tp.le (norm_nonneg D)) l
    (n:=2)) ep.le
  apply le_of_mul_le_mul_left _ (pow_pos tp 2)
  nlinarith only [lo,u]


def tripleAct (L : Two →L[ℝ] Two) : ChartTriple →L[ℝ] ChartTriple :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

theorem tripleAct_cont : Continuous tripleAct := by
  let _ := two_finite
  apply continuous_clm_apply.mpr
  intro B
  exact continuous_pi fun i => continuous_id.clm_apply (continuous_const (y:=B i))

def tripleError (P : C2 → CoupledRows) (χ : C2 → ℝ) (v x : C2) : CoupledRows :=
  (P x).comp (tripleAct ((wedgeBy (fderiv ℝ χ x)).comp (insertDir v))) -
    χ x • fderiv ℝ P x v

def tripleCut (χ : C2 → ℝ) (v : C2) (B : C2 → ChartTriple) (x : C2) : ChartTriple :=
  fun i => dOne (cartanCut χ v (fun z => B z i)) x

theorem triple_cartan {P : C2 → CoupledRows} {χ : C2 → ℝ} {B : C2 → ChartTriple} {x : C2}
    (hp : DifferentiableAt ℝ P x) (hc : DifferentiableAt ℝ χ x) (hb : DifferentiableAt ℝ B x)
    (closed : ∀ i, extDeriv (fun z => B z i) x = 0) (v : C2) :
    P x (tripleCut χ v B x) - tripleError P χ v x (B x) =
      χ x • fderiv ℝ (fun z => P z (B z)) x v := by
  have e : tripleCut χ v B x = χ x • fderiv ℝ B x v +
      tripleAct ((wedgeBy (fderiv ℝ χ x)).comp (insertDir v)) (B x) := by
    funext i
    have a : HasFDerivAt (fun z => B z i) ((ContinuousLinearMap.proj i).comp (fderiv ℝ B x)) x :=
      (ContinuousLinearMap.proj i : ChartTriple →L[ℝ] Two).hasFDerivAt.comp x hb.hasFDerivAt
    unfold tripleCut
    rw [cartanCut_deriv hc a.differentiableAt (closed i),a.fderiv]
    rfl
  rw [e,tripleError,map_add,map_smul,fderiv_clm_apply hp hb]
  simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply,
    _root_.smul_apply,_root_.add_apply,ContinuousLinearMap.flip_apply,smul_add]
  abel

abbrev TripleJetData := CoupledRows × (C2 →L[ℝ] CoupledRows)
def tripleJet (P : C2 → CoupledRows) (x : C2) : TripleJetData := (P x, fderiv ℝ P x)

/-- All coefficients, points on the support, and directions of length at
most one are covered by a single pair of constants. -/
theorem compact_triple_symbol {L : Set TripleJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, coupledNegative z.1) {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : ContDiff ℝ ∞ χ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (P : C2 → CoupledRows), MapsTo (tripleJet P) K L →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ x ∈ K, ∀ D Y,
        ε * ‖D‖^2 + totalPf D ≤ C * coupledCost (P x) (tripleError P χ v x) D Y := by
  let V := closedBall (0:C2) 1
  let T := L ×ˢ K ×ˢ V
  have ct : IsCompact T := hl.prod (hk.prod (isCompact_closedBall _ _))
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ct
  let A (z : T) := z.val.1.1
  let Q (z : T) := (A z).comp
    (tripleAct ((wedgeBy (fderiv ℝ χ z.val.2.1)).comp (insertDir z.val.2.2))) -
      χ z.val.2.1 • z.val.1.2 z.val.2.2
  have ca : Continuous A := continuous_subtype_val.fst.fst
  have cq : Continuous Q := by
    have cx := (continuous_subtype_val (p:=fun x => x ∈ T)).snd.fst
    have cv := (continuous_subtype_val (p:=fun x => x ∈ T)).snd.snd
    have dc := (hc.fderiv_right (m:=∞) (by simp)).continuous
    exact (ca.clm_comp (tripleAct_cont.comp ((wedgeBy.continuous.comp (dc.comp cx)).clm_comp
      (insertDir_cont.comp cv)))).sub ((hc.continuous.comp cx).smul
      (continuous_subtype_val.fst.snd.clm_apply cv))
  obtain ⟨ε,C,ep,cp,bd⟩ := uniform_coupled_symbol A Q ca cq fun z => kn _ z.property.1
  refine ⟨ε,C,ep,cp,?_⟩
  intro P hp v hv x hx D Y
  exact bd ⟨(tripleJet P x,x,v),hp hx,hx,mem_closedBall_zero_iff.mpr hv⟩ D Y

end Ricci5.Kummer.Forms.IndependentMarking
