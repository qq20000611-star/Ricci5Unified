import Ricci5.KummerOrbitJetPrefix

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

def UnitJets (B : C2 → Two) (m : ℕ) (E : ℝ) :=
  ∀ l : List C2, Short l → l.length ≤ m → ballEnergy 1 (jetList l B) ≤ E

theorem unit_shift {U : Set C2} (hu : IsOpen U) (sub : closedBall (0:C2) 1 ⊆ U)
    {B : C2 → Two} (h : FlatSystem 0 U B) {m : ℕ} {E : ℝ} (bd : UnitJets B (m+1) E)
    (v : C2) : UnitJets (directionalTwo v B) m ((1+‖v‖)^2 * E) := by
  let d := 1+‖v‖
  have dp : 0 < d := by unfold d;positivity
  let w := d⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = d⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),
      inv_mul_le_iff₀ dp,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have e : directionalTwo v B = (d • ContinuousLinearMap.id ℝ Two) ∘ directionalTwo w B := by
    funext x
    change fderiv ℝ B x v = d • fderiv ℝ B x (d⁻¹ • v)
    rw [map_smul,smul_inv_smul₀ dp.ne']
  intro l hs len
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (bd (w::l) (hs.cons hw) (by simpa using len)) (sq_nonneg d))
  rw [e,ballEnergy,ballEnergy,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  dsimp only
  rw [jet_linear l (d • ContinuousLinearMap.id ℝ Two) ((h.direction hu w) x (sub hx)).1]
  change ‖d • jetList l (directionalTwo w B) x‖^2 = d^2 * ‖jetList l (directionalTwo w B) x‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem jet_cut_bound (l : List C2) {χ : C2 → ℝ}
    (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → Two), FlatSystem 0 U B → ∀ E : ℝ, 0 ≤ E → UnitJets B l.length E →
      ∀ a : ℝ, 0 ≤ a →
        2*a * (∫ x, ‖mixedTwo l (χ • B) x‖ ∂windowHaar) ≤ C * (a^2 + E) := by
  have lt : (1:ℝ)/2 < 1 := by norm_num
  induction l generalizing χ with
  | nil =>
    obtain ⟨C,cp,est⟩ := cut_base_bound lt hc sup
    refine ⟨C,cp,?_⟩
    intro U hu sub B h E ep en a ap
    exact (est B (fun x hx => (h x (sub hx)).1) a ap).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (en [] (by simp [Short]) le_rfl)) cp.le)
  | cons v l ih =>
    let ψ := fun x => fderiv ℝ χ x v
    have dc : ContDiff ℝ ∞ ψ := (hc.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have ds : tsupport ψ ⊆ closedBall (0:C2) (1/2) :=
      (tsupport_fderiv_apply_subset ℝ (f:=χ) v).trans sup
    obtain ⟨C,cp,first⟩ := ih hc sup
    obtain ⟨D,dp,second⟩ := ih dc ds
    let H := (1+‖v‖)^2
    have hp : 0 < H := by unfold H;positivity
    refine ⟨C*(1+H)+D,by positivity,?_⟩
    intro U hu sub B h E ep en a ap
    have prev := h.direction hu v
    have rx := (closedBall_subset_closedBall lt.le).trans sub
    have sb := fun x hx => (h x (rx hx)).1
    have sd := fun x hx => (prev x (rx hx)).1
    have aux (l : List C2) := mixed_cut_regular l hc sup sd
    have aux' (l : List C2) := mixed_cut_regular l dc ds sb
    let F := mixedTwo l (χ • directionalTwo v B)
    let Z := mixedTwo l (ψ • B)
    have fi : Integrable F windowHaar := (aux l).1.continuous.integrable_of_hasCompactSupport (aux l).2
    have zi : Integrable Z windowHaar := (aux' l).1.continuous.integrable_of_hasCompactSupport (aux' l).2
    have le : (∫ x, ‖(F+Z) x‖ ∂windowHaar) ≤
        (∫ x, ‖F x‖ ∂windowHaar) + ∫ x, ‖Z x‖ ∂windowHaar := by
      rw [←integral_add fi.norm zi.norm]
      exact integral_mono (fi.add zi).norm (fi.norm.add zi.norm) fun x => norm_add_le _ _
    rw [mixedTwo,directional_cut hc sup sb,mixed_add l (B:=χ • directionalTwo v B) (F:=ψ • B) (aux []).1 (aux' []).1]
    refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*a)).trans ?_
    rw [mul_add,add_mul]
    apply add_le_add _ (second U hu sub B h E ep (fun l hs hl =>
      en l hs (hl.trans (by simp))) a ap)
    refine (first U hu sub _ prev (H*E) (mul_nonneg hp.le ep)
      (unit_shift hu sub h en v) a ap).trans ?_
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ cp.le
    nlinarith only [ep,mul_nonneg hp.le (sq_nonneg a)]

theorem unit_point :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → Two), FlatSystem 0 U B → ∀ E, 0 ≤ E → UnitJets B 4 E →
      ‖B 0‖^2 ≤ H * E := by
  obtain ⟨l,D,len,dp,test⟩ := slice_four
  let χ : ContDiffBump (0:C2) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall (0:C2) (1/2) := χ.tsupport_eq.subset
  have lt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,cp,bd⟩ := jet_cut_bound l hc sup
  refine ⟨(D*C)^2,by positivity,?_⟩
  intro U hu sub B h E ep en
  have hb := mixed_cut_regular [] hc sup (B:=B) (fun x hx =>
    (h x (sub (closedBall_subset_closedBall lt.le hx))).1)
  let F := (χ : C2 → ℝ) • B
  let I := ∫ x, ‖mixedTwo l F x‖ ∂windowHaar
  have e : F 0 = B 0 := by
    change χ 0 • B 0 = _
    rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),one_smul]
  have le : ‖B 0‖ ≤ D*I := by
    have z := test F hb.1 hb.2
    rw [e] at z
    exact z
  let a := ‖B 0‖/(D*C)
  have ap : 0 ≤ a := by unfold a;positivity
  have up : 2*a*I ≤ C*(a^2+E) := bd U hu sub B h E ep (len.symm ▸ en) a ap
  have id : a*(D*C) = ‖B 0‖ := div_mul_cancel₀ _ (by positivity)
  have lb : a*C ≤ I := by
    apply le_of_mul_le_mul_left _ dp
    rw [←mul_assoc,mul_comm D a,mul_assoc,id]
    exact le
  have aa : a^2 ≤ E := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [up,mul_le_mul_of_nonneg_left lb ap]
  rw [←id,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left aa (sq_nonneg _)


theorem jets_point :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → ChartTriple), (∀ j, FlatSystem 0 U (rowField B j)) →
      ∀ E, 0 ≤ E → EnergyJets 1 B 8 E →
      ∀ l : List C2, Short l → l.length ≤ 4 → ‖jetList l B 0‖^2 ≤ H * E := by
  obtain ⟨H,hp,bd⟩ := unit_point
  refine ⟨H,hp,?_⟩
  intro U hu sub B h E ep en l hs hl
  have sm : ContDiffAt ℝ ∞ B 0 := contDiffAt_pi.mpr fun j =>
    (h j 0 (sub (mem_closedBall_self zero_le_one))).1
  apply pi_sq_le
  intro j
  rw [←row_jet l sm j]
  apply bd U hu sub _ (by rw [jet_two]; exact (h j).mixed hu l) E ep
  intro m hm len
  rw [←jet_append]
  exact en _ (by intro v hv;exact (List.mem_append.mp hv).elim (hs v) (hm v)) (by rw [List.length_append];omega) j

end Ricci5.Kummer.Forms.IndependentMarking
