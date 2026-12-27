import Ricci5.KummerRelativeMetric
import Ricci5.KummerBianchiProfile
import Ricci5.KummerRoughDifferenceBox
import Ricci5.KummerTargetLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Raising a covector on the actual relative area path preserves the
full second-order Hölder estimate on each interior ball. The constants
are fixed before choosing the background or the chart atlas. -/
noncomputable section
open Filter Topology Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open ContinuousLinearMap
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2000000

local notation "Op" => (E →L[ℝ] E)
local notation "Grad" => (E →L[ℝ] Op)
local notation "Hess" => (E →L[ℝ] Grad)
local notation "df" => fderiv ℝ
local notation "∞" => (⊤ : ℕ∞)

local instance raiseOp1 : NormedAddCommGroup Op := inferInstance
local instance raiseOp2 : NormedSpace ℝ Op := inferInstance
local instance raiseGrad1 : NormedAddCommGroup Grad := inferInstance
local instance raiseGrad2 : NormedSpace ℝ Grad := inferInstance
local instance raiseHess1 : NormedAddCommGroup Hess := inferInstance
local instance raiseHess2 : NormedSpace ℝ Hess := inferInstance

local instance raiseJet1 : NormedAddCommGroup FullJet := inferInstance
local instance raiseJet2 : NormedSpace ℝ FullJet := inferInstance
local instance raiseJet3 : NormedAddCommGroup (FullJet →L[ℝ] FullJet) := inferInstance
local instance raiseJet4 : NormedSpace ℝ (FullJet →L[ℝ] FullJet) := inferInstance

private def swapG : Grad →L[ℝ] Grad :=
  (flipₗᵢ ℝ E E E).toContinuousLinearEquiv.toContinuousLinearMap

private def applyJet (a : Op) (b : Grad) (c : Hess) : FullJet →L[ℝ] FullJet :=
  let J₀ := fst ℝ E (Op × Grad)
  let J₁ := (fst ℝ Op Grad).comp (snd ℝ E (Op × Grad))
  let J₂ := (snd ℝ Op Grad).comp (snd ℝ E (Op × Grad))
  let L := compL ℝ E E E
  let D := compL ℝ E Op Op
  let A := a.comp J₀
  let B := (L a).comp J₁ + b.flip.comp J₀
  let C := ((D (L a)).comp J₂ + ((D.flip b).comp L.flip).comp J₁) +
    ((compL ℝ E E Op b.flip).comp J₁ + (swapG.comp c).flip.comp J₀)
  A.prod (B.prod C)

private theorem applyJet_eq {A : E → Op} {w : E → E} {x : E}
    (d : ContDiffAt ℝ 2 A x) (e : ContDiffAt ℝ 2 w x) :
    fullJet (fun z => A z (w z)) x =
      applyJet (A x) (df A x) (df (df A) x) (fullJet w x) := by
  have first : df (fun z => A z (w z)) =ᶠ[𝓝 x]
      (fun z => (A z).comp (df w z) + swapG (df A z) (w z)) := by
    filter_upwards [d.eventually (by norm_num), e.eventually (by norm_num)] with z da dw
    exact fderiv_clm_apply (da.differentiableAt (by norm_num))
      (dw.differentiableAt (by norm_num))
  have d₀ := (d.differentiableAt (by norm_num)).hasFDerivAt
  have e₀ := (e.differentiableAt (by norm_num)).hasFDerivAt
  have d₁ := ((d.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have e₁ := ((e.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have second := (d₀.clm_comp e₁).add ((swapG.hasFDerivAt.comp x d₁).clm_apply e₀)
  exact Prod.ext rfl (Prod.ext first.self_of_nhds (first.fderiv_eq.trans second.fderiv))

private theorem joint_linear {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F : X → V →L[ℝ] V} {x : X}
    (h : ContDiffAt ℝ ∞ (fun p : X × V => F p.1 p.2) (x,0)) :
    ContDiffAt ℝ ∞ F x := by
  have d := ContDiffAt.fderiv (f:=fun z v => F z v) (g:=fun _ => (0:V))
    (x₀:=x) (m:=∞) h contDiffAt_const (by simp)
  simpa only [ContinuousLinearMap.fderiv] using d

private theorem applyJet_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Op} {B : X → Grad} {C : X → Hess} {x : X}
    (a : ContDiffAt ℝ ∞ A x) (b : ContDiffAt ℝ ∞ B x) (c : ContDiffAt ℝ ∞ C x) :
    ContDiffAt ℝ ∞ (fun z => applyJet (A z) (B z) (C z)) x := by
  apply joint_linear
  let p : X × FullJet := (x,0)
  have da := a.comp p contDiffAt_fst
  have db := b.comp p contDiffAt_fst
  have dc := c.comp p contDiffAt_fst
  have j0 : ContDiffAt ℝ ∞ (fun z : X × FullJet => z.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have j1 : ContDiffAt ℝ ∞ (fun z : X × FullJet => z.2.2.1) p :=
    contDiffAt_fst.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  have j2 : ContDiffAt ℝ ∞ (fun z : X × FullJet => z.2.2.2) p :=
    contDiffAt_snd.comp p (contDiffAt_snd.comp p contDiffAt_snd)
  let L := compL ℝ E E E
  let U := (flipₗᵢ ℝ E E Op).toContinuousLinearEquiv.toContinuousLinearMap
  have bf := swapG.contDiff.contDiffAt.comp p db
  have cf := U.contDiff.contDiffAt.comp p
    ((contDiffAt_const (c:=swapG)).clm_comp dc)
  have d0 := da.clm_apply j0
  have d1 := (da.clm_comp j1).add (bf.clm_apply j0)
  have d2 := (((L.contDiff.contDiffAt.comp p da).clm_comp j2).add
    ((L.flip.contDiff.contDiffAt.comp p j1).clm_comp db)).add
    ((bf.clm_comp j1).add (cf.clm_apply j0))
  exact d0.prodMk (d1.prodMk d2)

private def areaAct (z : (ℝ × AreaLabel) × E) : Op := act (areaProfile z.1 z.2)⁻¹

private def areaRaiseJet (z : (ℝ × AreaLabel) × E) : FullJet →L[ℝ] FullJet :=
  let A := fun x => areaAct (z.1,x)
  applyJet (A z.2) (df A z.2) (df (df A) z.2)

private theorem areaAct_smooth {ε δ : ℝ}
    (box : SmoothMetricBox (areaLabels ε δ) areaCenter 1 (1/2) δ areaProfile)
    {z} (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
    ContDiffAt ℝ ∞ areaAct z := by
  have inv := profile_inverse_smooth (A:=fun w : (ℝ × AreaLabel) × E => areaProfile w.1 w.2)
    (box.smooth z hz) (box.nonsingular z hz)
  apply joint_linear
  apply contDiffAt_pi.mpr
  intro i
  simp only [areaAct,act_apply,mulVec,dotProduct]
  apply ContDiffAt.sum
  intro j _
  exact ((inv i j).comp (z,(0:E)) contDiffAt_fst).mul
    ((contDiffAt_apply ℝ ℝ j (0:E)).comp (z,(0:E)) contDiffAt_snd)

private theorem areaRaiseJet_smooth {ε δ : ℝ}
    (box : SmoothMetricBox (areaLabels ε δ) areaCenter 1 (1/2) δ areaProfile)
    {z} (hz : z ∈ chartCylinder (areaLabels ε δ) areaCenter 1 (1/2) δ) :
    ContDiffAt ℝ 1 areaRaiseJet z := by
  have d := areaAct_smooth box hz
  exact (applyJet_smooth d (spatial_smooth d)
    (spatial_smooth (spatial_smooth d))).of_le (by simp)

private theorem onBall_jet_action {s α B M : ℝ} {o : E} {w v : E → E}
    {L : E → FullJet →L[ℝ] FullJet}
    (ha : 0 < α) (hb : α < 1) (hs : 0 < s) (small : s ≤ 1/4) (hm : 0 < M)
    (hw : OnBall w o s α B) (reg : ∀ x ∈ closedBall o s, ContDiffAt ℝ 2 v x)
    (rep : ∀ x ∈ closedBall o s, fullJet v x = L x (fullJet w x))
    (bound : ∀ x ∈ closedBall o s, ‖L x‖ ≤ M ∧ ∀ y ∈ closedBall o s,
      ‖L x - L y‖ ≤ M * dist x y) :
    OnBall v o s α (4*M*B) := by
  obtain ⟨val, osc⟩ := hw.fullJet_holder_bound hs (by linarith) ha hb
  have bp := (norm_nonneg _).trans (hw.value _ (mem_closedBall_self hs.le))
  have jet (x) (hx : x ∈ closedBall o s) : ‖fullJet v x‖ ≤ 4*M*B := by
    rw [rep x hx]
    apply ((L x).le_of_opNorm_le (bound x hx).1 _).trans
    apply (mul_le_mul_of_nonneg_left (val x hx) hm.le).trans
    linarith only [mul_nonneg hm.le bp]
  refine ⟨fun x hx => (le_max_left _ _).trans (jet x hx),reg,
    fun x hx => ((le_max_left _ _).trans (le_max_right _ _)).trans (jet x hx),
    fun x hx => ((le_max_right _ _).trans (le_max_right _ _)).trans (jet x hx),?_⟩
  intro x hx y hy
  have ds : dist x y ≤ 1 := by
    linarith [dist_triangle_right x y o,mem_closedBall.mp hx,mem_closedBall.mp hy]
  have pw : dist x y ≤ dist x y ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg ds ha.le hb.le
  have diff : ‖L x - L y‖ ≤ M * dist x y ^ α :=
    ((bound x hx).2 y hy).trans (mul_le_mul_of_nonneg_left pw hm.le)
  have left := ((L x).le_of_opNorm_le (bound x hx).1 _).trans
    (mul_le_mul_of_nonneg_left (osc x hx y hy) hm.le)
  have right := ((L x-L y).le_of_opNorm_le diff _).trans
    (mul_le_mul_of_nonneg_left (val y hy) (mul_nonneg hm.le (Real.rpow_nonneg dist_nonneg _)))
  have all : ‖fullJet v x - fullJet v y‖ ≤ 4*M*B * dist x y ^ α := by
    rw [rep x hx, rep y hy, show L x (fullJet w x) - L y (fullJet w y) =
      L x (fullJet w x-fullJet w y) + (L x-L y) (fullJet w y) by
        rw [map_sub, _root_.sub_apply]; abel]
    exact ((norm_add_le _ _).trans (add_le_add left right)).trans_eq (by ring)
  rw [dist_eq_norm (df (df v) x)]
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans all

theorem area_raise_bound {α δ : ℝ} (ha : 0 < α) (hb : α < 1) (hd : 0 < δ)
    (le : δ ≤ 1/4) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ {P : BackgroundScale} {p : Resolved → SchauderPatch},
      SmallScale P r → (∀ y, (p y).valid P y δ) → ∀ b ∈ closedBall (1:ℝ) (1/2),
      ∀ y, ∀ {w : E → E} {s B : ℝ}, 0 < s → s < δ → OnBall w (p y).center s α B →
        OnBall (fun x => ((areaPath P p b y x)⁻¹).mulVec (w x)) (p y).center s α (M*B) := by
  obtain ⟨ε,he,box⟩ := area_profile_box
  have h := box hd le
  obtain ⟨M,hm,bound,_,osc⟩ := cylinder_bound h.compact h.centers
    (fun _ hz => areaRaiseJet_smooth h hz)
  refine ⟨min ε capScaleThreshold,4*M,lt_min he capScaleThreshold_pos,by positivity,?_⟩
  intro P p small valid b hit y w s B hs sub hw
  have ps : SmallScale P ε := ⟨(lt_min_iff.mp small.1).1,
    (lt_min_iff.mp small.2.1).1,(lt_min_iff.mp small.2.2).1⟩
  have cs : SmallScale P capScaleThreshold := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  let q := areaLabel P (p y)
  have hq : q ∈ areaLabels ε δ := areaLabel_mem ps (valid y)
  have incl : closedBall (p y).center s ⊆ closedBall (areaCenter q) δ := by
    rw [show areaCenter q = (p y).center from areaLabel_center _ _]
    exact closedBall_subset_closedBall sub.le
  let A := fun x => areaAct ((b,q),x)
  let L := fun x => areaRaiseJet ((b,q),x)
  have sm (x) (hx : x ∈ closedBall (p y).center s) : ContDiffAt ℝ 2 A x := by
    have d := areaAct_smooth h (z:=((b,q),x)) ⟨hit,hq,incl hx⟩
    exact (d.comp x (f:=fun a => ((b,q),a))
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have reg (x) (hx : x ∈ closedBall (p y).center s) :
      ContDiffAt ℝ 2 (fun z => A z (w z)) x := (sm x hx).clm_apply (hw.reg x hx)
  have bj (x) (hx : x ∈ closedBall (p y).center s) :
      ‖L x‖ ≤ M ∧ ∀ z ∈ closedBall (p y).center s, ‖L x - L z‖ ≤ M * dist x z :=
    ⟨bound ((b,q),x) ⟨hit,hq,incl hx⟩,fun z hz => osc q hq b hit x (incl hx) z (incl hz)⟩
  have est := onBall_jet_action (L:=L) ha hb hs (sub.le.trans le) hm hw reg
    (fun x hx => applyJet_eq (sm x hx) (hw.reg x hx)) bj
  apply est.of_germs
  intro x hx
  filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball sub hx)] with z hz
  have eq : areaProfile (b,q) z = areaPath P p b y z := areaPath_eq cs valid le hit y hz
  change _ = act (areaProfile (b,q) z)⁻¹ (w z)
  rw [eq,act_apply]

end Ricci5.Kummer.RealGeometry
