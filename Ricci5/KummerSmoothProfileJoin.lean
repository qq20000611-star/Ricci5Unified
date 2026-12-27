import Ricci5.KummerAreaExcess
import Ricci5.KummerRelativeAtlas

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint smoothness for labelled profiles with no positivity condition.
This includes the excess divided by the fourth power of the shell ratio. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart HodgeAffine
open Schauder Schauder.SecondOrder Concentration Concentration.Physical
open Concentration.Physical.CutMetric Annular

def ProfileSmooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Set X) (o : X → E) (t ρ δ : ℝ) (g : (ℝ × X) → SecondOrder.MetricField) : Prop :=
  ∀ z ∈ chartCylinder S o t ρ δ, ∀ i j, ContDiffAt ℝ (⊤ : ℕ∞)
    (fun u : (ℝ × X) × E => g u.1 u.2 i j) z

theorem ProfileSmooth.join {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {U : Set Y} {o : X → E} {q : Y → E}
    {g : (ℝ × X) → MetricField} {h : (ℝ × Y) → MetricField} {t ρ δ : ℝ}
    (left : ProfileSmooth S o t ρ δ g) (right : ProfileSmooth U q t ρ δ h) :
    ProfileSmooth (joinLabels S U) (joinCenter o q) t ρ δ (joinMetric g h) := by
  rintro ⟨⟨b,a⟩,v⟩ ⟨hb,ha,hv⟩ i j
  change a ∈ joinLabels S U at ha
  change v ∈ closedBall (joinCenter o q a) δ at hv
  rcases ha with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
  · rw [joinCenter_left] at hv
    let z : (ℝ × ℝ × X × Y) × E := ((b,0,x,0),v)
    let A : (ℝ × ℝ × X × Y) × E → (ℝ × X) × E := fun w => ((w.1.1,w.1.2.2.1),w.2)
    have sm : ContDiffAt ℝ (⊤ : ℕ∞) A z := by unfold A; fun_prop
    have e := (left ((b,x),v) ⟨hb,hx,hv⟩ i j).comp (f:=A) z sm
    apply e.congr_of_eventuallyEq
    have near : ∀ᶠ w in 𝓝 z, w.1.2.1 < 1/2 :=
      (isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_fst))
        continuous_const).eventually_mem (by change (0:ℝ) < 1/2; norm_num)
    filter_upwards [near] with w hw
    simp only [Function.comp_apply,A,joinMetric,ite_eq_left hw]
  · rw [joinCenter_right] at hv
    let z : (ℝ × ℝ × X × Y) × E := ((b,1,0,y),v)
    let A : (ℝ × ℝ × X × Y) × E → (ℝ × Y) × E := fun w => ((w.1.1,w.1.2.2.2),w.2)
    have sm : ContDiffAt ℝ (⊤ : ℕ∞) A z := by unfold A; fun_prop
    have e := (right ((b,y),v) ⟨hb,hy,hv⟩ i j).comp (f:=A) z sm
    apply e.congr_of_eventuallyEq
    have near : ∀ᶠ w in 𝓝 z, 1/2 < w.1.2.1 :=
      (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_fst))).eventually_mem
        (by change (1:ℝ)/2 < 1; norm_num)
    filter_upwards [near] with w hw
    simp only [Function.comp_apply,A,joinMetric,ite_eq_right hw.not_gt]

def areaExcessProfile : (ℝ × AreaLabel) → SecondOrder.MetricField :=
  joinMetric shellExcess (joinMetric (fun w x => gram w.1 x - 1) (fun _ _ => 0))

theorem relative_profile_smooth {ε δ : ℝ} (le : δ ≤ 1/4) :
    ProfileSmooth (areaLabels ε δ) areaCenter 1 (1/2) δ areaExcessProfile := by
  have cone : ProfileSmooth (shellLabels ε) Prod.snd 1 (1/2) δ shellExcess := by
    rintro ⟨⟨b,a⟩,x⟩ ⟨_,h,hx⟩ i j
    change a ∈ shellLabels ε at h
    have lo := unitCenters_lower h.2 (closedBall_subset_closedBall le hx)
    have hw : 0 < flatNorm (coord.symm x) := lt_of_lt_of_le (by norm_num) lo
    exact shellExcess_smooth (z:=((b,a),x)) h.1.1.1.1 hw i j
  have cap : ProfileSmooth (closedBall (0:E) δ⁻¹) id 1 (1/2) δ
      (fun w x => gram w.1 x - 1) := by
    intro z hz i j
    have h := mem_closedBall.mp hz.1
    rw [Real.dist_eq,abs_le] at h
    have pos : 0 < z.1.1 := by linarith [h.1]
    have sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : (ℝ × E) × E => (p.1.1,p.2)) z :=
      (contDiffAt_fst.comp z contDiffAt_fst).prodMk contDiffAt_snd
    have res := (gram_joint_smooth (z:=(z.1.1,z.2)) pos i j).comp
      (f:=fun p : (ℝ × E) × E => (p.1.1,p.2)) z sm
    simp only [Matrix.sub_apply]
    exact res.sub contDiffAt_const
  have flat : ProfileSmooth (closedBall (0:E) δ⁻¹) id 1 (1/2) δ (fun _ _ => 0) :=
    fun _ _ _ _ => contDiffAt_const
  exact cone.join (cap.join flat)

end Ricci5.Kummer.RealGeometry
