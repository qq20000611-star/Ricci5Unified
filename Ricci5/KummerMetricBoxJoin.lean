import Ricci5.KummerParametricMetric

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Disjoint compact families of labelled metric charts.
The tag is locally constant in its choice of metric near either
part of the parameter set. No differentiability of the centres is used. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.RealGeometry
open Schauder Schauder.SecondOrder

variable {X Y : Type}

def joinLabels [Zero X] [Zero Y] (S : Set X) (U : Set Y) : Set (ℝ × X × Y) :=
  (fun x => ((0:ℝ),x,(0:Y))) '' S ∪ (fun y => ((1:ℝ),(0:X),y)) '' U

def joinCenter (o : X → E) (q : Y → E) (a : ℝ × X × Y) : E :=
  (1-a.1) • o a.2.1 + a.1 • q a.2.2

def joinMetric (g : (ℝ × X) → MetricField) (h : (ℝ × Y) → MetricField)
    (a : ℝ × (ℝ × X × Y)) : MetricField :=
  if a.2.1 < 1/2 then g (a.1,a.2.2.1) else h (a.1,a.2.2.2)

variable {S : Set X} {U : Set Y} {o : X → E} {q : Y → E}
    {g : (ℝ × X) → MetricField} {h : (ℝ × Y) → MetricField}
    {t ρ δ : ℝ}

theorem mem_joinLabels_left [Zero X] [Zero Y] {x : X} (hx : x ∈ S) : ((0:ℝ),x,0) ∈ joinLabels S U :=
  Or.inl ⟨x,hx,rfl⟩

theorem mem_joinLabels_right [Zero X] [Zero Y] {y : Y} (hy : y ∈ U) : ((1:ℝ),0,y) ∈ joinLabels S U :=
  Or.inr ⟨y,hy,rfl⟩

@[simp] theorem joinCenter_left [Zero Y] (o : X → E) (q : Y → E) (x : X) :
    joinCenter o q (0,x,0) = o x := by simp [joinCenter]

@[simp] theorem joinCenter_right [Zero X] (o : X → E) (q : Y → E) (y : Y) :
    joinCenter o q (1,0,y) = q y := by simp [joinCenter]

@[simp] theorem joinMetric_left [Zero Y] (g : (ℝ × X) → MetricField) (h : (ℝ × Y) → MetricField)
    (b : ℝ) (x : X) : joinMetric g h (b,0,x,0) = g (b,x) := by norm_num [joinMetric]

@[simp] theorem joinMetric_right [Zero X] (g : (ℝ × X) → MetricField) (h : (ℝ × Y) → MetricField)
    (b : ℝ) (y : Y) : joinMetric g h (b,1,0,y) = h (b,y) := by norm_num [joinMetric]

theorem SmoothMetricBox.join [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (left : SmoothMetricBox S o t ρ δ g)
    (right : SmoothMetricBox U q t ρ δ h) :
    SmoothMetricBox (joinLabels S U) (joinCenter o q) t ρ δ (joinMetric g h) := by
  refine ⟨?_,?_,left.radius,?_,?_⟩
  · exact (left.compact.image (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).union
      (right.compact.image (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  · have ho := left.centers
    have hq := right.centers
    unfold joinCenter
    fun_prop
  · rintro ⟨⟨b,a⟩,v⟩ ⟨hb,ha,hv⟩ i j
    change a ∈ joinLabels S U at ha
    change v ∈ closedBall (joinCenter o q a) δ at hv
    rcases ha with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [joinCenter_left] at hv
      let z : (ℝ × ℝ × X × Y) × E := ((b,0,x,0),v)
      let A : (ℝ × ℝ × X × Y) × E → (ℝ × X) × E := fun w => ((w.1.1,w.1.2.2.1),w.2)
      have sm : ContDiffAt ℝ (⊤ : ℕ∞) A z := by unfold A; fun_prop
      have e := (left.smooth ((b,x),v) ⟨hb,hx,hv⟩ i j).comp (f:=A) z sm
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
      have e := (right.smooth ((b,y),v) ⟨hb,hy,hv⟩ i j).comp (f:=A) z sm
      apply e.congr_of_eventuallyEq
      have near : ∀ᶠ w in 𝓝 z, 1/2 < w.1.2.1 :=
        (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_fst))).eventually_mem
          (by change (1:ℝ)/2 < 1; norm_num)
      filter_upwards [near] with w hw
      simp only [Function.comp_apply,A,joinMetric,ite_eq_right hw.not_gt]
  · rintro ⟨⟨b,a⟩,v⟩ ⟨hb,ha,hv⟩
    change a ∈ joinLabels S U at ha
    change v ∈ closedBall (joinCenter o q a) δ at hv
    rcases ha with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [joinCenter_left] at hv
      simpa only [joinMetric_left] using left.pos ((b,x),v) ⟨hb,hx,hv⟩
    · rw [joinCenter_right] at hv
      simpa only [joinMetric_right] using right.pos ((b,y),v) ⟨hb,hy,hv⟩

end Ricci5.Kummer.RealGeometry

