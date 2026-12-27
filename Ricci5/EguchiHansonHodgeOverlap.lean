import Ricci5.KummerHodgeOverlapJet
import Ricci5.EguchiHansonInverse

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Both Hodge residuals on the overlap of the two genuine cap charts:
the coefficient of the (2,0)-form changes sign, and the scalar trace agrees.
The identity is valid for a real-differentiable local covector at every
positive Eguchi–Hanson scale. -/
noncomputable section
namespace Ricci5.Kummer.HodgeOverlap
open CanonicalForm Wirtinger ChartCompactness HodgeAffine EHMaximum

private def multiplier (p : C2) (l : Fin 2) : ℂ :=
  if l=0 then (transition p).base else (transition p).fibre

private theorem horizontal_change {p : C2} (hp : p.1≠0) :
    (transition p).tangent (horizontal p)=(transition p).base • horizontal (affineChange p) := by
  have hv := CapMetric.vertical_change hp (horizontal p)
  rw [←tangent_eq hp,vertical_horizontal,mul_zero] at hv
  have hbase : ((transition p).tangent (horizontal p)).1=(transition p).base := by
    simp [Frame.tangent_apply,horizontal]
  have hv' := vertical_horizontal (affineChange p)
  have hn : (CapMetric.weight (affineChange p).1:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (CapMetric.weight_pos _).ne'
  apply Prod.ext
  · simpa only [Prod.smul_fst,smul_eq_mul,horizontal,mul_one] using hbase
  · simp only [Prod.smul_snd,smul_eq_mul]
    apply mul_left_cancel₀ hn
    unfold CapMetric.vertical at hv hv'
    rw [hbase] at hv
    change _+_*1=0 at hv'
    linear_combination hv-(transition p).base*hv'

private theorem frame_change {p : C2} (hp : p.1≠0) (l : Fin 2) :
    (transition p).tangent (frame p l)=multiplier p l • frame (affineChange p) l := by
  fin_cases l
  · exact horizontal_change hp
  · simp [Frame.tangent_apply,frame,multiplier,alongFibre]

private theorem weight_change {a : ℝ} (ha : 0<a) {p : C2} (hp : p.1≠0) (l : Fin 2) :
    frameWeight a p l * Complex.normSq (multiplier p l)=frameWeight a (affineChange p) l := by
  have he : Q a (affineChange p)=Q a p := by simp only [Q,fibreSquare_change hp]
  have hh : CapMetric.weight (affineChange p).1=CapMetric.weight p.1/Complex.normSq p.1 := CapMetric.weight_inv hp
  have hn := (Complex.normSq_pos.mpr hp).ne'
  fin_cases l <;>
    simp [frameWeight,multiplier,transition,he,hh,Complex.normSq_neg,map_pow] <;>
    field_simp [hn,(CapMetric.weight_pos p.1).ne',(Q_pos ha p).ne']

private theorem gram_change {a : ℝ} (ha : 0<a) {p : C2} (hp : p.1≠0) :
    gram (frameWeight a p) (fun l => (transition p).tangent (frame p l)) =
      fun i b => (inverse a ha i b).val (affineChange p) := by
  funext i b
  rw [show (inverse a ha i b).val (affineChange p)=_ from inverse_frame ha _ i b]
  apply Finset.sum_congr rfl
  intro l _
  have comp (c : ℂ) (v : C2) (j : Fin 2) : component (c • v) j=c*component v j := by fin_cases j <;> rfl
  dsimp only
  rw [frame_change hp,comp,comp,star_mul',←weight_change ha hp l,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  change _=(_*((star (multiplier p l))*(multiplier p l)))*_*_
  ring

def residual (a : ℝ) (ha : 0<a) (w : C2 → C2) (p : C2) : C2 :=
  hodgeRows (fun i b => (inverse a ha i b).val p) (fderiv ℝ w p)

theorem residual_change {a : ℝ} (ha : 0<a) {p : C2} (hp : p.1≠0) {w : C2 → C2}
    (hw : DifferentiableAt ℝ w (affineChange p)) :
    residual a ha (pull w) p=(-(residual a ha w (affineChange p)).1,(residual a ha w (affineChange p)).2) := by
  have h := (transition p).rows (fderiv ℝ w (affineChange p)) (frameWeight a p)
    (fun l => (transition p).tangent (frame p l)) (frame p) (fun _ => rfl)
  have here : (fun i b => (inverse a ha i b).val p)=gram (frameWeight a p) (frame p) :=
    funext fun i => funext fun b => inverse_frame ha p i b
  simp only [gram_change ha hp,det_transition hp,neg_one_mul,←here] at h
  exact (pull_rows hp hw _).trans h

theorem kummer_overlap {a : ℝ} (ha : 0<a) (b : Tip) {y : Resolved}
    (hn : y∈chartSet b false) (hs : y∈chartSet b true) {w : C2 → C2}
    (hw : DifferentiableAt ℝ w (coordinates b true y)) :
    residual a ha (pull w) (coordinates b false y)=
      (-(residual a ha w (coordinates b true y)).1,(residual a ha w (coordinates b true y)).2) := by
  have he : coordinates b true y=affineChange (coordinates b false y) := chart_transition b y hn hs
  rw [he] at hw ⊢
  exact residual_change ha (overlap_slope_ne_zero b hn hs) hw

end Ricci5.Kummer.HodgeOverlap
