import Ricci5.EguchiHansonVolumeFrame
import Ricci5.EguchiHansonBoxMeasure
import Ricci5.EguchiHansonOpenBox

/-! Matching seam traces and vanishing polar fluxes. Bounded radial
component at the bolt is enough. V need not extend as a vector in the
Euler chart, and no limit of its direction there is postulated. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
namespace Ricci5.EguchiHanson.AngularForms.FrameJet
open LocalMetric PeriodForm

variable {a : ℝ} {V : VField}

def angularField (V : VField) (r t p q : ℝ) := V (coords (r,t,p,q))

structure EulerTraces (a : ℝ) (V : VField) : Prop where
  near : ∀ z∈OpenAngles, ∃ C : ℝ,
    ∀ᶠ r in 𝓝[>] a, |V (coords (r,z)) 0|≤C
  far : ∀ z∈OpenAngles, ∀ᶠ r in atTop, V (coords (r,z)) 0=0
  polar : ∀ r∈Ioi a, ∀ p∈Az, ∀ q∈Az,
    ContinuousOn (fun t => angularField V r t p q) (Icc 0 Real.pi)
  phi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ q∈Az,
    ContinuousOn (fun p => angularField V r t p q) (Icc 0 (2*Real.pi)) ∧
    angularField V r t (2*Real.pi) q=angularField V r t 0 q
  psi : ∀ r∈Ioi a, ∀ t∈Polar, ∀ p∈Az,
    ContinuousOn (fun q => angularField V r t p q) (Icc 0 (2*Real.pi)) ∧
    angularField V r t p (2*Real.pi)=angularField V r t p 0

theorem balanced_of_continuous {l : ℝ} {g : ℝ → ℝ} (hl : 0<l)
    (d : ContinuousOn g (Icc 0 l)) (eq : g l=g 0) : Balanced l g := by
  have h₀ := (d 0 (left_mem_Icc.mpr hl.le)).tendsto
  have h₁ := (d l (right_mem_Icc.mpr hl.le)).tendsto
  rw [eq] at h₁
  exact ⟨g 0,h₀.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self |>.trans' (by
    rw [nhdsWithin_Ioo_eq_nhdsGT hl])),h₁.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self |>.trans' (by
    rw [nhdsWithin_Ioo_eq_nhdsLT hl]))⟩

theorem bolt_limit (e : EulerTraces a V) (z) (hz : z∈OpenAngles) :
    Tendsto (fun r => (densityFrame a (coords (r,z)) *ᵥ V (coords (r,z))) 0) (𝓝[>] a) (𝓝 0) := by
  obtain ⟨C,d⟩ := e.near z hz
  let b (r : ℝ) := r*discRoot a r*Real.sin z.1/8
  have c : Continuous b := by unfold b discRoot; fun_prop
  have cb := (c.tendsto a).mono_left (nhdsWithin_le_nhds (s:=Ioi a))
  rw [show b a=0 by simp [b,discRoot]] at cb
  have bound := cb.abs.mul_const C
  rw [abs_zero,zero_mul] at bound
  apply squeeze_zero_norm' _ bound
  filter_upwards [d] with r hr
  change ‖(densityFrame a (coords (r,z)) *ᵥ V (coords (r,z))) 0‖≤|b r| * C
  have el : (densityFrame a (coords (r,z)) *ᵥ V (coords (r,z))) 0=b r*V (coords (r,z)) 0 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame,b,coords]
  rw [el,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)

theorem angle_traces (ha : 0<a) (e : EulerTraces a V) :
    BoxTrace a (fun i y => (densityFrame a (coords y) *ᵥ V (coords y)) i) := by
  have pi := Real.pi_pos
  have pp : 0<2*Real.pi := by positivity
  refine ⟨bolt_limit e,?_,?_,?_,?_⟩
  · intro z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [e.far z hz] with r hr
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame,hr]
  · intro r hr p hp q hq
    apply balanced_of_continuous pi
    · have d (i : Fin 4) : ContinuousOn (fun t => V (coords (r,t,p,q)) i) (Icc 0 Real.pi) :=
        (continuous_apply i).comp_continuousOn (e.polar r hr p hp q hq)
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame]
      simp only [show ∀ t, coords (r,t,p,q) 1=t from fun _ => rfl,
        show ∀ t, coords (r,t,p,q) 0=r from fun _ => rfl,
        show ∀ t, coords (r,t,p,q) 3=q from fun _ => rfl]
      refine ContinuousOn.add (ContinuousOn.mul ?_ (d 1)) (ContinuousOn.neg (ContinuousOn.mul ?_ (d 2)))
      all_goals fun_prop
    · simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame,coords]
  · intro r hr t ht q hq
    obtain ⟨dc,eq⟩ := e.phi r hr t ht q hq
    apply balanced_of_continuous pp
    · have d (i : Fin 4) : ContinuousOn (fun p => V (coords (r,t,p,q)) i) (Icc 0 (2*Real.pi)) :=
        (continuous_apply i).comp_continuousOn dc
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame]
      simp only [show ∀ p, coords (r,t,p,q) 0=r from fun _ => rfl,
        show ∀ p, coords (r,t,p,q) 3=q from fun _ => rfl]
      exact (continuousOn_const.mul (d 1)).add (continuousOn_const.mul (d 2))
    · unfold angularField at eq
      rw [eq]
      rfl
  · intro r hr t ht p hp
    obtain ⟨dc,eq⟩ := e.psi r hr t ht p hp
    apply balanced_of_continuous pp
    · have d (i : Fin 4) : ContinuousOn (fun q => V (coords (r,t,p,q)) i) (Icc 0 (2*Real.pi)) :=
        (continuous_apply i).comp_continuousOn dc
      have hd := (disc_pos ha hr).ne'
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,densityFrame]
      simp only [show ∀ q, coords (r,t,p,q) 1=t from fun _ => rfl,
        show ∀ q, coords (r,t,p,q) 0=r from fun _ => rfl,
        show ∀ q, coords (r,t,p,q) 3=q from fun _ => rfl]
      refine ContinuousOn.add (ContinuousOn.add (ContinuousOn.neg (ContinuousOn.mul ?_ (d 1)))
        (ContinuousOn.neg (ContinuousOn.mul ?_ (d 2)))) (continuousOn_const.mul (d 3))
      all_goals fun_prop
    · unfold angularField at eq
      rw [eq]
      simp [densityFrame,coords]
end Ricci5.EguchiHanson.AngularForms.FrameJet
