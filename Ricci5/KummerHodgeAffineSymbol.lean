import Ricci5.KummerHodgeLimitChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Covariance of the two complex Hodge rows under a constant complex
triangular change of coordinates. The differential of the form is only
real-linear. The antisymmetric row picks up a determinant, while the
Hermitian trace is invariant under simultaneous transport of the frame. -/
noncomputable section
namespace Ricci5.Kummer.HodgeAffine
open CanonicalForm Wirtinger ChartCompactness

def covPair (w v : C2) : ℂ := w.1*v.1+w.2*v.2

def directional (b : Bool) (D : C2 →L[ℝ] C2) (v t : C2) : ℂ :=
  (1/2)*(covPair (D v) t+sign b*covPair (D (Complex.I • v)) t)

private def proj (j : Fin 2) : C2 →L[ℝ] ℂ :=
  ![ContinuousLinearMap.fst ℝ ℂ ℂ,ContinuousLinearMap.snd ℝ ℂ ℂ] j

private theorem proj_apply (j : Fin 2) (v : C2) : proj j v=component v j := by
  fin_cases j <;> rfl

private def linearField (D : C2 →L[ℝ] C2) : Vec := fun j =>
  pack ((proj j).comp D) ((proj j).comp D).contDiff

private theorem linear_dir (D : C2 →L[ℝ] C2) (v : C2) (j : Fin 2) :
    (dir v (linearField D j)).val 0=component (D v) j := by
  change fderiv ℝ ((proj j).comp D) 0 v=_
  rw [((proj j).comp D).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,proj_apply]

private theorem linear_row (b : Bool) (D : C2 →L[ℝ] C2) (v t : C2) :
    row b (linearField D) 0 v t=directional b D v t := by
  simp only [row,W,mul_apply,C_apply,add_apply,linear_dir,directional,covPair,component,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

private theorem linear_axis (b : Bool) (D : C2 →L[ℝ] C2) (i j : Fin 2) :
    (W b (axis i) (linearField D j)).val 0=wirtingerJet b i j D := by
  simp only [W,mul_apply,C_apply,add_apply,linear_dir,wirtingerJet]

theorem directional_curl (H : Fin 2 → Fin 2 → ℂ) (D : C2 →L[ℝ] C2) (v t : C2) :
    directional false D v t-directional false D t v=area v t*(hodgeRows H D).1 := by
  simpa only [linear_row,curl,sub_apply,linear_axis,area,hodgeRows] using
    holomorphic_row (linearField D) 0 v t

theorem directional_trace (D : C2 →L[ℝ] C2) (v : C2) :
    directional true D v v=∑ b, ∑ i, component v i*star (component v b)*wirtingerJet true b i D := by
  simpa only [linear_row,linear_axis] using row_trace (linearField D) 0 v

def gram (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (i b : Fin 2) : ℂ :=
  ∑ l, (μ l:ℂ)*component (v l) i*star (component (v l) b)

theorem gram_trace (μ : Fin 2 → ℝ) (v : Fin 2 → C2) (D : C2 →L[ℝ] C2) :
    (hodgeRows (gram μ v) D).2=∑ l, (μ l:ℂ)*directional true D (v l) (v l) := by
  simp only [hodgeRows,gram,directional_trace,Fin.sum_univ_two]
  ring

structure Frame where
  base : ℂ
  shear : ℂ
  fibre : ℂ

def Frame.tangent (T : Frame) : C2 →L[ℂ] C2 :=
  (T.base • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (T.shear • ContinuousLinearMap.fst ℂ ℂ ℂ+T.fibre • ContinuousLinearMap.snd ℂ ℂ ℂ)

def Frame.dual (T : Frame) : C2 →L[ℂ] C2 :=
  (T.base • ContinuousLinearMap.fst ℂ ℂ ℂ+T.shear • ContinuousLinearMap.snd ℂ ℂ ℂ).prod
    (T.fibre • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem Frame.tangent_apply (T : Frame) (v : C2) :
    T.tangent v=(T.base*v.1,T.shear*v.1+T.fibre*v.2) := rfl

theorem Frame.dual_apply (T : Frame) (v : C2) :
    T.dual v=(T.base*v.1+T.shear*v.2,T.fibre*v.2) := rfl

theorem Frame.pair (T : Frame) (w v : C2) : covPair (T.dual w) v=covPair w (T.tangent v) := by
  simp only [covPair,Frame.dual_apply,Frame.tangent_apply]; ring

def Frame.jet (T : Frame) (D : C2 →L[ℝ] C2) : C2 →L[ℝ] C2 :=
  (T.dual.restrictScalars ℝ).comp (D.comp (T.tangent.restrictScalars ℝ))

theorem Frame.directional_jet (T : Frame) (b : Bool) (D : C2 →L[ℝ] C2) (v t : C2) :
    directional b (T.jet D) v t=directional b D (T.tangent v) (T.tangent t) := by
  change (1/2:ℂ)*(covPair (T.dual (D (T.tangent v))) t+
    sign b*covPair (T.dual (D (T.tangent (Complex.I • v)))) t)=_
  rw [T.pair,T.pair,map_smul]
  rfl

theorem Frame.rows (T : Frame) (D : C2 →L[ℝ] C2) (μ : Fin 2 → ℝ) (v u : Fin 2 → C2)
    (hv : ∀ l, T.tangent (u l)=v l) :
    hodgeRows (gram μ u) (T.jet D)=
      ((T.base*T.fibre)*(hodgeRows (gram μ v) D).1,(hodgeRows (gram μ v) D).2) := by
  apply Prod.ext
  · have e := directional_curl (gram μ u) (T.jet D) (axis 0) (axis 1)
    have hdet : area (T.tangent (axis 0)) (T.tangent (axis 1))=T.base*T.fibre := by
      simp [Frame.tangent_apply,axis,area]
    rw [T.directional_jet,T.directional_jet,directional_curl (gram μ v),hdet] at e
    simpa [axis,area] using e.symm
  · simp only [gram_trace,T.directional_jet,hv]

end Ricci5.Kummer.HodgeAffine
