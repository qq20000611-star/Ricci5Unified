import Ricci5.KummerOrbitExceptionalVolume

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


open QuatCalc
variable {M : IndependentMarking} {A : Mat} {u : ℕ → SmoothPotentialTriple}
  {g : GaugeMetric} {X : Tip → Resolved → Two} {P Q : Tip → GlobalModeForm}

def MetricBasis (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (y : Resolved) (E : Module.Basis (Fin 4) ℝ (RTangent y)) :=
  ∀ i j, M.limitMetric A u y (E i) (E j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j

theorem GlobalModeData.metricBasis (d : M.GlobalModeData A u g X P Q) (y : Resolved) :
    ∃ E, M.MetricBasis A u y E := by
  obtain ⟨s,Γ,F,hy,h,k⟩ := d.atlas y
  have t := h.flat (s.coord y) hy.2
  obtain ⟨x,hx⟩ := t.unit
  let B := Module.Basis.mk (Mode.axes_independent t.data.patch.toQuaternionPatch hx)
    (le_of_eq (t.span x hx).symm)
  refine ⟨B.map (s.basis hy).toLinearEquiv,?_⟩
  intro i j
  simp only [B,Module.Basis.map_apply,Module.Basis.mk_apply]
  exact ((k y hy).1 _ _).trans (t.gram x hx i j)

theorem MetricBasis.coefficient {y : Resolved} {E : Module.Basis (Fin 4) ℝ (RTangent y)}
    (h : M.MetricBasis A u y E) (v : RTangent y) (j : Fin 4) :
    E.repr v j = M.limitMetric A u y v (E j) := by
  conv => rhs; arg 1; rw [←E.sum_repr v]
  unfold MetricBasis at h
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,Matrix.one_apply,smul_eq_mul]
  simp

theorem GlobalModeData.tensor_trace (d : M.GlobalModeData A u g X P Q)
    (t : M.ModeIntegrals A u P Q) (i l : ModeIndex) (y : Resolved)
    (E : Module.Basis (Fin 4) ℝ (RTangent y)) (h : M.MetricBasis A u y E) :
    M.modeTrace A u (Q i.1) (Q l.1) i.2 l.2 y =
      ∑ j, ∑ k, M.modeFamily A u Q i y (E j) (E k) * M.modeFamily A u Q l y (E j) (E k) := by
  rw [modeTrace,LinearMap.trace_eq_matrix_trace ℝ E,LinearMap.toMatrix_mul,Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,h.coefficient,h.coefficient,
    t.lower,t.lower,d.symmetric i.1 i.2 y (E k) (E j)]
  rfl

def tensorGram (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple)
    (Q : Tip → GlobalModeForm) (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y))
    (i l : ModeIndex) :=
  ∫ y, ∑ j, ∑ k, M.modeFamily A u Q i y (E y j) (E y k) *
    M.modeFamily A u Q l y (E y j) (E y k) ∂kummerVolume

theorem GlobalModeData.tensorGram_eq (d : M.GlobalModeData A u g X P Q)
    (t : M.ModeIntegrals A u P Q) (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y))
    (h : ∀ y, M.MetricBasis A u y (E y)) :
    M.tensorGram A u Q E = M.halfTraceGram A u Q := by
  funext i l
  rw [←metric_trace_eq]
  exact integral_congr_ae (ae_of_all _ fun y => (d.tensor_trace t i l y (E y) (h y)).symm)

theorem GlobalModeData.tensor_integrable (d : M.GlobalModeData A u g X P Q)
    (t : M.ModeIntegrals A u P Q) (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y))
    (h : ∀ y, M.MetricBasis A u y (E y)) (i l : ModeIndex) :
    Integrable (fun y => ∑ j, ∑ k, M.modeFamily A u Q i y (E y j) (E y k) *
      M.modeFamily A u Q l y (E y j) (E y k)) kummerVolume := by
  have r : Integrable (M.modeTrace A u (Q i.1) (Q l.1) i.2 l.2) kummerVolume :=
    (t.trace i.1 l.1 i.2 l.2).1.smul_measure (by simp)
  exact r.congr (ae_of_all _ fun y => d.tensor_trace t i l y (E y) (h y))

def RealizesTensorGram (a : ℝ) (p : Labels) (d : ℝ)
    (G : Labels → ModeIndex → ModeIndex → ℝ) : Prop :=
  ∀ v ∈ ball (0:Labels) d,
    ∃ (M : IndependentMarking) (A : Mat) (u : ℕ → SmoothPotentialTriple) (g : GaugeMetric)
      (X : Tip → Resolved → Two) (P Q : Tip → GlobalModeForm)
      (E : ∀ y, Module.Basis (Fin 4) ℝ (RTangent y)),
      M.GlobalModeData A u g X P Q ∧ M.PeriodModes A u P Q (relativePeriod a p v) ∧
      M.RicciFlatAtlas A u ∧ M.OrientedMetric A u ∧ M.HasMetricVolume A u kummerVolume ∧
      (∀ y, M.MetricBasis A u y (E y)) ∧ G v = M.tensorGram A u Q E

theorem RealizesTensorGram.trace {a d : ℝ} {p : Labels} {G : Labels → ModeIndex → ModeIndex → ℝ}
    (h : RealizesTensorGram a p d G) : RealizesGram a p d G := by
  intro v hv
  obtain ⟨N,B,w,γ,Y,V,W,E,dg,m,_,_,_,he,e⟩ := h v hv
  exact ⟨N,B,w,γ,Y,V,W,dg,m,e.trans (dg.tensorGram_eq m.toModeIntegrals E he)⟩

theorem prescribed_tensor_gram_jets {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧
    (∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
      ∃ G, RealizesTensorGram (R^8) p d G) ∧
    ∀ n : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels,
      (∀ b, magnitude (p b) ∈ Icc c C) → ∀ G, RealizesTensorGram (R^8) p d G →
      ∀ v ∈ ball (0:Labels) d, ∀ i l,
      ‖iteratedFDeriv ℝ n (fun w => G w i l - (if i = l then 1 else 0)) v‖ ≤ L * (R^8)^4 := by
  obtain ⟨d,r,K,L,H,_,hd,hr,_,_,fam⟩ := prescribed_period_modes hc hC
  refine ⟨d,r,hd,hr,?_,?_⟩
  · intro R hR p band
    obtain ⟨s,N,B,_,info⟩ := fam R hR p band
    refine ⟨fun v i l => (if i = l then 1 else 0) +
      gramPolynomial i l (relativePeriod (R^8) p v),?_⟩
    intro v hv
    obtain ⟨_,_,_,_,_,_,T,_,_,_,_,sol,_,_,ori,ric,_,_,⟨X,P,Q,dg,m⟩,_⟩ := info v hv
    choose E he using dg.metricBasis
    refine ⟨N v,_,_,_,X,P,Q,E,dg,m,ric,ori,sol.metricVolume,he,?_⟩
    rw [dg.tensorGram_eq m.toModeIntegrals E he]
    funext i l
    exact (m.entries i l).symm
  · intro n
    obtain ⟨B,bp,b⟩ := uniform_trace_jets hC d n
    exact ⟨B,bp,fun R _ p hp G hg => b (R^8) p (fun i => (hp i).2) G hg.trace⟩

end Ricci5.Kummer.Forms.IndependentMarking
