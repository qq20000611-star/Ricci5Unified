import Ricci5.KummerJetOperator

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint smoothness of the covector rough operator for a family of
metrics. The partial derivatives in the Christoffel symbols act on the
space variable alone, including when the parameter also varies. -/
noncomputable section
namespace Ricci5.Kummer.Schauder.SecondOrder
open LocalMetric LocalMetric.ShiftedSlice ChartCompactness
set_option synthInstance.maxSize 4096
local instance paramJetGroup : NormedAddCommGroup FullJet := inferInstance
local instance paramJetSpace : NormedSpace ℝ FullJet := inferInstance
local instance paramRowGroup : NormedAddCommGroup (FullJet →L[ℝ] ℝ) := inferInstance
local instance paramRowSpace : NormedSpace ℝ (FullJet →L[ℝ] ℝ) := inferInstance
local notation "D" => partialDeriv
local notation "Γ" => christoffel
local notation "∞" => (⊤ : ℕ∞)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem param_det {A : X → CoordinateMatrix 4} {q : X}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) q) :
    ContDiffAt ℝ ∞ (fun z => (A z).det) q := by
  simp_rw [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  suffices ∀ s : Finset I, ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, A z (σ i) i) q from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h (σ i) i).mul ih

private theorem param_inv {A : X → CoordinateMatrix 4} {q : X}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) q) (det : (A q).det ≠ 0) (i j : I) :
    ContDiffAt ℝ ∞ (fun z => (A z)⁻¹ i j) q := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply ((param_det h).inv det).mul
  apply param_det
  intro k l
  by_cases eq : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffAt_const
  · simp only [Matrix.updateRow_ne eq]
    exact h k l

private theorem param_partial {p : X × E} {f : X → E → ℝ}
    (h : ContDiffAt ℝ ∞ (fun z : X × E => f z.1 z.2) p) (i : I) :
    ContDiffAt ℝ ∞ (fun z : X × E => D (f z.1) i z.2) p := by
  have sm : ContDiffAt ℝ ∞ (Function.uncurry (fun z : X × E => f z.1)) (p,p.2) :=
    h.comp (p,p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (sm.fderiv (m:=∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

private def paramValue (j : I) : FullJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : E →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E _)

private def paramFirst (i j : I) : FullJet →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ E (Pi.single i 1 : E))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private def paramGrad (m : MetricField) (i j : I) (x : E) : FullJet →L[ℝ] ℝ :=
  paramFirst i j - ∑ l, Γ m x l i j • paramValue l

private def paramRemainder (m : MetricField) (i k j : I) (x : E) : FullJet →L[ℝ] ℝ :=
  ((∑ l, D (fun z => Γ m z l k j) i x • paramValue l) +
   ∑ l, Γ m x l k j • paramFirst i l) +
  (∑ l, Γ m x l i k • paramGrad m l j x) +
   ∑ l, Γ m x l i j • paramGrad m k l x

variable {m : X → MetricField} {p : X × E}

theorem roughCLM_parametric_smooth
    (sm : ∀ i k, ContDiffAt ℝ ∞ (fun z : X × E => m z.1 z.2 i k) p)
    (det : (m p.1 p.2).det ≠ 0) (r : ℝ) (j : I) :
    ContDiffAt ℝ ∞ (fun z : X × E => roughCLM (m z.1) r j z.2) p := by
  have inv := param_inv (A:=fun z : X × E => m z.1 z.2) sm det
  have part (i k l : I) : ContDiffAt ℝ ∞
      (fun z : X × E => D (fun y => m z.1 y k l) i z.2) p :=
    param_partial (f:=fun t y => m t y k l) (sm k l) i
  have g (l i k : I) : ContDiffAt ℝ ∞ (fun z : X × E => Γ (m z.1) z.2 l i k) p :=
    contDiffAt_const.mul (ContDiffAt.sum (s:=Finset.univ) fun a _ =>
      (inv l a).mul (((part i k a).add (part k i a)).sub (part a i k)))
  have dg (l i k a : I) : ContDiffAt ℝ ∞
      (fun z : X × E => D (fun y => Γ (m z.1) y l i k) a z.2) p :=
    param_partial (f:=fun t y => Γ (m t) y l i k) (g l i k) a
  have grad (i k : I) : ContDiffAt ℝ ∞
      (fun z : X × E => paramGrad (m z.1) i k z.2) p :=
    contDiffAt_const.sub (ContDiffAt.sum (s:=Finset.univ) fun l _ =>
      (g l i k).smul contDiffAt_const)
  have rem (i k : I) : ContDiffAt ℝ ∞
      (fun z : X × E => paramRemainder (m z.1) i k j z.2) p := by
    unfold paramRemainder
    apply ContDiffAt.add
    · apply ContDiffAt.add
      · apply ContDiffAt.add
        · exact ContDiffAt.sum fun l _ => (dg l k j i).smul contDiffAt_const
        · exact ContDiffAt.sum fun l _ => (g l k j).smul contDiffAt_const
      · exact ContDiffAt.sum fun l _ => (g l i k).smul (grad l j)
    · exact ContDiffAt.sum fun l _ => (g l i j).smul (grad k l)
  have a (i k : I) : ContDiffAt ℝ ∞ (fun z : X × E => r*(m z.1 z.2)⁻¹ i k) p :=
    contDiffAt_const.mul (inv i k)
  unfold roughCLM
  apply ContDiffAt.sub
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (a i k).smul contDiffAt_const
  · exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (a i k).smul (rem i k)

theorem roughCLM_parametric_c2
    (sm : ∀ i k, ContDiffAt ℝ ∞ (fun z : X × E => m z.1 z.2 i k) p)
    (det : (m p.1 p.2).det ≠ 0) (j : I) :
    ContDiffAt ℝ 2 (fun z : X × E => roughCLM (m z.1) 1 j z.2) p :=
  (roughCLM_parametric_smooth (m:=m) sm det 1 j).of_le (by simp)

end Ricci5.Kummer.Schauder.SecondOrder
