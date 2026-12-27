import Ricci5.MovingCapMoments
import Ricci5.ProjectedDirichlet

/-! The operator eliminated in the finite-strip projected Dirichlet problem
is the actual moving-moment functional applied only to (w, ∂z w).
The bounds below exhibit the positive power of the strip length. -/
noncomputable section
open Set
open scoped InnerProductSpace
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def momentJets (c : ℝ) (qt qzz qz adj : Fin 3 → H) : H×H →L[ℝ] Coeff :=
  (testMap (fun i => adj i+(qt i-c • qzz i))).comp (ContinuousLinearMap.fst ℝ H H) -
    (2*c) • (testMap qz).comp (ContinuousLinearMap.snd ℝ H H)

theorem momentJets_apply (c : ℝ) (qt qzz qz adj : Fin 3 → H) (w wz : H) :
    momentJets c qt qzz qz adj (w,wz)=movingRemainder c qt qzz qz adj w wz := by
  funext i
  change ⟪adj i+(qt i-c • qzz i),w⟫_ℝ-(2*c)*⟪qz i,wz⟫_ℝ=_
  rw [inner_add_left]; rfl

def signedGramInverse (A : PeriodMatrix) : Coeff →L[ℝ] Coeff := -A⁻¹.mulVecLin.toContinuousLinearMap

theorem signedGramInverse_apply (A : PeriodMatrix) (b : Coeff) : signedGramInverse A b=multipliers A b := rfl

def feedback (A : PeriodMatrix) (c : ℝ) (qt qzz qz adj : Fin 3 → H) :
    H×H →L[ℝ] Coeff := (signedGramInverse A).comp (momentJets c qt qzz qz adj)

theorem feedback_apply (A : PeriodMatrix) (c : ℝ) (qt qzz qz adj : Fin 3 → H) (w wz : H) :
    feedback A c qt qzz qz adj (w,wz)=multipliers A (movingRemainder c qt qzz qz adj w wz) := by
  simp only [feedback,ContinuousLinearMap.comp_apply,momentJets_apply,signedGramInverse_apply]

/-- The two inputs are measured together in the product norm. The
coefficient operator may vary at full parabolic Hölder regularity. -/
theorem feedback_on_strip {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h α γ K B : ℝ} (hh : 0<h) (hh' : h≤1) (hα : 0<α) (hα' : α<1)
    (hγ : 1/2≤γ) (hK : 0≤K) (hB : 0≤B)
    (J : ℝ → ℝ → V) (A : AxialPoint → V →L[ℝ] E)
    (initial : ∀ x, J 0 x=0)
    (space : ∀ t∈Icc 0 h, ∀ x y, ‖J t x-J t y‖≤K*dist x y)
    (time : ∀ t∈Icc 0 h, ∀ s∈Icc 0 h, ∀ x, ‖J t x-J s x‖≤K*|t-s|^γ)
    (bound : ∀ p : AxialPoint, p.t∈Icc 0 h → ‖A p‖≤B)
    (holder : ∀ p q : AxialPoint, p.t∈Icc 0 h → q.t∈Icc 0 h → ‖A p-A q‖≤B*(dist p q)^α) :
    let gain := h^(γ*(1-α))
    (∀ p : AxialPoint, p.t∈Icc 0 h → ‖A p (J p.t p.z)‖≤B*K*gain) ∧
    ∀ p q : AxialPoint, p.t∈Icc 0 h → q.t∈Icc 0 h →
      ‖A p (J p.t p.z)-A q (J q.t q.z)‖≤3*B*K*gain*(dist p q)^α := by
  dsimp only
  obtain ⟨v,difference⟩ := short_strip_jet hh hh' hα hα' hγ hK J initial space time
  have gpos : 0≤γ := by linarith
  have gain : h^γ≤h^(γ*(1-α)) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh' (by nlinarith [mul_nonneg gpos hα.le])
  have size (p : AxialPoint) (hp : p.t∈Icc 0 h) := (v p.t hp p.z).trans (mul_le_mul_of_nonneg_left gain hK)
  constructor
  · intro p hp
    exact ((A p).le_opNorm _).trans ((mul_le_mul (bound p hp) (size p hp) (norm_nonneg _) hB).trans_eq (mul_assoc ..).symm)
  · intro p q hp hq
    have dj : ‖J p.t p.z-J q.t q.z‖≤2*K*h^(γ*(1-α))*(dist p q)^α := difference p.t hp q.t hq p.z q.z
    have e : A p (J p.t p.z)-A q (J q.t q.z) =
        A p (J p.t p.z-J q.t q.z)+(A p-A q) (J q.t q.z) := by
      simp only [map_sub,ContinuousLinearMap.sub_apply]; abel
    rw [e]
    calc
      _ ≤ ‖A p‖*‖J p.t p.z-J q.t q.z‖+‖A p-A q‖*‖J q.t q.z‖ :=
        (norm_add_le _ _).trans (add_le_add ((A p).le_opNorm _) ((A p-A q).le_opNorm _))
      _ ≤ B*(2*K*h^(γ*(1-α))*(dist p q)^α)+(B*(dist p q)^α)*(K*h^(γ*(1-α))) :=
        add_le_add (mul_le_mul (bound p hp) dj (norm_nonneg _) hB)
          (mul_le_mul (holder p q hp hq) (size q hq) (norm_nonneg _) (by positivity))
      _ = _ := by ring

end Ricci5.PeriodMoments
