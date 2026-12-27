import Ricci5.CapCausalHolder
import Ricci5.MovingCapFeedback

/-! Obtaining the small time gain from the spatial and time estimates
of the unprojected solution jet. Constants may depend on the fixed
truncation, but not on the starting time of the short interval. -/
noncomputable section
open Set
namespace Ricci5.PeriodMoments.AxialHolder
open Ricci5.CapMoments
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {T L α B C γ : ℝ} {K : Space T L α →L[ℝ] Space T L α}

def relative (s : ℝ) (p : Cylinder T) : AxialPoint := ⟨p.val.z,p.val.t-s⟩

theorem relative_dist (s : ℝ) (p q : Cylinder T) :
    dist (relative s p) (relative s q)=dist p q := by
  change |p.val.z-q.val.z|+Real.sqrt |p.val.t-s-(q.val.t-s)|=
    |p.val.z-q.val.z|+Real.sqrt |p.val.t-q.val.t|
  rw [sub_sub_sub_cancel_right]

/-- J can be the pair (w, ∂zw), and A the signed inverse Gram
composed with the moving moment functional. Coefficients are expressed
relative to the left endpoint and may be extended constantly past T. -/
def JetControl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Space T L α →L[ℝ] Space T L α) (B C γ : ℝ) : Prop :=
  ∀ s∈Ico (0:ℝ) T, ∀ h∈Ioc (0:ℝ) 1, ∀ v : Space T L α,
    (0<s → ∀ x : Cylinder T, x.val.t≤s → value v x=0) →
    ∃ (J : ℝ → ℝ → V) (A : AxialPoint → V →L[ℝ] Coeff),
      (∀ x, J 0 x=0) ∧
      (∀ t∈Icc 0 h, ∀ x y, ‖J t x-J t y‖≤C*‖v‖*dist x y) ∧
      (∀ t∈Icc 0 h, ∀ r∈Icc 0 h, ∀ x, ‖J t x-J r x‖≤C*‖v‖*|t-r|^γ) ∧
      (∀ p : AxialPoint, p.t∈Icc 0 h → ‖A p‖≤B) ∧
      (∀ p q : AxialPoint, p.t∈Icc 0 h → q.t∈Icc 0 h → ‖A p-A q‖≤B*(dist p q)^α) ∧
      ∀ p : Cylinder T, p.val.t∈Icc s (s+h) →
        value (K v) p=A (relative s p) (J (relative s p).t (relative s p).z)

theorem local_gain_of_jets (ha : 0<α) (ha' : α<1) (hγ : 1/2≤γ)
    (hb : 0≤B) (hc : 0≤C) (control : JetControl V K B C γ) :
    ∃ h : ℝ, 0<h ∧ LocalGain K h := by
  obtain ⟨r,hr,h₁,small⟩ := short_feedback (B:=12*B*C) (by linarith : 0<γ) ha'
  let h := r/2
  have hp : 0<h := half_pos hr
  have hl : h<r := half_lt_self hr
  have ht := hl.le.trans h₁
  refine ⟨h,hp,?_⟩
  intro s hs v past
  obtain ⟨J,A,zero,space,time,bound,holder,eq⟩ := control s hs h ⟨hp,ht⟩ v past
  obtain ⟨size,diff⟩ := feedback_on_strip hp ht ha ha' hγ
    (mul_nonneg hc (norm_nonneg v)) hb J A zero space time bound holder
  have near (x : Cylinder T) (hx : x.val.t∈Icc s (s+h)) : (relative s x).t∈Icc 0 h :=
    ⟨sub_nonneg.mpr hx.1,by change x.val.t-s≤h; linarith [hx.2]⟩
  have coef : 3*B*(C*‖v‖)*h^(γ*(1-α))≤‖v‖/4 := by
    linarith [mul_le_mul_of_nonneg_right (small h ⟨hp,hl⟩).le (norm_nonneg v)]
  constructor
  · intro x hx
    rw [eq x hx]
    refine (size _ (near x hx)).trans (le_trans ?_ coef)
    have b : 0≤B*(C*‖v‖)*h^(γ*(1-α)) := by positivity
    linarith
  · intro x hx y hy
    rw [eq x hx,eq y hy]
    have m := diff _ _ (near x hx) (near y hy)
    rw [relative_dist] at m
    exact m.trans (mul_le_mul_of_nonneg_right coef (by positivity))

end Ricci5.PeriodMoments.AxialHolder
