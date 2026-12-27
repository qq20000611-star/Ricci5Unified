import Ricci5.KummerTransverseMultiply

/-! # An integral multiplier estimate with varying prefix lengths -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Transverse

open Kummer.AxisHeat Parametrix AtlasHeat SliceHeat MeasureTheory
open ProductAtlas (Mild)
variable {T α M N C r : ℝ} {z y : Y} {D U : Set Y}
  {ι X : Type} [TopologicalSpace X] {L : Prefixes ι T} {f g : X → ι → Field}
  {x : X} {K S : Set X}

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℝ}
  {F : ι → Y → Ω → ℝ} {W : Set Ω}

theorem bounded_integral (e : Integrable P μ) {g : Ω → ℝ}
    (h : ∀ᵐ w ∂μ, |g w| ≤ M*P w) : |∫ w, g w ∂μ| ≤ M * ∫ w, P w ∂μ := by
  rw [← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le (e.const_mul M) h

def Mask (π : Ω → X) (K : Set X) (f : X → ι → Field) (F : ι → Y → Ω → ℝ)
    (w : Ω) (a : ι) (y : Y) :=
  (π w ∈ K → F a y w = f (π w) a y) ∧ (π w ∉ K → F a y w = 0)

omit [TopologicalSpace X] in
theorem integrate {π : Ω → X} (h : Region L α f K z) (d : U ∈ 𝓝[slab T] z)
    (s : ∀ a, ∀ y ∈ U ∩ slab (L.time a), AEStronglyMeasurable (F a y) μ)
    (e : Integrable P μ) (p : ∀ w, 0 ≤ P w)
    (q : ∀ w, π w ∈ K → 1 ≤ P w)
    (m : ∀ a, ∀ y ∈ U ∩ slab (L.time a), ∀ᵐ w ∂μ, Mask π K f F w a y) :
    Uniform L α (fun a y => ∫ w, F a y w ∂μ) z := by
  obtain ⟨D,c,M,j,b⟩ := h
  let I := ∫ w, P w ∂μ
  have l : 0 ≤ I := integral_nonneg p
  refine ⟨_,inter_mem d c,M*I,by positivity,fun a => ?_⟩
  have n := L.nn a
  have u {y} (i : y ∈ U ∩ D ∩ slab (L.time a)) : y ∈ U ∩ slab (L.time a) := ⟨i.1.1,i.2⟩
  have r {y} (i : y ∈ U ∩ D ∩ slab (L.time a)) : y ∈ D ∩ slab (L.time a) := ⟨i.1.2,i.2⟩
  have k (y) (i : y ∈ U ∩ D ∩ slab (L.time a)) :
      ∀ᵐ w ∂μ, |F a y w| ≤ (M*L.size a)*P w := by
    filter_upwards [m a y (u i)] with w v
    by_cases t : π w ∈ K
    · rw [v.1 t]
      exact ((b _ t a).1 _ (r i)).trans (le_mul_of_one_le_right (by positivity) (q _ t))
    rw [v.2 t,abs_zero]
    exact mul_nonneg (by positivity) (p w)
  have t (y) (i : y ∈ U ∩ D ∩ slab (L.time a)) : Integrable (F a y) μ :=
    (e.const_mul _).mono' (s a y (u i)) (k y i)
  constructor
  · intro y i
    exact (bounded_integral e (k y i)).trans_eq (by dsimp only [I]; ring)
  intro x i y v h' h0 near
  rw [←integral_sub (t y v) (t x i)]
  refine (bounded_integral (M:=M*L.size a*h'^α) e ?_).trans_eq (by dsimp only [I]; ring)
  filter_upwards [m a y (u v),m a x (u i)] with w b₁ b₂
  by_cases j' : π w ∈ K
  · rw [b₁.1 j',b₂.1 j']
    exact ((b _ j' a).2 (r i) (r v) h0 near).trans
      (le_mul_of_one_le_right (by positivity) (q _ j'))
  rw [b₁.2 j',b₂.2 j',sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (p w)

end

end Ricci5.Transverse
