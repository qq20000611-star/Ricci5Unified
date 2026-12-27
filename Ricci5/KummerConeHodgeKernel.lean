import Ricci5.KummerConeLiouville
import Ricci5.KummerFlatHodgeKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Applying the transpose flat symbol to the four real first-order equations
makes each coefficient harmonic. The two-ended Liouville theorem then rules
out the intermediate blow-up on the punctured Euclidean cover of the cone. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.FlatCone
open Hopf
local notation "D" => LocalMetric.partialDeriv

private abbrev Entries := Fin 4 → Fin 4 → ℝ

/-- The four real rows of the same divergence / self-dual system as on the torus. -/
def rows (b : Fin 4 → Fin 4 → ℝ) : Fin 4 → ℝ := ![
  b 0 0+b 1 1+b 2 2+b 3 3, b 0 1-b 1 0+b 2 3-b 3 2,
  b 0 2-b 2 0+b 3 1-b 1 3, b 0 3-b 3 0+b 1 2-b 2 1]

theorem rows_complex (b : Fin 4 → Fin 4 → ℝ) (r : Fin 4) :
    (rows b r : ℂ)=FlatHodge.equations (fun i j => (b i j : ℂ)) r := by
  fin_cases r <;> simp [rows,FlatHodge.equations]

private def rowMap (r : Fin 4) : Entries →L[ℝ] ℝ :=
  let e (i j : Fin 4) : Entries →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j : (Fin 4 → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Entries →L[ℝ] (Fin 4 → ℝ))
  ![e 0 0+e 1 1+e 2 2+e 3 3, e 0 1-e 1 0+e 2 3-e 3 2,
    e 0 2-e 2 0+e 3 1-e 1 3, e 0 3-e 3 0+e 1 2-e 2 1] r

private theorem rowMap_apply (r : Fin 4) (b : Entries) : rowMap r b=rows b r := by
  fin_cases r <;> rfl

/-- Each of the four flat equations as a real continuous linear functional
of the matrix of first derivatives. -/
def flatRowMap (r : Fin 4) : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ := rowMap r

theorem flatRowMap_apply (r : Fin 4) (m : Fin 4 → Fin 4 → ℝ) : flatRowMap r m=rows m r := rowMap_apply r m

private theorem derive_row {u : Fin 4 → Source → ℝ} {x : Source}
    (hc : ∀ j, ContDiffAt ℝ 2 (u j) x)
    (h : ∀ᶠ y in 𝓝 x, rows (fun i j => D (u j) i y)=0) (a r : Fin 4) :
    rows (fun i j => D (D (u j) i) a x) r=0 := by
  let F (y : Source) : Entries := fun i j => D (u j) i y
  have hd i j := SpatialJet.partial_differentiable (hc j) i
  have hi (i : Fin 4) : DifferentiableAt ℝ (fun y => F y i) x :=
    differentiableAt_pi.mpr (hd i)
  have hF : DifferentiableAt ℝ F x := differentiableAt_pi.mpr hi
  have hJ : fderiv ℝ F x (Pi.single a 1)=fun i j => D (D (u j) i) a x := by
    funext i j
    rw [show F=(fun y i j => D (u j) i y) from rfl,fderiv_pi hi]
    change fderiv ℝ (fun y j => D (u j) i y) x (Pi.single a 1) j=_
    rw [fderiv_pi (hd i)]
    rfl
  have he : (rowMap r ∘ F) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [h] with y hy
    exact (rowMap_apply r (F y)).trans (congrFun hy r)
  have hzero := LocalMetric.partial_germ_eq he a
  rw [LocalMetric.partialDeriv,((rowMap r).hasFDerivAt.comp x hF.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,hJ,rowMap_apply] at hzero
  simpa [LocalMetric.partialDeriv] using hzero

/-- Algebraic trace cancellation for a symmetric array satisfying the
four prolonged first-order equations. It also applies to integrals against
derivatives of a smooth test function. -/
theorem trace_zero_of_rows {H : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hs : ∀ a i j, H i a j=H a i j) (E : ∀ a r, rows (H a) r=0) (j : Fin 4) :
    (∑ k, H k k j)=0 := by
  have h0 (a) : H a 0 0+H a 1 1+H a 2 2+H a 3 3=0 := E a 0
  have h1 (a) : H a 0 1-H a 1 0+H a 2 3-H a 3 2=0 := E a 1
  have h2 (a) : H a 0 2-H a 2 0+H a 3 1-H a 1 3=0 := E a 2
  have h3 (a) : H a 0 3-H a 3 0+H a 1 2-H a 2 1=0 := E a 3
  rw [Fin.sum_univ_four]
  fin_cases j
  · change H 0 0 0+H 1 1 0+H 2 2 0+H 3 3 0=0
    linear_combination (norm := (simp only [hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3]; ring))
      h0 0-h1 1-h2 2-h3 3
  · change H 0 0 1+H 1 1 1+H 2 2 1+H 3 3 1=0
    linear_combination (norm := (simp only [hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3]; ring))
      h0 1+h1 0+h2 3-h3 2
  · change H 0 0 2+H 1 1 2+H 2 2 2+H 3 3 2=0
    linear_combination (norm := (simp only [hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3]; ring))
      h0 2-h1 3+h2 0+h3 1
  · change H 0 0 3+H 1 1 3+H 2 2 3+H 3 3 3=0
    linear_combination (norm := (simp only [hs 0 1,hs 0 2,hs 0 3,hs 1 2,hs 1 3,hs 2 3]; ring))
      h0 3+h1 2-h2 1+h3 0

/-- Local consequence of the first-order system, with classical second derivatives. -/
theorem harmonic_components {u : Fin 4 → Source → ℝ} {x : Source}
    (hc : ∀ j, ContDiffAt ℝ 2 (u j) x)
    (h : ∀ᶠ y in 𝓝 x, rows (fun i j => D (u j) i y)=0) (j : Fin 4) :
    lap (u j) x=0 := by
  let H (a i j : Fin 4) := D (D (u j) i) a x
  have hs (a i j : Fin 4) : H i a j=H a i j := LocalMetric.partials_commute (hc j) i a
  have E (a r : Fin 4) : rows (H a) r=0 := derive_row hc h a r
  exact trace_zero_of_rows hs E j

/-- No point value or smooth extension at the origin is required. The estimate
is imposed on the punctured cover and in particular applies to lifted one-forms. -/
theorem weighted_cone_kernel_zero {u : Fin 4 → Source → ℝ} {δ : ℝ}
    (h₁ : -2<δ) (h₂ : δ<0) (hc : ∀ j x, x≠0 → ContDiffAt ℝ 2 (u j) x)
    (he : ∀ x, x≠0 → rows (fun i j => D (u j) i x)=0)
    (hg : ∀ j, ∃ C : ℝ, ∀ x, x≠0 → |u j x|≤C*mass x^(δ/2)) :
    ∀ j x, x≠0 → u j x=0 := by
  intro j x hx
  obtain ⟨C,hC⟩ := hg j
  apply harmonic_zero_of_weight h₁ h₂ (hc j) _ hC hx
  intro y hy
  apply harmonic_components (fun k => hc k y hy) _ j
  filter_upwards [isOpen_ne.mem_nhds hy] with z hz
  exact he z hz

end Ricci5.Kummer.FlatCone
