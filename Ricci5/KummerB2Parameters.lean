import Ricci5.KummerB2DifferenceBound

/-! # Uniform smooth dependence of the inverse in the fixed marking -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m} {u v : Ω → Param m → V}

variable [shape : FlatShape]
theorem Inside.gain (a : M.Inside U S) (z : A.Solvable S) (c : M.Coefficients U)
    (g : M.Glue) (r : ν ∈ Ioo (0:ℝ) 2) (h : ∀ j, Good U A.R n (M.load ν u j)) :
    ∀ j, Good U A.R n (M.field ν u j) := by
  have sur (w p) (hp : p ∈ U.dom w) : Function.Surjective (M.L w p) :=
    (z.bijective _ (a w p hp)).2
  have k := z.bound ν r
  induction n generalizing u with
  | zero => exact a.basic k c (fun j => (h j).basic)
  | succ n ih =>
    have d := ih (u:=u) fun j => (h j).down
    obtain ⟨v,e⟩ := solve_variation g c h d sur
    have dv (l : Fin m) := ih (u:=v l) fun j =>
      (variation_good c h d l j).congr (e l j).symm
    have w := a.second k c (u:=u) (b:=v) (fun j => (h j).second)
      (fun j => (d j).values) (fun l j => (dv l j).values) e
    exact fun j => Good.step (d j).basic (w j) (fun l => dv l j)

theorem Inside.inverse (a : M.Inside U S) (z : A.Solvable S) (c : M.Coefficients U)
    (g : M.Glue) (r : ν ∈ Ioo (0:ℝ) 2) (h : ∀ j, Mixed U A.R (M.load ν u j)) (j) :
    Mixed U A.R (M.field ν u j) :=
  fun n => a.gain z c g r (fun j => h j n) j

omit shape in
theorem Inside.exists_linear (a : M.Inside U S) (z : A.Solvable S) :
    ∃ B : Ω → Param m → V →ₗ[ℝ] V, ∀ w p, p ∈ U.dom w → ∀ f v, M.L w p v = f ↔ v = B w p f := by
  classical
  have e (w p) : ∃ B : V →ₗ[ℝ] V, p ∈ U.dom w → ∀ f v, M.L w p v = f ↔ v = B f := by
    by_cases hp : p ∈ U.dom w
    · let d := LinearEquiv.ofBijective (M.L w p) (z.bijective _ (a w p hp))
      exact ⟨d.symm.toLinearMap,fun _ f v => d.toEquiv.eq_symm_apply.symm⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose B eq using e
  exact ⟨B,eq⟩

/-- The same inverse works for every exponent, every relative derivative
order, and every transverse interior norm. -/
theorem Inside.solve (a : M.Inside U S) (z : A.Solvable S)
    (c : M.SmoothMetric U) (g : M.Glue) :
    ∃ B : Ω → Param m → V →ₗ[ℝ] V,
      (∀ w p, p ∈ U.dom w → ∀ f v, M.L w p v = f ↔ v = B w p f) ∧
      ∀ ν ∈ Ioo (0:ℝ) 2, ∀ f : Ω → Param m → V,
        (∀ j, Mixed U A.R (M.field (ν+2) f j)) →
        ∀ j, Mixed U A.R (M.field ν (fun w p => B w p (f w p)) j) := by
  obtain ⟨B,e⟩ := a.exists_linear z
  refine ⟨B,e,?_⟩
  intro ν hν f h
  apply a.inverse z c.coefficients g hν
  intro j
  refine (h j).congr ?_
  rintro ⟨t,i⟩ x _
  change M.W (ν+2) t.w i (f t.w t.p) x j =
    M.W (ν+2) t.w i (M.L t.w t.p (B t.w t.p (f t.w t.p))) x j
  rw [(e _ _ t.mem _ _).mpr rfl]

end Marking
end Ricci5.Kummer.AxialGauge
