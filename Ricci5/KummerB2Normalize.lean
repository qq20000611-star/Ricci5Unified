import Ricci5.KummerB2VolumeRate

/-! # A common volume in real dimension four -/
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
variable {a : Ω → ℝ}

open MeasureTheory
open Projection (annulus)
variable {Y : Type*} [MeasurableSpace Y] [Nonempty Y]

structure Scalar (U : Region Ω m) (a : Ω → ℝ) (c : Ω → Param m → ℝ) : Prop where
  full : Full U (fun w p (_ : Unit) => c w p)
  lower : Lower U (fun w p (_ : Unit) => c w p)
  decay : ∀ i, Full U (fun w p (_ : Unit) => D (c w) i p / energy a w)

namespace Volumes
variable {r : Radii a M.s} (B : M.Volumes U r Y)
  {V₀ : ℝ}

/-- Multiplying the metric by this scalar multiplies the density by
its square. -/
def factor (B : M.Volumes U r Y) (V₀ : ℝ) (w : Ω) (p : Param m) :=
  Real.sqrt V₀ * B.vol w p ^ (-(1/2):ℝ)

omit [Nonempty Y] in
theorem factor_pos (v : 0 < V₀) (w p) (hp : p ∈ U.dom w) :
    0 < B.factor V₀ w p :=
  mul_pos (Real.sqrt_pos.mpr v) (Real.rpow_pos_of_pos (B.pos w p hp) _)

omit [Nonempty Y] in
theorem same (v : 0 < V₀) (w p) (hp : p ∈ U.dom w) :
    B.factor V₀ w p ^ 2 * B.vol w p = V₀ := by
  have t := B.pos w p hp
  rw [factor,mul_pow,Real.sq_sqrt v.le,Real.rpow_neg t.le,inv_pow,← Real.sqrt_eq_rpow,
    Real.sq_sqrt t.le,mul_assoc,inv_mul_cancel₀ t.ne',mul_one]

omit [Nonempty Y] in
theorem normalized (v : 0 < V₀) (w p) (hp : p ∈ U.dom w) :
    ∫ y, Real.sqrt ((B.factor V₀ w p • M.G w p (B.site w y) 0).det) ∂B.μ w = V₀ := by
  have d (y) : Real.sqrt ((B.factor V₀ w p • M.G w p (B.site w y) 0).det) =
      B.factor V₀ w p ^ 2 * M.jac B.site w p y := by
    rw [Matrix.det_smul,Fintype.card_fin,show B.factor V₀ w p ^ 4 = (B.factor V₀ w p ^ 2)^2 by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
    rfl
  simp_rw [d]
  rw [integral_const_mul]
  exact B.same v w p hp

theorem scalar (h : M.Inputs U a) (v : 0 < V₀) : Scalar U a (B.factor V₀) := by
  let j : Ω → Unit → ι := fun w _ => B.site w (Classical.arbitrary Y)
  have f : Full U (fun w p (_ : Unit) => B.vol w p) := (B.full h.metric).reindex j
  have e : Lower U (fun w p (_ : Unit) => B.vol w p) :=
    ⟨B.lower,B.low,fun w p hp _ => (B.mass _ _ hp).1⟩
  let t := (-(1/2):ℝ)
  refine ⟨(f.rpow e t).scale _,Lower.mul
    (f:=fun _ _ (_ : Unit) => Real.sqrt V₀) ⟨_,Real.sqrt_pos.mpr v,fun _ _ _ _ => le_rfl⟩
    (e.rpow f t),?_⟩
  intro i
  have k := (((f.rpow e (t-1)).scale t).mul ((B.rate h i).reindex j)).scale (Real.sqrt V₀)
  refine k.congr ?_
  intro w p hp u
  have a := ((f.smooth w p hp ()).differentiableAt (by simp))
  change DifferentiableAt ℝ (B.vol w) p at a
  change Real.sqrt V₀ * (t*B.vol w p ^ (t-1)*(D (B.vol w) i p / energy _ w)) =
    D (fun q => Real.sqrt V₀ * B.vol w q ^ t) i p / _
  rw [partial_scale ((a.hasFDerivAt.rpow_const (p:=t)
    (Or.inl (B.pos _ _ hp).ne')).differentiableAt),partial_rpow a (B.pos w p hp)]
  ring

end Volumes
end Marking
end Ricci5.Kummer.AxialGauge
