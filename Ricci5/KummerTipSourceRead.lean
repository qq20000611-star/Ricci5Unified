import Ricci5.KummerTipSourceFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Reading a linear combination of independently marked sources.
Each patch keeps precisely its own component, with the coefficient
of the chosen period direction. This also holds for higher jets. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open Schauder

variable {P : BackgroundScale} {p : Resolved → SchauderPatch} {ν α δ : ℝ}

theorem tip_source_jet_read {b : Tip → ℝ} {n : ℕ} {F : Tip → TestSource P ν α}
    (h : Tip → ℝ) (y : Resolved) (x : E)
    (read : ∀ t, (p y).read P (ν+2) (TestSource.toForm (F t)) x =
      tipSourceRows P p ν t n (b t) y x) :
    (p y).read P (ν+2) (TestSource.toForm (∑ t, h t • F t)) x =
      h (tipAt y) • bianchiJetRows P p ν n (b (tipAt y)) y x := by
  let L := ((LinearMap.proj x : (E → E) →ₗ[ℝ] E).comp
    (patchReadLinear P (p y) (ν+2))).comp (TestSource.toForm (P:=P) (ν:=ν) (α:=α))
  have row (t : Tip) : L (F t) = tipSourceRows P p ν t n (b t) y x := read t
  change L (∑ t, h t • F t) = _
  rw [map_sum, Finset.sum_eq_single (tipAt y)]
  · rw [map_smul, row, tipSourceRows, ite_eq_left rfl]
  · intro t _ ne
    rw [map_smul, row, tipSourceRows, ite_eq_right (Ne.symm ne), Pi.zero_apply, smul_zero]
  · simp

theorem tip_source_read {F : Tip → ℝ → TestSource P ν α}
    (read : ∀ t, ∀ c ∈ ball (1:ℝ) (1/2), ∀ y, ∀ x ∈ ball (p y).center δ,
      (p y).read P (ν+2) (TestSource.toForm (F t c)) x = tipSourceRows P p ν t 0 c y x)
    {b : Tip → ℝ} (hits : ∀ t, b t ∈ ball (1:ℝ) (1/2)) (h : Tip → ℝ)
    (y : Resolved) (x : E) (hx : x ∈ ball (p y).center δ) :
    (p y).read P (ν+2) (TestSource.toForm (∑ t, h t • F t (b t))) x =
      h (tipAt y) • bianchiRows P p ν (b (tipAt y)) y x :=
  tip_source_jet_read (F:=fun t => F t (b t)) (p:=p) (b:=b) (n:=0) h y x
    (fun t => read t _ (hits t) y x hx)

end Ricci5.Kummer.RealGeometry
