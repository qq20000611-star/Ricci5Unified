import Ricci5.KummerB4GaugeBound

/-! # Freezing an exact or tapered slice for the inner heat operator -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Collar
variable {z : Collar I X}
variable {D e w : I → ℝ}
namespace Geometry
variable (h : z.Geometry d m D e w)
include h
theorem gauge_small : H d (e+w) z.gauge := h.axisGauge.add' h.gauge

theorem freeze {j : Points I → Jet X} {b : Points I → Sharp X} {C : I → ℝ}
    (ortho : ∀ i, (z.family.g i).Orthogonal (z.family.k i))
    (fj : ∀ i, (j i).Metric (b i)) (fk : ∀ i, 0 < z.family.k i)
    (ej : ∃ c : ℝ, 0 < c ∧ ∀ i, Elliptic c (block (z.family.k i) (j i).val))
    (compare : Nearby d C (fun i => (z.family.g i).leaf) j) :
    Nearby d (z.l+C+(e+w)) z.actual (fun i => Base.frozen (j i) (b i) (z.family.k i)) := by
  have f := h.scaled.against_product h.ratio ortho
  have g := (compare.pair (Nearby.refl h.scaled.lapse compare.dist.nonneg)).map
    (P:=fun q => q.1.product q.2) (by fun_prop)
  have s : Nearby d (z.l+C+(e+w)) (z.family.stretched z.l)
      (fun i => (j i).product (z.family.k i)) := by
    refine (f.mono ?_).chain (g.mono ?_)
    · intro i
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (compare.dist.nonneg i))
        (h.gauge_small.nonneg i)
    · intro i
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (h.ratio.nonneg i))
        (h.gauge_small.nonneg i)
  have s₁ (i : I) : (z.l*m) i ≤ (z.l+C+(e+w)) i :=
    (mul_le_of_le_one_right (h.ratio.nonneg _) (h.scaled.decay _)).trans
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (compare.dist.nonneg i))
        (h.gauge_small.nonneg i))
  have v := (Nearby.toZero h.gauge_small
    (C:=1+1) (fun i => add_le_add (h.speed.le i) (h.small.le i))).mono
    (u:=z.l+C+(e+w)) (fun i => le_add_of_nonneg_left (add_nonneg (h.ratio.nonneg i) (compare.dist.nonneg i)))
  have dj (i : Points I) := ((fj i).product _ (fk i)).dualAt
  obtain ⟨c,hc,he⟩ := ej
  have inv := s.right.fst.elliptic dj hc he
  exact h.scaled.compare h.ratio s₁ s v h.inv inv
    (fun i => (h.valid i).metric.dualAt) dj
end Geometry

end Collar

end Ricci5.Kummer.Residual
