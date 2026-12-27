import Ricci5.EguchiHansonRoughLine

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Covariant second derivatives in the two pairs of constant affine
directions. For a Kähler base the two base-connection corrections in
each complex line cancel. The operator below uses the actual affine
frame weights for the uncut Eguchi-Hanson metric. -/
noncomputable section
open Set Function Filter Topology Metric
namespace Ricci5.Kummer.EHMaximum.Rough
open CanonicalForm CapMetric

abbrev Field := Fin 4 → C2 → ℝ
abbrev Potential := C2 → C2 → Fin 4 → Fin 4 → ℝ

def energy (u : Field) (p : C2) := ∑ j, u j p * u j p

def sectionLine (u : Field) (p v : C2) : Curve := fun j t => u j (p+t • v)

def connectionLine (A : Potential) (p v : C2) : Coeff :=
  fun j k t => A (p+t • v) v j k

structure Regular (A : Potential) (u : Field) : Prop where
  smooth : ∀ j, ContDiff ℝ 2 (u j)
  diff : ∀ v i j, Differentiable ℝ (fun p => A p v i j)
  skew : ∀ p v i j, A p v i j= -A p v j i

def second (A : Potential) (u : Field) (p v : C2) (i : Fin 4) :=
  let B := connectionLine A p v
  along B (along B (sectionLine u p v)) i 0

def complexSecond (A : Potential) (u : Field) (p v : C2) (i : Fin 4) :=
  second A u p v i + second A u p (Complex.I • v) i

def affineLap (a : ℝ) (A : Potential) (u : Field) (p : C2) (i : Fin 4) :=
  (CapMetric.weight p.1)^2/Q a p * complexSecond A u p (horizontal p) i +
    (4*Q a p)/(CapMetric.weight p.1)^2 * complexSecond A u p alongFibre i

variable {A : Potential} {u : Field}

theorem Regular.energy_smooth (h : Regular A u) :
    ContDiff ℝ 2 (energy u) := by
  exact ContDiff.sum (s:=Finset.univ) fun j _ => (h.smooth j).mul (h.smooth j)

theorem Regular.line_lower (h : Regular A u) (p v : C2) :
    2*(∑ i, second A u p v i * u i p) ≤
      deriv (deriv fun t : ℝ => energy u (p+t • v)) 0 := by
  have k : ContDiff ℝ 2 (fun t : ℝ => p+t • v) := by fun_prop
  have s : Skew (connectionLine A p v) := fun i j t => h.skew _ _ i j
  have d (i j) : Differentiable ℝ (connectionLine A p v i j) :=
    (h.diff v i j).comp (k.differentiable (by norm_num))
  have c (i) : ContDiff ℝ 2 (sectionLine u p v i) := (h.smooth i).comp k
  change _ ≤ deriv (deriv (pair (sectionLine u p v) (sectionLine u p v))) 0
  apply le_trans _ (second_lower s d c)
  apply le_of_eq
  congr 1
  unfold pair
  apply Finset.sum_congr rfl
  intro i _
  change _ = second A u p v i * u i (p+(0:ℝ) • v)
  rw [zero_smul,add_zero]

theorem Regular.complex_lower (h : Regular A u) (p v : C2) :
    2*(∑ i, complexSecond A u p v i * u i p) ≤ 4*lineLevi (energy u) p v := by
  simp only [complexSecond,add_mul,Finset.sum_add_distrib,lineLevi]
  linarith only [h.line_lower p v,h.line_lower p (Complex.I • v)]

theorem Regular.bochner (h : Regular A u) {a : ℝ} (ha : 0<a) (p : C2) :
    2*(∑ i, affineLap a A u p i * u i p) ≤ lap a (energy u) p := by
  have h₁ := mul_le_mul_of_nonneg_left (h.complex_lower p (horizontal p))
    (div_nonneg (sq_nonneg (CapMetric.weight p.1)) (Q_pos ha p).le)
  have h₂ := mul_le_mul_of_nonneg_left (h.complex_lower p alongFibre)
    (div_nonneg (mul_pos (by norm_num : (0:ℝ)<4) (Q_pos ha p)).le (sq_nonneg (CapMetric.weight p.1)))
  simp only [affineLap,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,lap]
  linarith only [h₁,h₂]

end Ricci5.Kummer.EHMaximum.Rough
