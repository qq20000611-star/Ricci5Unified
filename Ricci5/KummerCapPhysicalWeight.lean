import Ricci5.KummerCapPhysicalForce

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The zeroth-order weight and norm in the original varying metric,
including the exact power of the radius. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {ν r M : ℝ}
  {m : ℕ → Bool → R → Mat} {e : ℕ → ℝ}


def weighted (P : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip) (i : Bool)
    (m : R → Mat) (f : affineDomain) : ℝ :=
  (fourth P.a (chartParam b i f))^(ν/4) *
    Dilation.dualLength (m (coord f.val)) (original u b i (coord f.val))

def PointBound (P : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip)
    (m : Bool → R → Mat) (M : ℝ) : Prop :=
  ∀ i (f : affineDomain), weighted P ν u b i (m i) f ≤ M

theorem weighted_eq (Q : BackgroundScale) (ν : ℝ) (u : OneForm) (b : Tip) (i : Bool)
    (m : R → Mat) (f : affineDomain) (z : C2) (hf : CapHodgeScale.linear Q.a z = f.val) :
    weighted Q ν u b i m f = (1+fibreSquare z)^(ν/4) *
      Dilation.dualLength (rescale Q m (coord z)) (realCap Q (-ν) u b i (coord z)) := by
  have pos := add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg z)
  have pow : (Q.a^4:ℝ)^(ν/4)=Q.a^ν := by
    rw [← Real.rpow_natCast_mul Q.ha.le]
    congr 1
    push_cast
    ring
  rw [weighted,(lengths Q ν u b i m (coord z)).1,fourth_core b i f z hf.symm,
    Real.mul_rpow (pow_nonneg Q.ha.le _) pos.le,pow,← hf,coord_dilate]
  ring

theorem pair_decay {H : R → Mat} {v : R → R} {p : C2}
    (h : (1+fibreSquare p)^(ν/4) * Dilation.dualLength (H (coord p)) (v (coord p)) ≤ M) :
    Bochner.pair H v v (coord p) ≤ M^2 * (1+fibreSquare p)^((-ν)/2) := by
  have pos := add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg p)
  have len := (le_div_iff₀ (Real.rpow_pos_of_pos pos (ν/4))).mpr
    ((mul_comm _ _).le.trans h)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) len 2
  have pow : (1+fibreSquare p)^((-ν)/2) = ((1+fibreSquare p)^(ν/4))⁻¹^2 := by
    rw [← Real.rpow_neg pos.le,← Real.rpow_mul_natCast pos.le]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv,mul_pow] at hsq
  rw [pow]
  refine le_trans ?_ hsq
  rw [Bochner.pair,Bochner.contract_dot]
  by_cases h₀ : 0 ≤ v (coord p) ⬝ᵥ ((H (coord p))⁻¹ *ᵥ v (coord p))
  · exact (Real.sq_sqrt h₀).ge
  · exact (le_of_not_ge h₀).trans (sq_nonneg _)

end CapBlowup

end Ricci5.Kummer.Concentration
