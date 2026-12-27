import Ricci5.KummerBoltFrameCoordinates

/-! # Matching the two parameterizations across the O(−2) transition -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltFrame

open EguchiHanson LocalMetric EguchiHanson.AngularForms FrameJet Matrix
open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHBolt
open scoped ComplexConjugate
variable {a r s t w : ℝ} {x y z v : Space4} {p j : C2} {d : Bool} {i : Fin 4}

theorem phase_inv (t : ℝ) : (phase t)⁻¹ = phase (-t) := by
  simp [phase,Complex.exp_neg]

theorem phase_ne (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _

theorem den_pos (h : x ∈ chart a) (d : Bool) : 0 < den d x := by
  cases d
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.2.1,Real.pi_pos],by linarith [h.2.2]⟩
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h.2.1]) (by linarith [h.2.2,Real.pi_pos])

theorem first_ne (h : x ∈ chart a) : (point false x).1 ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (den_pos h _) (den_pos h _)).ne')
    (phase_ne _)

theorem switch (h : x ∈ chart a) :
    point true x = affineChange (point false x) := by
  have k : (den false x:ℂ) ≠ 0 := by exact_mod_cast (den_pos h false).ne'
  apply Prod.ext
  · change (↑(den false x/den true x):ℂ)*phase (- -x 2) =
      (↑(den true x/den false x)*phase (-x 2))⁻¹
    rw [mul_inv,phase_inv,← Complex.ofReal_inv,inv_div]
  · change (↑(x 0*den true x^2):ℂ) * phase (x 3 + -x 2) =
      ((↑(den true x/den false x):ℂ) * phase (-x 2))^2 *
        (↑(x 0*den false x^2) * phase (x 3+x 2))
    rw [show x 3 + -x 2 = -x 2 + -x 2 + (x 3+x 2) by ring,ALE.phase_plus,
      ALE.phase_plus (-x 2)]
    push_cast
    field_simp

end Ricci5.BoltFrame
