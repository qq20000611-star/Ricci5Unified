import Ricci5.KummerB2Volume

/-! # Every positive parameter derivative of the fibre mass is O(a^(117/32)) -/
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

theorem diff_div (f : Param m → ℝ) (b : ℝ) (l) (p) :
    diff l (fun q => f q / b) p = diff l f p / b := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    rw [diff_cons,diff_cons,funext ih,partial_div]

namespace Volumes
variable {r : Radii a M.s} (B : M.Volumes U r Y)

omit [Nonempty Y] in
theorem first (h : M.SmoothMetric U) (l w p) (hp : p ∈ U.dom w) (i) :
    qd B.Vq l w p i = total B.μ (qd (M.jac B.site) l) w p := by
  let _ := B.finite
  exact B.data.diff_total (B.jac_full h) w p hp [l]

theorem rate (h : M.Inputs U a) (i) :
    Full U (fun w p j => qd B.Vq i w p j / energy a w) := by
  let _ := B.finite
  have d := (B.full h.metric).derivative i
  refine Full.of_bounds (fun w p hp j => (d.smooth w p hp j).div_const _) ?_
  intro l
  have g := B.jac_full h.metric
  obtain ⟨C,c,k⟩ := B.annuli h.metric
  obtain ⟨K,z,e⟩ := ((h.density_decay r i).parameters l).val
  have lo : 0 ≤ exponent := by norm_num [exponent]
  have hi : exponent < 4 := by norm_num [exponent]
  have gp := budget_pos r.upos (sub_pos.mpr hi)
  refine ⟨C*K*geometricBudget r.upper (4-exponent),by positivity,?_⟩
  intro w p hp j
  let f := qp (qd (M.jac B.site) i) l
  have J (y : Y) : |f w p y| ≤ K * energy a w / (M.s w (B.site w y))^exponent := by
    have e' := e w p hp (B.site w y)
    simp only [qp,diff_div] at e'
    change |f w p y / power a M.s exponent w (B.site w y)| ≤ K at e'
    rw [abs_div,abs_of_pos (r.pow_pos ..),div_le_iff₀ (r.pow_pos ..),
      power,Real.div_rpow (r.pos _).le (r.spos _ _).le,← mul_div_assoc] at e'
    exact e'
  have hI := (k w p hp).integral lo hi (mul_nonneg z (r.epos w).le) J
  have E : diff l (fun q => qd B.Vq i w q j) p = total B.μ f w p :=
    ((diff_germ (f:=fun q => qd B.Vq i w q j) (g:=total B.μ (qd (M.jac B.site) i) w)
      (eventually_of_mem ((U.opens _).mem_nhds hp)
        (fun q hq => B.first h.metric i w q hq j)) l).self_of_nhds).trans
          ((B.data.derivative g i).diff_total (g.derivative i) w p hp l)
  change |diff l (fun q => qd B.Vq i w q j / energy a w) p| ≤ _
  rw [diff_div,E,abs_div,abs_of_pos (r.epos w),div_le_iff₀ (r.epos w)]
  exact hI.trans_eq (by ring)

end Volumes
end Marking
end Ricci5.Kummer.AxialGauge
