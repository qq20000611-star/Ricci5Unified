import Ricci5.KummerBoltTraceSize
import Ricci5.KummerBoltTraceSigned

/-! # An ancient decaying tensor has no axial part and has zero trace -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BoltTrace

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.EHMaximum
open Kummer.Residual EguchiHanson
open CapLimit (Model tensor axes place)
open BoltFrame (encode)
open Spatial (standard)
open ProductAtlas (J Fibre live value)
open AxisHeat (E Field Y)
open BoltRate (span mass)
open CovariantScalar (lap)
variable {V : ALE.Spin} {U : Bool → J → Field} {A : J → Field}
    {p q₀ : C2} {d : Bool} {f : Quantity} {w x y : Tangent} {t u T M r : ℝ}

variable [FlatShape]

theorem comparison (h : BoltHeat.Subheat V t f) (g : 0 ≤ M)
    (b : ∀ r ≤ t, ∀ u i p, f r u i p ≤ M/span p)
    (z : ℝ) (d : Bool) (q : C2) : f t z d q ≤ 0 := by
  refine h.terminal ⟨M,fun r a u i p =>
    (b r a u i p).trans (div_le_self g (BoltRate.one p))⟩ ?_ z d q
  intro ε e
  refine ⟨(M/ε)^4,?_⟩
  intro r a u i p j
  apply (b r a u i p).trans
  rw [div_le_iff₀ (BoltRate.pos _),mul_comm,←div_le_iff₀ e]
  apply le_trans _ (le_max_right _ _)
  rw [Real.le_sqrt (div_nonneg g e.le) (radiusSq_nonneg p)]
  apply le_of_sq_le_sq _ (radiusSq_nonneg p)
  rw [radiusSq_square,←pow_mul]
  exact j

variable (k : Model V T M U)
include k

theorem traceless (a : t < T) (u : ℝ) (d : Bool) (p : C2) : tr V U t u d p = 0 := by
  have n : 0 ≤ 8000*M := mul_nonneg (by norm_num) k.pos.le
  have c := comparison (signed k a 1) n (fun _ h z i q => by
    rw [one_mul]; exact (le_abs_self _).trans (tr_bound k (h.trans_lt a) z i q)) u d p
  have b := comparison (signed k a (-1)) n (fun _ h z i q => by
    rw [neg_one_mul]; exact (neg_le_abs _).trans (tr_bound k (h.trans_lt a) z i q)) u d p
  linarith

theorem row_zero (a : t < T) (u : ℝ) (d : Bool) (p : C2) :
    tensor (U d) t (chart u p) axis = 0 :=
  CovariantScalar.zero (regular k.band (chart u p)).metric
    (comparison (sq_heat k a) (sq_nonneg (1600*M))
      (fun _ h => sq_bound k (h.trans_lt a)) u d p)

end Ricci5.BoltTrace
