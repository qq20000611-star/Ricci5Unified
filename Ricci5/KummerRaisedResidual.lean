import Ricci5.FibreBianchiLie
import Ricci5.FibreDualSmooth

/-! Raise the covector solving the rough equation using the given fibre
metric. The Bianchi error of the corrected tensor is exactly the negative
Ricci contraction, including on fibres that are not Ricci flat. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
open OrthogonalSlice (lieMetric fibreRicci)

variable {d : ℕ} {g T : CoordinateSpace d → CoordinateMatrix d}
  {q : CoordinateSpace d} {w v : CoordinateSpace d → CoordinateSpace d}

def raisedOne (g : CoordinateSpace d → CoordinateMatrix d)
    (w : CoordinateSpace d → CoordinateSpace d) : CoordinateSpace d → CoordinateSpace d :=
  fun x => (g x)⁻¹ *ᵥ w x

theorem raisedOne_c2 (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => w y i) q) (i : Fin d) :
    ContDiffAt ℝ 2 (fun y => raisedOne g w y i) q :=
  ContDiffAt.sum (s:=Finset.univ) fun k _ => (Bochner.inv_c2 h i k).mul (a k)

theorem lower_raisedOne (h : RegularAt g q) (w : CoordinateSpace d → CoordinateSpace d) :
    lowerField g (raisedOne g w) =ᶠ[𝓝 q] w := by
  filter_upwards [h.near] with y hy
  rw [lowerField, raisedOne, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy.at_point.det_pos.ne'), Matrix.one_mulVec]

theorem roughOne_germ (g : CoordinateSpace d → CoordinateMatrix d) (e : w =ᶠ[𝓝 q] v) :
    roughOne g w q = roughOne g v q := by
  have a : gradOne g w =ᶠ[𝓝 q] gradOne g v := by
    filter_upwards [eventually_eventually_nhds.mpr e] with y hy
    ext i j
    have b : (fun x => w x j) =ᶠ[𝓝 y] (fun x => v x j) :=
      hy.mono fun _ h => congrFun h j
    simp only [gradOne, partial_germ_eq b, connOne, hy.self_of_nhds]
  funext j
  simp only [roughOne, nablaTensor, partial_germ_eq (entry_germ a _ _), a.self_of_nhds]

theorem raised_residual (h : RegularAt g q)
    (a : ∀ i, ContDiffAt ℝ 2 (fun y => w y i) q)
    (r : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) q)
    (e : roughOne g w q = bianchi g T q) (j : Fin d) :
    bianchi g (T - (show CoordinateSpace d → CoordinateMatrix d from
      lieMetric g (raisedOne g w))) q j =
      -∑ i, fibreRicci g q i j * raisedOne g w q i := by
  have hw := raisedOne_c2 h a
  rw [bianchi_sub h r (lie_diff h hw), bianchi_lie h hw,
    roughOne_germ g (lower_raisedOne h w), e]
  ring

end Ricci5.LocalMetric.ShiftedSlice
