import Ricci5.KummerAxialFamilyBounds

/-! # Lifted axial functions have only one nonzero coordinate derivative -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.AxialFamily

open Kummer Kummer.Terminal
open Kummer.AxisHeat (Ix E Y e slab Near Field)
open AtlasHeat
variable {p : Params} {T t M K r : ℝ} {z y : Y} {x : E} {U : Jet} {f : Fn}

def proj : E →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem proj_apply (x : E) : proj x = x 0 := rfl

theorem first_der {g : Fn} (d : Cut p T)
    (h : ∀ t ∈ p.I, ∀ u, HasDerivAt (fun y => f (t,y)) (g (t,u)) u) (z : Y) :
    SpatialAt (read p T f) z ∧ ∀ i : Ix, ds i (read p T f) z =
      if i = 0 then read p T g z else 0 := by
  have m : stamp p T z.1 ∈ p.I := inside d z
  have l := (h _ m (proj z.2)).hasFDerivAt.comp z.2 proj.hasFDerivAt
  refine ⟨l.differentiableAt,fun i => ?_⟩
  refine (DFunLike.congr_fun l.fderiv (e i)).trans ?_
  change (proj (e i)) • read p T g z = _
  by_cases k : i = 0 <;> simp [proj_apply,e,k,Ne.symm]

theorem spatial_smooth (d : Cut p T) (a : Terminal.Classical p U)
    (s : GlobalU p U M) (m : 0 ≤ M) (z : Y) :
    ContDiffAt ℝ 2 (slice (read p T (U .v)) z.1) z.2 := by
  let t := stamp p T z.1
  have n : t ∈ p.I := inside d z
  have g : ContDiff ℝ 2 (fun y => U .v (t,y)) := by
    apply (contDiff_succ_iff_deriv (n:=1)).mpr
    rw [show deriv (fun y => U .v (t,y)) = fun y => U .z (t,y) from
      funext fun y => (a.space t n y).deriv]
    refine ⟨fun y => (a.space t n y).differentiableAt,by simp,?_⟩
    apply (contDiff_succ_iff_deriv (n:=0)).mpr
    rw [show deriv (fun y => U .z (t,y)) = fun y => U .zz (t,y) from
      funext fun y => (a.second t n y).deriv]
    exact ⟨fun y => (a.second t n y).differentiableAt,by simp,
      contDiff_zero.mpr ((GlobalU.cont s m a .zz).comp_continuous
        (continuous_const.prodMk continuous_id) (fun _ => n))⟩
  exact (g.comp proj.contDiff).contDiffAt

end Ricci5.AxialFamily
