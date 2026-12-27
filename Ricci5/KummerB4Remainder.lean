import Ricci5.KummerB4Scalar
import Ricci5.KummerB4Nonlinear

/-! # The nonlinear remainder as a homogeneous expression with bounded coefficients -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]

abbrev Coeff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Jet V × Sharp V × Form V × Sharp V × ℝ

variable (a : Frame V ι) (g : Jet V) (b : Sharp V) (M : Form V) (r : Sharp V)
    (k : ℝ) (h : Jet V) (x y : V)

def spatialError :=
  k * (principal a (hess (christ b g.d) (dc b g) h) (-r.comp (h.val.comp b)) x y +
    quadratic a (grad (christ b g.d) h) M r x y)

def higher (D : Coeff V) (v : Jet V) :=
  spatialError a D.1 D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2 v x y

theorem spatialError_smul (s : ℝ) :
    spatialError a g b M r k (s • h) x y = s^2 * spatialError a g b M r k h x y := by
  have e : -r.comp ((s • h).val.comp b) = s • (-r.comp (h.val.comp b)) := by
    ext; simp [Jet.smul_val]
  rw [spatialError,spatialError,hess_scale,grad_scale,e,principal_scale,quadratic_scale]
  ring

theorem spatialError_eq (m : g.Metric b) (s : h.Sym) (n : (g+h).Metric r) :
    k * modified a g b (g+h) r x y = k * (2 * ricci a g b x y) -
      k * lich a g b h x y + spatialError a g b (g+h).val r k h x y := by
  rw [Expansion.comparison m s n,spatialError]
  ring

end Ricci5.Kummer.Residual
