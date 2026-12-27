import Ricci5.KummerB4Inverse

/-! # The coordinate Christoffel, curvature and DeTurck derivatives on C² fields -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {g f : V → Form V} {b d : V → Sharp V} {p : V}

def lc (g : V → Form V) (b : V → Sharp V) (p : V) := christ (b p) (fderiv ℝ g p)
def gauge (a : Frame V ι) (f : V → Form V) (d : V → Sharp V)
    (g : V → Form V) (b : V → Sharp V) (p : V) :=
  a.trace (b p) (lc g b p - lc f d p)

structure Regular (g : V → Form V) (b : V → Sharp V) (p : V) : Prop where
  smooth : ContDiffAt ℝ 2 g p
  dual : ∀ᶠ q in 𝓝 p, DualAt (g q) (b q)
  sym : ∀ᶠ q in 𝓝 p, ∀ v w, g q v w = g q w v
  pos : ∀ x, x ≠ 0 → 0 < g p x x

namespace Regular
variable (m : Regular g b p)
include m
omit [FiniteDimensional ℝ V] in
theorem metric : (spatial g p).Metric (b p) :=
  ⟨spatial_sym m.smooth m.sym,m.pos,m.dual.self_of_nhds.2,m.dual.self_of_nhds.1⟩

theorem inverse (x : V) : HasDerivAt (fun t => b (ray p x t))
    (derivInv (b p) (fderiv ℝ g p x)) 0 := by
  simpa only [ray_zero] using! dual_deriv (b:=fun t => b (ray p x t))
    ((ray_tendsto p x).eventually m.dual) (line (m.smooth.differentiableAt (by norm_num)) x)

theorem connection (x y : V) : HasDerivAt (fun t => lc g b (ray p x t) y)
    (dc (b p) (spatial g p) x y) 0 := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ g) p := m.smooth.fderiv_right (by norm_num)
  have z : HasDerivAt (fun t => b (ray p x t)) (derivInv (b (ray p x 0)) (fderiv ℝ g p x)) 0 :=
    by simpa only [ray_zero] using m.inverse x
  have r := christ_deriv (p:=spatial g p) (x:=x) (b:=fun t => b (ray p x t))
    z (line (h.differentiableAt one_ne_zero) x) (by simp [spatial,Jet.d]) y
  simpa only [ray_zero] using! r

theorem vector (r : Regular f d p) (a : Frame V ι) (x : V) :
    HasDerivAt (fun t => gauge a f d g b (ray p x t))
      (vectorD a (spatial f p) (d p) (spatial g p) (b p) x) 0 := by
  have q i := ((m.connection x (a.e i)).sub (r.connection x (a.e i))).clm_apply
    (evald (m.inverse x) (a.l i))
  have z := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => q i)
  simp only [Pi.sub_apply,ray_zero,Finset.sum_add_distrib] at z
  simpa only [gauge,vectorD,Frame.trace,sub_apply] using! z

end Regular

def dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : V → E) (p x : V) :=
  deriv (fun r => u (ray p x r)) 0

def rawRicci (a : Frame V ι) (g : V → Form V) (b : V → Sharp V) (p y z : V) :=
  ∑ i, a.l i (dx (fun q => lc g b q y z) p (a.e i) -
    dx (fun q => lc g b q (a.e i) z) p y +
    lc g b p (a.e i) (lc g b p y z) - lc g b p y (lc g b p (a.e i) z))

theorem ricci_classical (m : Regular g b p) (a : Frame V ι) (y z : V) :
    rawRicci a g b p y z = ricci a (spatial g p) (b p) y z := by
  have eq (v w u : V) : dx (fun q => lc g b q w u) p v = dc (b p) (spatial g p) v w u :=
    (evald (m.connection v w) u).deriv
  simp only [rawRicci,eq,ricci,Frame.tr,riem,curve_apply]
  rfl

theorem modified_classical (r : Regular f d p) (m : Regular g b p) (a : Frame V ι) (x y : V) :
    modified a (spatial f p) (d p) (spatial g p) (b p) x y =
      2 * rawRicci a g b p x y - lie (spatial g p) (gauge a f d g b p)
        (dx (gauge a f d g b) p) x y := by
  have eq : dx (gauge a f d g b) p = vectorD a (spatial f p) (d p) (spatial g p) (b p) :=
    funext fun v => (m.vector r a v).deriv
  rw [eq,ricci_classical m]
  rfl

end Ricci5.Kummer.Residual
