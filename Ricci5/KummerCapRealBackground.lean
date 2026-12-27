import Ricci5.KummerCapPhysicalChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The real matrix of the Kummer background rescales exactly to
the uncut Eguchi–Hanson matrix on the inner region. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup

def background (P : BackgroundScale) (x : R) : Mat := fun i j =>
  realPair (metricFrame P.a P.S (coord.symm x)) (coord.symm (ax i)) (coord.symm (ax j))

private theorem polar (H : HermitianCoframe) (u v : C2) :
    H.square (u+v) = H.square u + H.square v + 2 * realPair H u v := by
  have sq (w : C2) : H.square w = realPair H w w := by
    rw [realPair,HermitianCoframe.diagonal,Complex.ofReal_re]
  rw [sq,sq u,sq v,real_add,real_symm H (u+v) u,real_symm H (u+v) v,real_add,real_add,
    real_symm H v u]
  ring

theorem core_pair (P : BackgroundScale) {p : C2} (h : P.a^2 * radiusSq p < P.S) (u v : C2) :
    realPair (metricFrame P.a P.S (CapHodgeScale.linear P.a p))
      (CapHodgeScale.linear P.a u) (CapHodgeScale.linear P.a v) =
      P.a^2 * realPair (frame 1 p) u v := by
  let L := CapHodgeScale.linear P.a
  let G := metricFrame P.a P.S (L p)
  have e (w : C2) : G.square (L w) = P.a^2 * (frame 1 p).square w := by
    have eq := CapScale.core_energy P.ha P.hS h w
    rw [CapScale.dilate_derivative] at eq
    exact eq
  have q := e (u+v)
  rw [map_add,polar,e u,e v,polar (frame 1 p)] at q
  change realPair G (L u) (L v) = _
  linarith

theorem scale_axis (a : ℝ) (j : Fin 4) :
    CapHodgeScale.linear a (coord.symm (ax j)) = stretch a j • coord.symm (ax j) := by
  rw [← symm_dilate,← map_smul]
  congr 1
  funext k
  by_cases h : k=j
  · subst k; simp [ax,point]
  · simp [ax,point,h]

theorem background_eq (P : BackgroundScale) {x : R}
    (h : P.a^2 * radiusSq (coord.symm x) < P.S) :
    rescale P (background P) x = gram 1 x := by
  ext i j
  have e := core_pair P h (coord.symm (ax i)) (coord.symm (ax j))
  rw [scale_axis,scale_axis,real_mul,real_symm,real_mul,real_symm] at e
  simp only [background,rescale,metric,congruence,Matrix.of_apply,symm_dilate,EHMaximum.RealChart.gram]
  have ha := P.ha
  field_simp
  linarith

theorem background_germ (P : BackgroundScale) {x : R}
    (h : P.a^2 * radiusSq (coord.symm x) < P.S) :
    rescale P (background P) =ᶠ[𝓝 x] gram 1 := by
  have op : IsOpen {y : R | P.a^2 * radiusSq (coord.symm y) < P.S} :=
    isOpen_lt (continuous_const.mul (radiusSq_continuous.comp coord.symm.continuous)) continuous_const
  filter_upwards [op.mem_nhds h] with y hy
  exact background_eq P hy

theorem background_eventually {P : ℕ → BackgroundScale} {x : ℕ → R} {p : R}
    (hS : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 p)) :
    ∀ᶠ n in atTop, rescale (P n) (background (P n)) =ᶠ[𝓝 (x n)] gram 1 := by
  have lim := hS.mul (((radiusSq_continuous.comp coord.symm.continuous).tendsto _).comp hx)
  rw [zero_mul] at lim
  filter_upwards [lim.eventually_lt_const one_pos] with n hn
  apply background_germ
  change (P n).a^2 / (P n).S * radiusSq (coord.symm (x n)) < 1 at hn
  rwa [div_mul_eq_mul_div,div_lt_one (P n).hS] at hn

end CapBlowup

end Ricci5.Kummer.Concentration
