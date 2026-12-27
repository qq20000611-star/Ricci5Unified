import Ricci5.KummerExteriorCover

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Periodicity, inversion symmetry and the rough equation descend to
the regular part of the torus. The equation is tested in every translated
chart, not just in one fundamental cell. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.FlatHodge
open Hopf FlatCone LocalMetric LocalMetric.ShiftedSlice ChartCompactness
namespace Exterior

def upstairs (u : ℕ → Torus → Source) (n : ℕ) (x : Source) := u n (wrap x)
def down (v : Source → Source) (t : Torus) := v (rep t)
variable {u : ℕ → Torus → Source} {g : ℕ → Source → Mat} {c : ℝ}
  {v : Source → Source}

theorem down_limit (h : FlatRoughLimit domain c g (upstairs u) v)
    {t : Torus} (ht : t∈regularPart) :
    Tendsto (fun n => u n t) atTop (𝓝 (down v t)) := by
  simpa only [upstairs,wrap_rep,down] using! h.value (rep t) (rep_mem ht)

theorem down_eq (h : FlatRoughLimit domain c g (upstairs u) v)
    {x : Source} (hx : x∈domain) : down v (wrap x) = v x :=
  tendsto_nhds_unique (down_limit h hx) (h.value x hx)

theorem down_odd (h : FlatRoughLimit domain c g (upstairs u) v)
    (odd : ∀ n t, t∈regularPart → u n (-t)= -u n t) {t : Torus} (ht : t∈regularPart) :
    down v (-t) = -down v t := by
  have neg : -t ∈ regularPart := regular_neg ht
  exact tendsto_nhds_unique (down_limit h neg) ((down_limit h ht).neg.congr fun n => (odd n t ht).symm)

theorem translate_germ (h : FlatRoughLimit domain c g (upstairs u) v)
    {t : Torus} {x : Source} (hx : t+wrap x∈regularPart) :
    translatedOne (down v) t =ᶠ[𝓝 x] fun y => v (rep t + y) := by
  have cont : Continuous (fun y => rep t + y) := continuous_const.add continuous_id
  filter_upwards [cont.continuousAt.preimage_mem_nhds (domain_open.mem_nhds (translate_mem hx))] with y hy
  have e := down_eq h (x:=rep t + y) hy
  rwa [wrap_add,wrap_rep] at e

theorem down_regular (h : FlatRoughLimit domain c g (upstairs u) v)
    {t : Torus} {x : Source} (hx : t+wrap x∈regularPart) (j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => translatedOne (down v) t y j) x := by
  have e := (translate_germ h hx).mono fun _ he => congrFun he j
  have d : ContDiffAt ℝ 2 (fun y => rep t + y) x := contDiffAt_const.add contDiffAt_id
  exact ((h.reg _ (translate_mem hx) j).comp x d).congr_of_eventuallyEq e

theorem rough_germ {w w' : Source → Source} {x : Source} (hc : 0<c)
    (h : w =ᶠ[𝓝 x] w') (j : Fin 4) :
    roughOne (flatMetric c) w x j = roughOne (flatMetric c) w' x j := by
  rw [rough_flat hc,rough_flat hc]
  congr 1
  exact Finset.sum_congr rfl fun k _ => (SpatialJet.second k k).eval_congr
    (h.mono fun _ he => congrFun he j)

theorem down_equation (h : FlatRoughLimit domain c g (upstairs u) v) (hc : 0<c)
    {t : Torus} {x : Source} (hx : t+wrap x∈regularPart) (j : Fin 4) :
    roughOne (flatMetric c) (translatedOne (down v) t) x j = 0 := by
  rw [rough_germ hc (translate_germ h hx)]
  have eq := Dilation.rough (rep t) 1 (flatMetric c) v 1 x j
  have form : Dilation.form (rep t) 1 v 1 = fun y => v (rep t + y) := by
    funext y k
    simp [Dilation.form,Dilation.coord]
  rw [form, Dilation.coord,one_smul,h.eqn _ (translate_mem hx),mul_zero] at eq
  exact eq

end Exterior
end Ricci5.Kummer.FlatHodge
