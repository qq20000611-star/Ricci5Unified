import Ricci5.EguchiHansonEndDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A derivative estimate along one semi-infinite ray suffices. -/
noncomputable section
open Filter Topology Set
namespace Ricci5.Kummer.FlatCone.Exterior

private theorem ray_upper {u v : ℝ → ℝ} {K : ℝ}
    (du : ∀ t, 1<t → HasDerivAt u (v t) t)
    (hu : Tendsto u atTop (𝓝 0))
    (dv : ∀ t, 1<t → -(K/(t^4))≤v t)
    {r : ℝ} (hr : 1<r) : u r≤K/3/r^3 := by
  let b := fun t : ℝ => K/3/t^3
  have db (t : ℝ) (ht : 1<t) : HasDerivAt b (-(K/t^4)) t := by
    have ht' : 0<t := by linarith
    have g : HasDerivAt (fun x : ℝ => x^3) (3*t^2) t := by
      simpa using! (hasDerivAt_id' t).pow 3
    convert (hasDerivAt_const t (K/3)).div g (by positivity) using 1
    field_simp
    <;> ring
  have diff (t : ℝ) (ht : t∈Ioi (1:ℝ)) :
      HasDerivAt (fun x => u x-b x) (v t- -(K/t^4)) t := (du t ht).sub (db t ht)
  have mono : MonotoneOn (fun x => u x-b x) (Ioi (1:ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (dv t (interior_subset ht)))
  have lim : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 3≠0))
  have e : u r-b r≤0-0 := by
    apply ge_of_tendsto (hu.sub lim)
    filter_upwards [eventually_ge_atTop r] with t ht using mono hr (hr.trans_le ht) ht
  change u r≤b r
  linarith

theorem ray_bound {u v : ℝ → ℝ} {K : ℝ}
    (du : ∀ t, 1<t → HasDerivAt u (v t) t)
    (hu : Tendsto u atTop (𝓝 0))
    (dv : ∀ t, 1<t → |v t|≤K/t^4)
    {r : ℝ} (hr : 1<r) : |u r|≤K/3/r^3 := by
  refine abs_le.mpr ⟨?_,ray_upper du hu (fun t ht => (abs_le.mp (dv t ht)).1) hr⟩
  have neg : Tendsto (fun t => -u t) atTop (𝓝 0) := by simpa using hu.neg
  have h := ray_upper (v:= fun t => -v t) (K:=K) (fun t ht => (du t ht).neg) neg
    (fun t ht => neg_le_neg (abs_le.mp (dv t ht)).2) hr
  exact neg_le.mp h

end Ricci5.Kummer.FlatCone.Exterior
