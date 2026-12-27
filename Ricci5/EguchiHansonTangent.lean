import Ricci5.EguchiHansonAngular

/-! Differentiating the odd barrier at the reflecting plane gives an
estimate in tangent directions independent of the size of the cap. -/
noncomputable section
open Filter Topology Set
namespace Ricci5.Kummer.FlatCone.Exterior
open Hopf

theorem EndData.tangent {f : Source → ℝ} {C : ℝ} (h : EndData f C) {n : Source}
    (hn : mass n=1) {x : Source} (hx : 1<mass x) (ortho : normal n x=0) :
    |fderiv ℝ f x n|≤2*C*mass x^(-2:ℝ) := by
  let y := fun t : ℝ => x+t • n
  let g := fun t => f (y t)-f (mirror n (y t))
  have origin : y 0=x := by simp [y]
  have fixed := mirror_fixed ortho
  have gz : g 0=0 := by simp [g,origin,fixed]
  have dy : HasDerivAt y n 0 := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const n).const_add x)
  have dx := ((h.smooth x hx.le).differentiableAt (by norm_num)).hasFDerivAt
  have d1 : HasDerivAt (fun t => f (y t)) (fderiv ℝ f x n) 0 := by
    have e : HasFDerivAt f (fderiv ℝ f x) (y 0) := by rwa [origin]
    exact e.comp_hasDerivAt 0 dy
  have d2 : HasDerivAt (fun t => f (mirror n (y t))) (-fderiv ℝ f x n) 0 := by
    have e : HasFDerivAt f (fderiv ℝ f x) ((mirror n ∘ y) 0) := by rwa [Function.comp_apply,origin,fixed]
    have v := e.comp_hasDerivAt 0 ((mirror n).hasFDerivAt.comp_hasDerivAt 0 dy)
    rw [mirror_normal hn,map_neg] at v
    exact v
  have dg : HasDerivAt g (2*fderiv ℝ f x n) 0 := by rw [two_mul,←sub_neg_eq_add]; exact d1.sub d2
  have my : Tendsto (fun t => mass (y t)) (𝓝[>] (0:ℝ)) (𝓝 (mass x)) := by
    have lim : Tendsto y (𝓝[>] 0) (𝓝 x) := by
      simpa only [origin] using dy.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    exact (continuous_mass.tendsto x).comp lim
  have est : |2*fderiv ℝ f x n|≤2*(2*C)*mass x^(-2:ℝ) := by
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp dg).2.abs
      ((my.rpow_const (Or.inl (by linarith : mass x≠0))).const_mul _)
    filter_upwards [self_mem_nhdsWithin,my.eventually (lt_mem_nhds hx)] with t ht hy
    have ht' : 0<t := ht
    have et : normal n (y t)=t := by simp [y,ortho,hn]
    have ho := h.odd hn (y t) (le_of_lt hy) (by rw [et]; exact ht'.le)
    rw [et] at ho
    rw [slope_def_field,gz,sub_zero,sub_zero,abs_div,abs_of_pos ht',div_le_iff₀ ht']
    exact ho.trans_eq (by ring)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at est
  linarith

end Ricci5.Kummer.FlatCone.Exterior
