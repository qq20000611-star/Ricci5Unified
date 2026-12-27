import Ricci5.KummerWeightedInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Coordinates and weights of a rescaled annular lift. The chart contraction
cancels the factor two in the second real coordinate and covector coefficient. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder

theorem shell_location (z : C2) (x : E) : location z x=z+complexCoordinates x := by
  apply congrArg (z+·)
  let a (i j : I) : ℂ := (x i : ℂ)+Complex.I*(x j : ℂ)
  change (1*a 0 1,0*a 0 1+(1/2:ℂ)*(a 2 3+a 2 3))=(Hopf.first x,Hopf.second x)
  apply Prod.ext <;> apply Complex.ext <;> simp [a,Hopf.first,Hopf.second,Complex.mul_re,Complex.mul_im] <;> ring

theorem shell_components (r δ : ℝ) (b : Tip) (s : Bool) (z : C2) (u : OneForm) (x : E) (j : I) :
    shellReal r δ b s z u j x=coneComponent (coneNormal r δ u b s (z+complexCoordinates x)) j := by
  rw [←shell_location]
  let v := coneNormal r δ u b s (location z x)
  fin_cases j
  · change (1*v.1+0*v.2 : ℂ).re=v.1.re; simp
  · change -(1*v.1+0*v.2 : ℂ).im= -v.1.im; simp
  · change ((1/2:ℂ)*v.2).re+((1/2:ℂ)*v.2).re=v.2.re; simp [Complex.mul_re]; ring
  · change -(((1/2:ℂ)*v.2).im+((1/2:ℂ)*v.2).im)= -v.2.im; simp [Complex.mul_im]; ring

theorem coneNormal_eval {r : ℝ} (hr : 0<r) (δ : ℝ) (u : OneForm) (b : Tip) (s : Bool) (z : C2) :
    coneNormal r δ u b s z=r^(-δ) • inLift u b s (r • z) := by
  rw [coneNormal,dilation,multiplier_eq hr,smul_smul]
  congr 1
  calc
    r^(-(1+δ))*r=r^(-(1+δ))*r^(1:ℝ) := by rw [Real.rpow_one]
    _ = r^(-δ) := by rw [←Real.rpow_add hr]; congr 1; ring

theorem coneNormal_rescale {c r : ℝ} (hc : 0<c) (hr : 0<r) (δ : ℝ)
    (u : OneForm) (b : Tip) (s : Bool) (z : C2) :
    coneNormal (c*r) δ u b s z=c^(-δ) • coneNormal r δ u b s (c • z) := by
  rw [coneNormal_eval (mul_pos hc hr),coneNormal_eval hr,Real.mul_rpow hc.le hr.le,smul_smul,smul_smul,mul_comm r c]

theorem shell_coefficient_tendsto_zero {P : ℕ → BackgroundScale} {r : ℕ → ℝ}
    (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    {z : C2} (hz : z∈centers) (k j i : I) :
    Tendsto (fun n => coefficients (P n).a (P n).S (r n) z k j i 0) atTop (𝓝 0) := by
  obtain ⟨t,h,M,ht,hh,_,_,est⟩ := shell_coefficients
  have lim : Tendsto (fun n => ((P n).a/r n)^4) atTop (𝓝 0) := by simpa using ha.pow 4
  apply squeeze_zero_norm' _ (by simpa using lim.mul_const M)
  filter_upwards [lim.eventually_lt_const ht] with n hn
  exact ((est (hp n) (P n).hS hn.le (α:=1) one_pos le_rfl hh le_rfl z hz k j i).1 0 (mem_closedBall_self hh.le))

end Ricci5.Kummer.Concentration
