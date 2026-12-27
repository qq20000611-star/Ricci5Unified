import Ricci5.KummerMarkedSites
import Ricci5.KummerWeightedMaximum
import Ricci5.KummerShellWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact marked masses in the three coordinate systems. Both the center and
the covector may vary. In the neck the cutoff parameter need not converge. -/
noncomputable section
open Set Filter Function Topology
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric HodgeAffine FibreWeight Annular

def capDensity (δ : ℝ) (z w : C2) := HodgeOverlap.affineDualSquare 1 z w/(1+fibreSquare z)^(δ/2)

def coneDensity (δ t s : ℝ) (z w : C2) := normalizedConeDual t s z w/(t+(flatNorm z)^2)^(δ/2)

def torusDensity (δ a : ℝ) (t : Torus) (w : C2) := flatNorm w/(a^4+(base (quotientPoint t))^2)^(δ/2)

theorem cap_density_continuous (δ : ℝ) : Continuous (fun p : C2 × C2 => capDensity δ p.1 p.2) := by
  have hp (p : C2) : 0<1+fibreSquare p := add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg _)
  exact affine_energy_continuous.div
    ((continuous_const.add (EHMaximum.fibreSquare_smooth.continuous.comp continuous_fst)).rpow_const
      (fun z => Or.inl (hp _).ne')) (fun z => (Real.rpow_pos_of_pos (hp _) _).ne')

theorem cap_density_smul (δ : ℝ) (p : C2) (c : ℝ) (w : C2) : capDensity δ p (c • w)=c^2*capDensity δ p w := by
  let d:=(1+fibreSquare p)^(δ/2)
  calc
    _ = capDual (EHMaximum.Q 1 p) 1 p (c • w)/d := congrArg (· / d) (unit_dual p _).symm
    _ = c^2*(capDual (EHMaximum.Q 1 p) 1 p w/d) := by rw [capDual_smul,mul_div_assoc]
    _ = _ := congrArg (fun a => c^2*(a/d)) (unit_dual p w)

theorem cap_density_limit {z w : ℕ → C2} {p v : C2} (δ : ℝ) (hz : Tendsto z atTop (𝓝 p))
    (hw : Tendsto w atTop (𝓝 v)) : Tendsto (fun n => capDensity δ (z n) (w n)) atTop (𝓝 (capDensity δ p v)) := by
  have pair : Tendsto (fun n => (z n,w n)) atTop (𝓝 (p,v)) := hz.prodMk_nhds hw
  have H:=((cap_density_continuous δ).tendsto (p,v)).comp pair
  exact H

theorem cap_density_positive {δ : ℝ} {p w : C2} (hw : w≠0) : 0<capDensity δ p w := by
  unfold capDensity
  rw [←unit_dual]
  apply div_pos _ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg _)) _)
  by_contra! h
  have H := (cap_optimal (EHMaximum.Q_pos one_pos p) one_pos le_rfl p w).mpr h
  have e (v : C2) : covPair w v=0 := Complex.normSq_eq_zero.mp
    (le_antisymm (by simpa using H v) (Complex.normSq_nonneg _))
  exact hw (Prod.ext (by simpa [covPair] using e (1,0)) (by simpa [covPair] using e (0,1)))

theorem CapSite.mass_eq {P : BackgroundScale} {y b s z} (hy : CapSite P y b s z) (δ : ℝ) (u : OneForm) :
    capDensity δ z (capNormal P.a δ u b s z)=mass P δ u y := by
  obtain ⟨f,rfl,eqn,h⟩:=hy
  exact cap_mass P δ u b s z f eqn h

theorem ConeSite.mass_eq {P : BackgroundScale} {y b s r z} (hy : ConeSite y b s r z) (δ : ℝ) (u : OneForm) :
    coneDensity δ ((P.a/r)^4) (r^2/P.S) z (coneNormal r δ u b s z)=mass P δ u y := by
  obtain ⟨hr,hz,hl,f,rfl,eqn⟩:=hy
  have nz : lead s z≠0 := norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num) hl))
  have hlead : lead s (r • z)≠0 := by
    rw [show lead s (r • z)=r • lead s z by cases s <;> rfl]
    exact smul_ne_zero hr.ne' nz
  exact shell_mass P δ u b s hr z f eqn hlead (hz ▸ one_pos)

theorem FlatSite.mass_eq {P : BackgroundScale} {y t} (hy : FlatSite P y t) (δ : ℝ) (u : OneForm) :
    torusDensity δ P.a t (torusCoeffs u t)=mass P δ u y := by
  obtain ⟨ht,reg,ext⟩:=hy
  let f : windowDomain t:=⟨0,window_origin reg⟩
  have eqn : blowdown (windowParam t f)=quotientPoint t := by
    change quotientPoint (t+periods 0)=quotientPoint t
    rw [map_zero,add_zero]
  have e:=eq_of_regular_blowdown (eqn.symm ▸ reg) (eqn.trans ht)
  subst y
  have d:=dual_in_frame P ((ChartIndex.window t).atParam f) ext (u (windowParam t f))
  have rep:=representative_at u (.window t) f
  unfold torusDensity mass fourth
  rw [eqn]
  exact congrArg (fun a : ℝ => a/_) ((congrArg flatNorm rep).trans d.symm)

theorem cone_density_limit {δ : ℝ} {t s : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (ht' : ∀ n,0≤t n) (hs : ∀ n,0≤s n) {z w : ℕ → C2} {p v : C2}
    (hz : Tendsto z atTop (𝓝 p)) (unit : ∀ n,flatNorm (z n)=1) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => coneDensity δ (t n) (s n) (z n) (w n)) atTop (𝓝 (flatNorm v)) := by
  obtain ⟨hq,hd⟩:=profiles_converge ht ht' hs (b:=1) one_pos
  have up : flatNorm p=1 := tendsto_nhds_unique ((flatNorm_continuous.tendsto _).comp hz)
    (tendsto_const_nhds.congr fun n => (unit n).symm)
  have hp : 0<flatNorm p := up ▸ one_pos
  have pair : Continuous (fun x : C2 × C2 => Complex.normSq (covPair x.1 x.2)) := by unfold covPair; fun_prop
  have tr : Continuous transverse := by unfold transverse; fun_prop
  have u₁:=(pair.tendsto (v,transverse p)).comp (hw.prodMk_nhds ((tr.tendsto p).comp hz))
  have u₂:=(pair.tendsto (v,p)).comp (hw.prodMk_nhds hz)
  have den : Tendsto (fun n => (t n+1)^(δ/2)) atTop (𝓝 1) := by
    simpa using (ht.add_const 1).rpow_const (Or.inl (by norm_num)) (p:=δ/2)
  have H:=(((hq.inv₀ one_ne_zero).mul u₁).add (((hd.div hq one_ne_zero).inv₀ (by norm_num)).mul u₂)).div den one_ne_zero
  change Tendsto (fun n => (_ + _)/((t n+1)^(δ/2))) atTop _ at H
  rw [←flat_cone_dual hp v]
  simpa only [coneDensity,normalizedConeDual,coneDual,FibreWeight.diagonal,Pi.div_apply,unit,up,one_pow,mul_one,one_div,
    inv_one,one_mul,div_one,comp_apply] using H

theorem torus_density_limit {δ : ℝ} {a : ℕ → ℝ} {t : ℕ → Torus} {p : Torus} {w : ℕ → C2} {v : C2}
    (ha : Tendsto a atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 p)) (hp : p∉range halfPeriod)
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => torusDensity δ (a n) (t n) (w n)) atTop (𝓝 (torusDensity δ 0 p v)) := by
  have cq : Continuous quotientPoint := continuous_quotient_mk'
  have hb:=base_pos_regular (regular_of_not_half hp)
  have hn : (0:ℝ)^4+(base (quotientPoint p))^2≠0 := by positivity
  exact ((flatNorm_continuous.tendsto _).comp hw).div
    (((ha.pow 4).add ((((base_continuous.comp cq).tendsto _).comp ht).pow 2)).rpow_const (Or.inl hn))
    (Real.rpow_pos_of_pos (by positivity) _).ne'

end Ricci5.Kummer.Concentration
