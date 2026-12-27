import Ricci5.KummerCoreArithmetic
import Ricci5.KummerMarkedMass
import Ricci5.KummerMarkedDirections
import Ricci5.KummerConeWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A global weighted bound supplies the point bounds needed for compactness
on both complete cap charts, both punctured cone charts and the regular torus. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric HodgeAffine FibreWeight Annular

theorem cap_point_bound {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) (z : C2) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ‖capNormal (P n).a δ (u n) b s z‖≤R := by
  apply bounded_covectors (w:=fun n => capNormal (P n).a δ (u n) b s z) (q:=fun _ => capDensity δ z) (Q:=capDensity δ z) (M:=M)
    (fun _ => cap_density_smul δ z) (fun _ => cap_density_positive)
    (fun _ _ _ _ he => cap_density_limit δ (z:=fun _ => z) tendsto_const_nhds he)
  have small : Tendsto (fun n => ((P n).a^2/(P n).S)*radiusSq z) atTop (𝓝 0) := by simpa using sep.mul_const (radiusSq z)
  filter_upwards [cap_eventually_in_domain ha z,small.eventually_lt_const one_pos] with n h hs
  rw [div_mul_eq_mul_div] at hs
  let f : affineDomain:=⟨_,h⟩
  have e : (P n).a^2*radiusSq z<(P n).S := by simpa using (div_lt_iff₀ (P n).hS).mp hs
  exact (cap_mass (P n) δ (u n) b s z f rfl e).le.trans (hb n _)

theorem cone_point_bound {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (rp : ∀ n,0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) (z : C2) (hl : lead s z≠0) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ‖coneNormal (r n) δ (u n) b s z‖≤R := by
  let t n:=((P n).a/r n)^4
  let k n:=(r n)^2/(P n).S
  have ht : Tendsto t atTop (𝓝 0) := by simpa [t] using ha.pow 4
  have tn n : 0≤t n := by dsimp [t]; positivity
  have kn n : 0≤k n := div_nonneg (sq_nonneg _) (P n).hS.le
  have hz : 0<flatNorm z := by
    apply flatNorm_positive
    rintro rfl
    cases s <;> exact hl rfl
  let D:=(flatNorm z)^2
  have dp : 0<D := sq_pos_of_pos hz
  let Q (v : C2):=flatNorm v/D^(δ/2)
  have hom n (c : ℝ) w : coneDensity δ (t n) (k n) z (c • w)=c^2*coneDensity δ (t n) (k n) z w := by
    simp only [coneDensity,normalizedConeDual,coneDual_smul,mul_div_assoc]
  apply bounded_covectors (w:=fun n => coneNormal (r n) δ (u n) b s z) (q:=fun n => coneDensity δ (t n) (k n) z) (Q:=Q) (M:=M) hom (fun v h => div_pos (flatNorm_positive h) (Real.rpow_pos_of_pos dp _))
  · intro φ hφ v e he
    have num:=dual_profile_limit (t:=t ∘ φ) (s:=k ∘ φ) (ht.comp hφ) (fun n => tn (φ n)) (fun n => kn (φ n)) hz he
    have den : Tendsto (fun n => t (φ n)+D) atTop (𝓝 D) := by simpa using (ht.comp hφ).add_const D
    exact num.div (den.rpow_const (Or.inl dp.ne')) (Real.rpow_pos_of_pos dp _).ne'
  · have size : Tendsto (fun n => (r n)^2*flatNorm z) atTop (𝓝 0) := by simpa using (hr.pow 2).mul_const (flatNorm z)
    filter_upwards [size.eventually_lt_const core_sq_pos] with n hn
    obtain ⟨f,hf,_⟩:=kummer_energy (P n) b s (rp n) hl hn
    have hl' : lead s (r n • z)≠0 := by
      rw [show lead s (r n • z)=r n • lead s z by cases s <;> rfl]
      exact smul_ne_zero (rp n).ne' hl
    exact (shell_mass (P n) δ (u n) b s (rp n) z f hf.symm hl' hz).le.trans (hb n _)

theorem torus_point_bound {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (hS : Tendsto (fun n => (P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (p : Torus) (hp : p∉range halfPeriod) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ‖torusCoeffs (u n) p‖≤R := by
  have bp:=base_pos_regular (regular_of_not_half hp)
  have hom n (c : ℝ) w : torusDensity δ (P n).a p (c • w)=c^2*torusDensity δ (P n).a p w := by
    simp only [torusDensity,flatNorm_scale,mul_div_assoc]
  apply bounded_covectors (Q:=torusDensity δ 0 p) (M:=M) hom
    (fun v h => div_pos (flatNorm_positive h) (Real.rpow_pos_of_pos (by positivity) _))
    (fun φ hφ v e he => torus_density_limit (ha.comp hφ) tendsto_const_nhds hp he)
  let f : windowDomain p:=⟨0,window_origin (regular_of_not_half hp)⟩
  let y:=windowParam p f
  have eqn : blowdown y=quotientPoint p := by change quotientPoint (p+periods 0)=_; rw [map_zero,add_zero]
  filter_upwards [eventually_exterior hS (eqn.symm ▸ regular_of_not_half hp)] with n hn
  exact (FlatSite.mass_eq (P:=P n) (y:=y) (t:=p) ⟨eqn.symm,regular_of_not_half hp,hn⟩ δ (u n)).le.trans (hb n y)

end Ricci5.Kummer.Concentration
