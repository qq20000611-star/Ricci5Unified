import Ricci5.KummerCoreArithmetic
import Ricci5.KummerConeShellCoordinates
import Ricci5.KummerInteriorJetLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On an annulus where a fixed lift is defined, geometric weighted bounds
and the physical Hölder bounds imply uniform interior first derivative bounds. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight HodgeAffine Annular Schauder ChartCompactness

def PhysicalShellRows (P : ℕ → BackgroundScale) (r : ℕ → ℝ) (δ α : ℝ) (u : ℕ → OneForm)
    (b : Tip) (s : Bool) (z : C2) : Prop :=
  ∃ h J : ℝ, 0<h ∧ 0≤J ∧ ∀ᶠ n in atTop,
    (LocalPatch.shell b s (r n) z).regularOn (P n) (u n) h ∧
    ∀ k, HolderOn ((LocalPatch.shell b s (r n) z).rows (P n) δ (u n) k) (closedBall 0 h) α J

def VanishingShellRows (P : ℕ → BackgroundScale) (r : ℕ → ℝ) (δ : ℝ) (u : ℕ → OneForm)
    (b : Tip) (s : Bool) (z : C2) : Prop :=
  ∀ k, Tendsto (fun n => (LocalPatch.shell b s (r n) z).rows (P n) δ (u n) k 0) atTop (𝓝 0)

theorem PhysicalShellRows.subseq {P r δ α u b s z} (H : PhysicalShellRows P r δ α u b s z)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : PhysicalShellRows (P ∘ φ) (r ∘ φ) δ α (u ∘ φ) b s z := by
  obtain ⟨d,J,hd,hJ,tail⟩ := H
  exact ⟨d,J,hd,hJ,hm.tendsto_atTop.eventually tail⟩

theorem VanishingShellRows.subseq {P r δ u b s z} (H : VanishingShellRows P r δ u b s z)
    {φ : ℕ → ℕ} (hm : StrictMono φ) : VanishingShellRows (P ∘ φ) (r ∘ φ) δ (u ∘ φ) b s z :=
  fun k => (H k).comp hm.tendsto_atTop

theorem shell_local_normalized (r δ : ℝ) (b : Tip) (s : Bool) (z : C2) (u : OneForm) :
    localForm r z (fun q => multiplier r δ • inLift u b s q)=shellReal r δ b s z u := by
  have eqn : dilation r (fun q => multiplier r δ • inLift u b s q)=coneNormal r δ u b s := by
    funext q; exact smul_comm r (multiplier r δ) _
  rw [localForm,eqn]; rfl

theorem shell_value_bound {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) {z : C2} (hz : z∈centers) (hl : lead s z≠0) :
    ∃ d U : ℝ, 0<d ∧ 0≤U ∧ (∀ x∈closedBall (0:E) d, lead s (location z x)≠0) ∧
      ∀ᶠ n in atTop, ∀ j x, x∈closedBall (0:E) d → |shellReal (r n) δ b s z (u n) j x|≤U := by
  obtain ⟨v,vp,_,domain⟩ := center_cubes
  obtain ⟨τ,l,K,hτ,_,hK,cmp⟩ := shell_comparison δ
  have loc : Continuous (location z) := location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have ld : Continuous (lead s) := by cases s <;> first | exact continuous_fst | exact continuous_snd
  have near : {x : E | lead s (location z x)≠0}∈𝓝 0 :=
    (isOpen_ne_fun (ld.comp loc) continuous_const).mem_nhds (by simpa [location_zero] using hl)
  obtain ⟨d,dp,fit⟩ := Metric.mem_nhds_iff.mp near
  let e := min v (d/2)
  have ep : 0<e := lt_min vp (half_pos dp)
  have valid (x) (hx : x∈closedBall (0:E) e) : lead s (location z x)≠0 :=
    fit (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self dp)) hx)
  refine ⟨e,Real.sqrt (K*M),ep,Real.sqrt_nonneg _,valid,?_⟩
  have small : Tendsto (fun n => ((P n).a/r n)^4) atTop (𝓝 0) := by simpa using ha.pow 4
  have size : Tendsto (fun n => (r n)^2*4) atTop (𝓝 0) := by simpa using (hr.pow 2).mul_const (4:ℝ)
  filter_upwards [small.eventually_lt_const hτ,size.eventually_lt_const
    core_sq_pos] with n hn hn' j x hx
  let q := location z x
  have mid := domain z hz x (closedBall_subset_closedBall (min_le_left _ _) hx)
  have lq := valid x hx
  have pos : 0<flatNorm q := lt_trans (by norm_num) mid.1
  have far : (r n)^2*flatNorm q<coreRadius^2 :=
    (mul_le_mul_of_nonneg_left mid.2.le (sq_nonneg _)).trans_lt hn'
  obtain ⟨f,hf,_⟩ := kummer_energy (P n) b s (hp n) lq far
  have nz : lead s (r n • q)≠0 := by
    have eqn : lead s (r n • q)=r n • lead s q := by cases s <;> rfl
    rw [eqn]; exact smul_ne_zero (hp n).ne' lq
  have bounds := cmp (((P n).a/r n)^4) ⟨by positivity,hn.le⟩ ((r n)^2/(P n).S)
    (div_nonneg (sq_nonneg _) (P n).hS.le) q mid.1.le mid.2.le (coneNormal (r n) δ (u n) b s q)
  dsimp only at bounds
  have bound := bounds.2
  rw [shell_mass (P n) δ (u n) b s (hp n) q f hf.symm nz pos] at bound
  apply coordinate_bound (u:=shellReal (r n) δ b s z (u n)) (x:=x) (j:=j)
  rw [shellReal_square]
  exact bound.trans (mul_le_mul_of_nonneg_left (hb n _) hK.le)

theorem shell_derivative_bounds {P : ℕ → BackgroundScale} {r : ℕ → ℝ} {u : ℕ → OneForm} {δ M α : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ n, 0<r n) (ha : Tendsto (fun n => (P n).a/r n) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) {z : C2} (hz : z∈centers) (hl : lead s z≠0)
    (hα : 0<α) (hα' : α<1) (data : PhysicalShellRows P r δ α u b s z) :
    ∃ h A : ℝ, 0<h ∧ 0≤A ∧ (∀ x∈closedBall (0:E) h, lead s (location z x)≠0) ∧
      ∀ᶠ n in atTop, (∀ j x, x∈closedBall (0:E) (h/2) → DifferentiableAt ℝ (shellReal (r n) δ b s z (u n) j) x) ∧
        ∀ j i, ScaledBounds (chartGrad (shellReal (r n) δ b s z (u n)) j i) (closedBall 0 (h/2)) h α A := by
  obtain ⟨d,U,dp,hU,valid,values⟩ := shell_value_bound hr hp ha hb b s hz hl
  obtain ⟨e,J,ep,hJ,reg⟩ := data
  obtain ⟨τ,h₀,C,hτ,hh₀,hC,_,est⟩ := relative_interior hα hα'
  let h := min d (min e h₀)
  have hh : 0<h := lt_min dp (lt_min ep hh₀)
  have hd : h≤d := min_le_left _ _
  have he : h≤e := (min_le_right _ _).trans (min_le_left _ _)
  have hfit : h≤h₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h,C*(U+h^(1+α)*J),hh,mul_nonneg hC.le (add_nonneg hU (mul_nonneg (Real.rpow_nonneg hh.le _) hJ)),
    fun x hx => valid x (closedBall_subset_closedBall hd hx),?_⟩
  have small : Tendsto (fun n => ((P n).a/r n)^4) atTop (𝓝 0) := by simpa using ha.pow 4
  filter_upwards [values,reg,small.eventually_lt_const hτ] with n val H hn
  obtain ⟨⟨O,ho,inside,sm⟩,rows⟩ := H
  let w := fun q => multiplier (r n) δ • inLift (u n) b s q
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) w O := (contDiffOn_const (c:=multiplier (r n) δ)).smul sm
  have eqn : localForm (r n) z w=shellReal (r n) δ b s z (u n) := shell_local_normalized _ _ _ _ _ _
  have inc (x) (hx : x∈closedBall (0:E) h) := inside x (closedBall_subset_closedBall he hx)
  have smulRows (k : I) : HolderOn (physicalRows (P n).a (P n).S (r n) z w k) (closedBall 0 h) α (J/(r n)^2) := by
    intro x hx y hy
    have H := rows k x (closedBall_subset_closedBall he hx) y (closedBall_subset_closedBall he hy)
    change |(r n)^2*physicalRows _ _ _ _ w k x-(r n)^2*physicalRows _ _ _ _ w k y|≤_ at H
    rw [←mul_sub,abs_mul,abs_of_pos (sq_pos_of_pos (hp n))] at H
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos (hp n))).mpr (by simpa [mul_comm] using H)
  have bound := est (hp n) (P n).hS hn.le z hz O w hh hfit hU (div_nonneg hJ (sq_nonneg _)) ho inc hw
    (fun j x hx => eqn ▸ val j x (closedBall_subset_closedBall hd hx)) smulRows
  rw [eqn,show (r n)^2*(J/(r n)^2)=J by field_simp [(hp n).ne']] at bound
  refine ⟨?_,bound⟩
  intro j x hx
  rw [←eqn]
  have hxO := inc x (closedBall_subset_closedBall (half_le_self hh.le) hx)
  have loc : Continuous (location z) := location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have op : IsOpen ((fun y : E => r n • location z y) ⁻¹' O) := ho.preimage ((continuous_const (y:=r n)).smul loc)
  exact ((localForm_smoothOn hw (r n) z j x hxO).contDiffAt (op.mem_nhds hxO)).differentiableAt (by simp)

end Ricci5.Kummer.Concentration
