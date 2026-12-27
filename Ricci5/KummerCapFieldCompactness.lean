import Ricci5.KummerCoreArithmetic
import Ricci5.KummerCapLocalCoordinates
import Ricci5.KummerModelFieldLimits

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On the full Eguchi–Hanson cap the local equicontinuity needed for
extraction follows from a uniform Hölder seminorm of the rescaled Hodge
rows, smoothness on their physical domains, and the global weighted bound. -/
noncomputable section
open Set Filter Topology Metric Function
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight Schauder ChartCompactness

def CapRowControl (f : ℕ → C2 → C2) (α : ℝ) : Prop := ∀ p : C2, ∃ h J : ℝ, 0<h ∧ 0≤J ∧
  ∀ᶠ n in atTop, ∃ O : Set C2, IsOpen O ∧ (∀ x∈closedBall (0:E) h, CenteredCap.location p x∈O) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (f n) O ∧ ∀ k, HolderOn (CenteredCap.unitRows p (f n) k) (closedBall 0 h) α J

def PhysicalCapRows (P : ℕ → BackgroundScale) (δ α : ℝ) (u : ℕ → OneForm) (b : Tip) (s : Bool) : Prop :=
  ∀ p : C2, ∃ h J : ℝ, 0<h ∧ 0≤J ∧ ∀ᶠ n in atTop,
    (LocalPatch.core b s p).regularOn (P n) (u n) h ∧
      ∀ k, HolderOn ((LocalPatch.core b s p).rows (P n) δ (u n) k) (closedBall 0 h) α J

theorem PhysicalCapRows.normalized {P : ℕ → BackgroundScale} {δ α : ℝ} {u : ℕ → OneForm} {b s}
    (h : PhysicalCapRows P δ α u b s) : CapRowControl (fun n => capNormal (P n).a δ (u n) b s) α := by
  intro p
  obtain ⟨d,J,hd,hJ,ev⟩:=h p
  refine ⟨d,J,hd,hJ,?_⟩
  filter_upwards [ev] with n hn
  obtain ⟨⟨O,ho,inc,sm⟩,rows⟩:=hn
  let A:=(P n).a
  let v:=fun q => multiplier A δ • representative (u n) (.cap b s) q
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) v O := (contDiffOn_const (c:=multiplier A δ)).smul sm
  have eqn : CapHodgeScale.pull A v=capNormal A δ (u n) b s := by
    funext q
    exact (CapHodgeScale.linear A).map_smul _ _
  refine ⟨CapHodgeScale.linear A ⁻¹' O,ho.preimage (CapHodgeScale.linear A).continuous,inc,
    eqn ▸ CapHodgeScale.pull_smoothOn smooth A,?_⟩
  have scaled k x (hx : x∈closedBall 0 d) : CenteredCap.unitRows p (capNormal A δ (u n) b s) k x=
      (LocalPatch.core b s p).rows (P n) δ (u n) k x := by
    rw [←eqn]
    exact CenteredCap.physical_rows_scale (P n).ha k
      (((smooth _ (inc x hx)).contDiffAt (ho.mem_nhds (inc x hx))).differentiableAt (by simp))
  intro k x hx y hy
  rw [scaled k x hx,scaled k y hy]
  exact rows k x hx y hy

theorem cap_cube_bound {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (b : Tip) (s : Bool) (p : C2) :
    ∃ U : ℝ, 0≤U ∧ ∀ᶠ n in atTop, ∀ j x, x∈closedBall (0:E) 1 → |coreReal (P n) δ b s p (u n) j x|≤U := by
  have loc : Continuous (CenteredCap.location p) := CenteredCap.location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have cont:=radiusSq_continuous.comp loc
  obtain ⟨V,bound⟩:=(isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn cont.continuousOn
  have size : Tendsto (fun n => (P n).a^2*V) atTop (𝓝 0) := by simpa using (ha.pow 2).mul_const V
  have size' : Tendsto (fun n => ((P n).a^2/(P n).S)*V) atTop (𝓝 0) := by simpa using sep.mul_const V
  obtain ⟨l,k,_,hk,H⟩:=core_comparison ‖p‖ δ
  refine ⟨Real.sqrt (k*M),Real.sqrt_nonneg _,?_⟩
  filter_upwards [size.eventually_lt_const core_sq_pos,size'.eventually_lt_const one_pos] with n hn hs j x hx
  let q:=CenteredCap.location p x
  have upper : (P n).a^2*radiusSq q≤(P n).a^2*V := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bound x hx)) (sq_nonneg _)
  have inside : CapHodgeScale.linear (P n).a q∈affineDomain := by
    change radiusSq (CapScale.dilate (P n).a q)<_
    rw [CapScale.dilate_radius]
    exact upper.trans_lt hn
  rw [div_mul_eq_mul_div] at hs
  have pure : (P n).a^2*radiusSq q<(P n).S := upper.trans_lt (by simpa using (div_lt_iff₀ (P n).hS).mp hs)
  let f : affineDomain:=⟨_,inside⟩
  have cmp:=(H p (mem_closedBall_zero_iff.mpr (le_max_right _ _)) x hx (capNormal (P n).a δ (u n) b s q)).2
  change realSquare _≤k*(capDual (EHMaximum.Q 1 q) 1 q _/_) at cmp
  rw [unit_dual,cap_mass (P n) δ (u n) b s q f rfl pure] at cmp
  apply coordinate_bound (K:=k) (M:=M) _ j
  rw [coreReal_square]
  exact cmp.trans (mul_le_mul_of_nonneg_left (hb n _) hk.le)

theorem cap_local_derivatives {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (b : Tip) (s : Bool) (p : C2)
    (data : CapRowControl (fun n => capNormal (P n).a δ (u n) b s) α) :
    ∃ t A : ℝ, 0<t ∧ 0≤A ∧ ∀ᶠ n in atTop,
      let F:=coreReal (P n) δ b s p (u n)
      (∀ j x, x∈closedBall (0:E) (t/2) → DifferentiableAt ℝ (F j) x) ∧
      (∀ j i, ScaledBounds (chartGrad F j i) (closedBall 0 (t/2)) t α A) := by
  let f n:=capNormal (P n).a δ (u n) b s
  obtain ⟨U,hU,upper⟩:=cap_cube_bound ha sep hb b s p
  obtain ⟨d,J,hd,hJ,reg⟩:=data p
  obtain ⟨r,C,hr,hC,est⟩:=CenteredCap.compact_interior (K:={p}) isCompact_singleton hα hα'
  let t:=min r (min d 1)
  have ht : 0<t := lt_min hr (lt_min hd one_pos)
  have td : t≤d := (min_le_right _ _).trans (min_le_left _ _)
  have t₁ : t≤1 := (min_le_right _ _).trans (min_le_right _ _)
  let A:=C*(U+t^(1+α)*J)
  have hA : 0≤A := mul_nonneg hC.le (add_nonneg hU (mul_nonneg (Real.rpow_nonneg ht.le _) hJ))
  refine ⟨t,A,ht,hA,?_⟩
  filter_upwards [reg,upper] with n hn un
  obtain ⟨O,ho,inc,sm,rows⟩:=hn
  let F:=ComplexChart.realForm (CenteredCap.pullForm p (f n))
  have inc' (x : E) (hx : x∈closedBall 0 t) := inc x (closedBall_subset_closedBall td hx)
  have H:=est p (mem_singleton p) O (f n) ht (min_le_left _ _) hU hJ ho inc' sm
    (fun j x hx => un j x (closedBall_subset_closedBall t₁ hx))
    (fun k x hx y hy => rows k x (closedBall_subset_closedBall td hx) y (closedBall_subset_closedBall td hy))
  have loc : Continuous (CenteredCap.location p) := CenteredCap.location_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have df (j : I) (x : E) (hx : x∈closedBall 0 (t/2)) : DifferentiableAt ℝ (F j) x := by
    have mem:=inc' x (closedBall_subset_closedBall (half_le_self ht.le) hx)
    have S:=ComplexChart.realForm_smoothOn (CenteredCap.pullForm_smoothOn sm p) j
    exact ((S x mem).contDiffAt ((ho.preimage loc).mem_nhds mem)).differentiableAt (by simp)
  exact ⟨df,H⟩

theorem cap_equicontinuous {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ}
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1) (b : Tip) (s : Bool)
    (data : CapRowControl (fun n => capNormal (P n).a δ (u n) b s) α) :
    TailEquicontinuous (fun n => capNormal (P n).a δ (u n) b s) := by
  intro p ε he
  let f n:=capNormal (P n).a δ (u n) b s
  obtain ⟨t,A,ht,hA,est⟩:=cap_local_derivatives ha sep hb hα hα' b s p data
  let B:=4*(A/t)
  obtain ⟨η,hη,inv⟩:=Metric.continuous_iff.mp (recover_continuous p) 0 ε he
  have coord:= (centered_coordinates_continuous p).norm.continuousAt (x:=p)
  have near : ∀ᶠ y in 𝓝 p, ‖centeredCoordinates p y‖<t/2 ∧ B*‖centeredCoordinates p y‖<η :=
    (coord.eventually_lt continuousAt_const (by simpa [centered_coordinates_zero] using half_pos ht)).and
      ((continuousAt_const.mul coord).eventually_lt continuousAt_const (by simpa [centered_coordinates_zero] using hη))
  obtain ⟨d₀,h₀,fit⟩:=Metric.mem_nhds_iff.mp near
  refine ⟨d₀,h₀,?_⟩
  filter_upwards [est] with n hn y hy
  let F:=ComplexChart.realForm (CenteredCap.pullForm p (f n))
  obtain ⟨df,H⟩:=hn
  let x:=centeredCoordinates p y
  obtain ⟨small,smaller⟩:=fit (mem_ball.mpr hy)
  have bound:=cube_difference (f:=F) ht hA df H (x:=x) (mem_closedBall_zero_iff.mpr small.le)
  have out:=inv (fun j => F j x-F j 0) (by rw [dist_zero_right]; exact bound.trans_lt smaller)
  rw [recover_zero,dist_zero_right] at out
  change ‖recoverCovector p (fun j => ComplexChart.realForm (CenteredCap.pullForm p (f n)) j x-
    ComplexChart.realForm (CenteredCap.pullForm p (f n)) j 0)‖<ε at out
  rwa [recover_difference,locate_coordinates,←dist_eq_norm] at out

theorem cap_fields_of_rows {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {δ M α : ℝ} (b : Tip)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) (sep : Tendsto (fun n => (P n).a^2/(P n).S) atTop (𝓝 0))
    (hb : ∀ n, Bounded (P n) δ M (u n)) (hα : 0<α) (hα' : α<1)
    (data : ∀ s, PhysicalCapRows P δ α u b s) :
    ∃ (φ : ℕ → ℕ) (w : Bool → C2 → C2), StrictMono φ ∧
      (∀ s, ConvergesAround (fun n => capNormal (P (φ n)).a δ (u (φ n)) b s) (w s)) ∧ HodgeOverlap.Agree w ∧
      ∀ s z, HodgeOverlap.affineDualSquare 1 z (w s z)≤M*(1+fibreSquare z)^(δ/2) :=
  cap_fields b ha sep hb fun s => cap_equicontinuous ha sep hb hα hα' b s (data s).normalized

end Ricci5.Kummer.Concentration
