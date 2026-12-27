import Ricci5.KummerA3Contact

/-! # Classical fields on a stopped product and scalar comparison -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open scoped RealInnerProductSpace
namespace Core
variable {N : Type*}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
namespace Atlas
variable {b : Atlas N W E}
variable [MetricSpace N] {J : Set ℝ} {g : ℝ × ℝ × N → W}

def strip (N : Type*) (J : Set ℝ) : Set (ℝ × ℝ × N) :=
  J ×ˢ (univ ×ˢ univ)

omit [MetricSpace N] in
theorem site {t : ℝ} (ht : t ∈ J) (z : ℝ) (x : N) : (t,z,x) ∈ strip N J :=
  ⟨ht,mem_univ _,mem_univ _⟩

/-- The time derivative at the evaluation face is one-sided. -/
structure Caloric (b : Atlas N W E) (J : Set ℝ) (g : ℝ × ℝ × N → W) : Prop where
  continuous : ContinuousOn g (strip N J)
  time : ∀ t ∈ J, ∀ z x,
    HasDerivWithinAt (fun r => b.u (g (r,z,x))) (b.dt (g (t,z,x))) J t
  axial : ∀ t ∈ J, ∀ (z : ℝ) x,
    HasDerivAt (fun y => b.u (g (t,y,x))) (b.dz (g (t,z,x))) z
  twice : ∀ t ∈ J, ∀ (z : ℝ) x,
    HasDerivAt (fun y => b.dz (g (t,y,x))) (b.dzz (g (t,z,x))) z
  normal : ∀ t ∈ J, ∀ z, b.Regular (fun x => g (t,z,x))
  pde : ∀ t ∈ J, ∀ z x, b.heat x (g (t,z,x)) = 0

theorem Caloric.cont {t : ℝ} (q : b.Caloric J g) (ht : t ∈ J) (z : ℝ)
    (A : W →L[ℝ] E) : Continuous (fun x => A (g (t,z,x))) :=
  A.continuous.comp (q.continuous.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun x => site ht z x))

open CapHeat

theorem Caloric.subsolution {s T : ℝ} (q : b.Caloric (Icc s 0) g) (hT : T < 0)
    (init : ∀ z x, b.u (g (s,z,x)) = 0)
    (bd : ∃ K, ∀ t ∈ Icc s 0, ∀ z x, ‖b.u (g (t,z,x))‖^2 ≤ K)
    (small : ∀ ε > (0:ℝ), ∃ K : Set N, IsCompact K ∧
      ∀ t ∈ Icc s 0, ∀ z x, x ∉ K → ‖b.u (g (t,z,x))‖^2 ≤ ε) :
    Nonempty (CoreSubsolution (fun t z x => ‖b.u (g (t,z,x))‖^2) s T b.c (2*b.B)) := by
  have inJ : Icc s T ⊆ Icc s 0 := Icc_subset_Icc_right hT.le
  have incl : Ioc s T ⊆ Icc s 0 := Ioc_subset_Icc_self.trans inJ
  refine ⟨{ ft := fun t z x => 2 * ⟪b.u (g (t,z,x)),b.dt (g (t,z,x))⟫
            fz := fun t z x => 2 * ⟪b.u (g (t,z,x)),b.dz (g (t,z,x))⟫
            fzz := fun t z x => 2 * (⟪b.u (g (t,z,x)),b.dzz (g (t,z,x))⟫ +
              ⟪b.dz (g (t,z,x)),b.dz (g (t,z,x))⟫)
            cont := ?_, initial := ?_, bound := ?_, decay := ?_
            time := ?_, first := ?_, second := ?_, pde := ?_ }⟩
  · exact ((b.u.continuous.comp_continuousOn
      (q.continuous.mono (fun _ h => ⟨inJ h.1,h.2⟩))).norm).pow 2
  · simp [init]
  · obtain ⟨K,hK⟩ := bd
    exact ⟨K,fun t ht => hK t (inJ ht)⟩
  · intro ε he
    obtain ⟨K,hk,H⟩ := small ε he
    exact ⟨K,hk,fun t ht => H t (inJ ht)⟩
  · exact fun t ht z x => ((q.time t (incl ht) z x).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_lt hT))).norm_sq
  · exact fun t ht z x => (q.axial t (incl ht) z x).norm_sq
  · exact fun t ht z x => ((q.axial t (incl ht) z x).inner ℝ
      (q.twice t (incl ht) z x)).const_mul 2
  · exact fun t ht z x h => (q.normal t (incl ht) z).inequality h (q.pde t (incl ht) z x)

theorem Caloric.finite {s : ℝ} (q : b.Caloric (Icc s 0) g) (hs : s ≤ 0)
    (init : ∀ z x, b.u (g (s,z,x)) = 0)
    (bd : ∃ K, ∀ t ∈ Icc s 0, ∀ z x, ‖b.u (g (t,z,x))‖^2 ≤ K)
    (small : ∀ ε > (0:ℝ), ∃ K : Set N, IsCompact K ∧
      ∀ t ∈ Icc s 0, ∀ z x, x ∉ K → ‖b.u (g (t,z,x))‖^2 ≤ ε)
    (z : ℝ) (x : N) : b.u (g (0,z,x)) = 0 := by
  rcases hs.eq_or_lt with rfl | h
  · exact init z x
  have lim := (q.time 0 ⟨hs,le_rfl⟩ z x).continuousWithinAt.tendsto.mono_left
    (nhdsWithin_mono _ (show Ico s 0 ⊆ Icc s 0 from Ico_subset_Icc_self))
  have : NeBot (𝓝[Ico s 0] 0) := by
    rw [nhdsWithin_Ico_eq_nhdsLT h]
    infer_instance
  suffices ‖b.u (g (0,z,x))‖^2 ≤ 0 by simpa using this
  apply le_of_tendsto (lim.norm.pow 2)
  filter_upwards [self_mem_nhdsWithin] with T ht
  obtain ⟨sub⟩ := q.subsolution ht.2 init bd small
  exact finite_core_maximum b.positive.le ht.1 (mul_nonneg (by norm_num) b.nonneg) sub z x

end Atlas
end Core
end Ricci5.Kummer.MovingCap
