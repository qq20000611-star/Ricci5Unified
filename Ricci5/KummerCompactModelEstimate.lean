import Ricci5.KummerThreeLimits

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Joint subsequence selection in the weighted estimate. The same
subsequence has the prescribed limits and the local Hessian bounds.
This avoids requiring bounds on any other sequence of metrics. -/
noncomputable section
open Set Filter Topology Function Metric Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
namespace Physical
open FlatHodge hiding OneForm
open FlatCone.Blowup
open Schauder Schauder.SecondOrder Schauder.SecondOrder.Frame
variable {D : ℕ → Geometry} {ν α : ℝ} {u f : ℕ → OneForm} {p : R}

variable {family : Set Geometry} {e : ℕ → ℝ} {y : ℕ → Resolved}

theorem HessianModels.no_peaks (H : HessianModels family α)
    (ha : 0<α) (hb : α<1) (lo : 0<ν) (hi : ν<2) (mem : ∀ n, D n ∈ family)
    (shr : Shrinking D) (lim : Tendsto e atTop (𝓝 0)) (le : ∀ n, e n ≤ 1)
    (data : ∀ n, Problem (D n) ν α (u n) (f n) (e n))
    (bound : ∀ n, atWeight (D n) ν (u n) 1)
    (peak : ∀ n, 1/2 ≤ size (D n).scale ν (D n).energy (u n) (y n)) : False := by
  obtain ⟨φ,hm,c,d,C,L,M⟩ := H D mem shr
  have B := M.interior (u:=u ∘ φ) (f:=f ∘ φ) ha hb lo (shr.subseq hm) L
    (fun n => (data (φ n)).enlarge (le (φ n))) (fun n => bound (φ n))
  have N : Normalized (fun n => (D n).scale) ν (fun n => (D n).energy) u f 1 e :=
    ⟨lo,hi,shr.cap,shr.cut,shr.ratio,Eventually.of_forall bound,
      Eventually.of_forall (fun n => (data n).source),lim⟩
  refine no_persistent_peak (y:=y ∘ φ) (g:=fun n => (D (φ n)).cap)
    (m:=fun n => (D (φ n)).cone) (G:=fun n => (D (φ n)).flat)
    (ε:=1/2) (c:=c) (d:=d) (C:=C) (N.subseq hm) ?_ ?_ ?_ (by norm_num)
    (Eventually.of_forall fun n => peak (φ n))
  · exact ⟨L.cap_pos,fun n => (data (φ n)).equation.cap,L.cap,B.cap⟩
  · exact ⟨L.cone_pos,fun n => (data (φ n)).equation.cone,fun b ψ h r hr hr' ha =>
      ⟨L.cone b ψ h r hr hr' ha,B.cone b ψ h r hr hr' ha⟩⟩
  · exact ⟨L.flat_pos,fun n => (data (φ n)).equation.exterior,L.flat,B.flat⟩

theorem HessianModels.uniform (H : HessianModels family α)
    (ha : 0<α) (hb : α<1) (lo : 0<ν) (hi : ν<2) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) := by
  by_contra! bad
  let e (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have pos (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have le (n : ℕ) : e n ≤ 1 := div_le_self zero_le_one (by simp)
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A mem small v w F data high using fun n => bad (e n) (e n)⁻¹ (pos n) (inv_pos.mpr (pos n))
  have shr : Shrinking A := by
    refine ⟨squeeze_zero (fun n => (A n).scale.ha.le) (fun n => (small n).1.le) lim,
      squeeze_zero (fun n => (A n).scale.hS.le) (fun n => (small n).2.1.le) lim,?_⟩
    exact squeeze_zero (fun n => div_nonneg (sq_nonneg _) (A n).scale.hS.le)
      (fun n => (small n).2.2.le) lim
  have witness (n : ℕ) : ∃ u f : OneForm, Problem (A n) ν α u f (e n) ∧ atWeight (A n) ν u 1 ∧
      ∃ y, 1/2 ≤ size (A n).scale ν (A n).energy u y := by
    have h := high n
    unfold atWeight SizeBound at h
    push_neg at h
    obtain ⟨p,hp⟩ := h
    exact (data n).normalize (pos n) hp
  choose u f prob bound y peak using witness
  exact H.no_peaks (y:=y) ha hb lo hi mem shr lim le prob bound peak

theorem HessianModels.no_kernel (H : HessianModels family α)
    (ha : 0<α) (hb : α<1) (lo : 0<ν) (hi : ν<2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 := by
  obtain ⟨ε,C,he,_,estimate⟩ := H.uniform ha hb lo hi
  refine ⟨ε,he,?_⟩
  intro D mem small u eqn smooth bounded
  have source : atWeight D (ν+2) 0 0 := by
    intro p
    have zero := eqn.size_smul (ν:=ν+2) (le_refl 0) u p
    have eq : (0:ℝ) • u = 0 := by
      funext x
      apply ContinuousLinearMap.ext
      intro z
      exact zero_smul ℝ (u x z)
    rw [eq,zero_mul] at zero
    exact zero.le
  have h := estimate D mem small u 0 0 ⟨eqn,smooth,bounded,le_rfl,source,source_zero D.scale ν α⟩
  rw [mul_zero] at h
  exact eqn.eq_zero h

theorem CompactModels.uniform (H : CompactModels family)
    (ha : 0<α) (hb : α<1) (lo : 0<ν) (hi : ν<2) :
    ∃ ε C : ℝ, 0<ε ∧ 0<C ∧ ∀ D ∈ family, SmallScale D.scale ε →
      ∀ (u f : OneForm) (F : ℝ), Problem D ν α u f F → atWeight D ν u (C*F) :=
  (H.hessians hb.le).uniform ha hb lo hi

theorem CompactModels.no_kernel (H : CompactModels family)
    (lo : 0<ν) (hi : ν<2) :
    ∃ ε : ℝ, 0<ε ∧ ∀ D ∈ family, SmallScale D.scale ε → ∀ u : OneForm,
      Equations D u 0 → SmoothInCharts u → (∃ B, atWeight D ν u B) → u = 0 :=
  (H.hessians (by norm_num : (1/2:ℝ)≤1)).no_kernel (by norm_num) (by norm_num) lo hi

end Physical
end Ricci5.Kummer.Concentration
