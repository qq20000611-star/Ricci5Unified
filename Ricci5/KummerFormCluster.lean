import Ricci5.KummerBackgroundFredholm

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Pointwise compactness on a fixed cutoff background. A single
ultrafilter takes limits simultaneously over all points and all tangent
vectors. The resulting section has the original weighted bound. -/
noncomputable section
open Set Filter Topology Metric
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight
namespace Physical.CutMetric

private theorem scalar_cluster (L : Ultrafilter ℕ) {f : ℕ → ℂ} {B : ℝ}
    (h : ∀ n, Complex.normSq (f n) ≤ B) :
    ∃ z : ℂ, Tendsto f (L : Filter ℕ) (𝓝 z) := by
  have mem : closedBall (0:ℂ) (Real.sqrt B) ∈ L.map f := by
    apply Ultrafilter.mem_map.mpr
    apply Filter.Eventually.of_forall
    intro n
    apply mem_closedBall_zero_iff.mpr
    rw [← Real.sqrt_sq (norm_nonneg (f n)),← Complex.normSq_eq_norm_sq]
    exact Real.sqrt_le_sqrt (h n)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' (L.map f) mem
  exact ⟨z,hz⟩

private theorem linear_cluster {u : ℕ → OneForm} {l : Filter ℕ} [l.NeBot]
    {y : Resolved} {v : SurfaceTangent y → ℂ}
    (hv : ∀ w, Tendsto (fun n => u n y w) l (𝓝 (v w))) :
    ∃ a : SurfaceTangent y →L[ℂ] ℂ, ∀ w, Tendsto (fun n => u n y w) l (𝓝 (a w)) := by
  let A : SurfaceTangent y →ₗ[ℂ] ℂ := {
    toFun := v
    map_add' w z := tendsto_nhds_unique (hv (w+z))
      (((hv w).add (hv z)).congr fun n => (map_add (u n y) w z).symm)
    map_smul' c w := tendsto_nhds_unique (hv (c • w))
      (((hv w).const_smul c).congr fun n => (map_smul (u n y) c w).symm) }
  let : FiniteDimensional ℂ (SurfaceTangent y) := inferInstanceAs (FiniteDimensional ℂ C2)
  exact ⟨A.toContinuousLinearMap,hv⟩

theorem form_cluster {P : BackgroundScale} {ν M : ℝ} {u : ℕ → OneForm}
    (h : ∀ n, atWeight (geometry P) ν (u n) M) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (v : OneForm), l ≤ atTop ∧
      (∀ (y : Resolved) (w : SurfaceTangent y),
        Tendsto (fun n => u n y w) l (𝓝 (v y w))) ∧ atWeight (geometry P) ν v M := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  let y₀ := Classical.choice (inferInstance : Nonempty Resolved)
  have mpos : 0 ≤ M := (size_nonneg (geometry P) ν (u 0) y₀).trans (h 0 y₀)
  let B (y : Resolved) := M^2 * (fourth P.a y)^((-ν)/2)
  have pos (y : Resolved) : 0 ≤ B y :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (fourth_pos P.ha y).le _)
  have bound (y : Resolved) (w : SurfaceTangent y) (n : ℕ) :
      Complex.normSq (u n y w) ≤ B y * P.energy y w :=
    (dual_test P y (u n y) (pos y)).mp
      ((bounded_iff P (-ν) (M^2) (u n)).mp ((weight_iff P ν (u n) mpos).mp (h n)) y) w
  have converge (y : Resolved) : ∃ a : SurfaceTangent y →L[ℂ] ℂ,
      ∀ w, Tendsto (fun n => u n y w) (L : Filter ℕ) (𝓝 (a w)) := by
    choose v hv using fun w => scalar_cluster L (f:=fun n => u n y w) (bound y w)
    exact linear_cluster (u:=u) (y:=y) (v:=v) hv
  choose v hv using converge
  refine ⟨L,inferInstance,v,Ultrafilter.of_le _,hv,?_⟩
  apply (weight_iff P ν v mpos).mpr
  apply (bounded_iff P (-ν) (M^2) v).mpr
  intro y
  apply (dual_test P y (v y) (pos y)).mpr
  intro w
  exact le_of_tendsto ((normSq_smooth.continuous.tendsto _).comp (hv y w))
    (Eventually.of_forall (bound y w))

end Physical.CutMetric
end Ricci5.Kummer.Concentration
