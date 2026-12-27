import Ricci5.KummerPhysicalOpenCharts
import Ricci5.KummerShellEnergyDistortion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform polynomial comparison of every admissible physical chart with
the same intrinsic Hermitian metric. A transition transports a tangent
vector between charts at a cost of at most C a^(-46). -/
noncomputable section
open Set Filter Metric Topology Function
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration HodgeAffine FibreWeight

def coordinateEnergy (P : BackgroundScale) (c : LocalPatch) (x : E) (v : C2) : ℝ :=
  (patchIndex c).background P.a P.S (physicalMap P c x)
    (fderiv ℂ (patchCoordinates P c) (ordinaryMap x) v)

theorem coordinateEnergy_intrinsic {P : BackgroundScale} {c : LocalPatch} {x : E} {y : Resolved}
    (F : SurfaceFrame y) (index : F.index=patchIndex c)
    (hit : physicalMap P c x=F.parameter.val) (active : y∈F.index.active P.S) (v : C2) :
    P.energy y (F.components.symm (fderiv ℂ (patchCoordinates P c) (ordinaryMap x) v))=
      coordinateEnergy P c x v := by
  rw [P.energy_in_frame F active,F.components.apply_symm_apply,coordinateEnergy,←hit,index]

theorem all_chart_energy_bounds :
    ∃ C : ℝ, 1≤C ∧ ∀ {P : BackgroundScale}, P.a≤1 → P.a^2≤P.S → seedError P≤1/2 →
      ∀ {h : ℝ}, h≤1 → ∀ {c : LocalPatch}, Admissible P h c →
      ∀ x∈closedBall (0:E) h, ∀ v : C2, P.a^46*coordinateEnergy P c x v≤C*‖v‖^2 ∧
        P.a^46*‖v‖^2≤C*coordinateEnergy P c x v := by
  let M := ‖ordinaryMap.toContinuousLinearMap‖
  let B := 2+128*M
  let C := max 4 (max (11*B^4*128^2) (40*B^8*64^2))
  have c4 : 4≤C := le_max_left _ _
  have cU : 11*B^4*128^2≤C := (le_max_left _ _).trans (le_max_right _ _)
  have cL : 40*B^8*64^2≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,by linarith only [c4],?_⟩
  intro P ha hs small h h1 c ok x hx v
  obtain ⟨y,coord,_⟩ := scalar_row_sample P 0 (f:=fun _ => 0) contMDiff_const ok hx
  obtain ⟨q,_,hit,_⟩ := param_of_coordinate ok hx coord
  have nx : ‖x‖≤1 := (mem_closedBall_zero_iff.mp hx).trans h1
  have up : ‖ordinaryMap x‖≤M :=
    (ordinaryMap.toContinuousLinearMap.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) nx)
  have zB : 2+128*‖ordinaryMap x‖≤B := by dsimp [B]; linarith only [up]
  have nonneg : 0≤coordinateEnergy P c x v := by
    let D := fderiv ℂ (patchCoordinates P c) (ordinaryMap x) v
    change 0≤(patchIndex c).background P.a P.S (physicalMap P c x) D
    by_cases zd : D=0
    · rw [zd]
      generalize patchIndex c=i
      cases i <;> simp [ChartIndex.background,backgroundEnergy,energy,vertical,flatNorm]
    · exact (chart_positive P.ha P.hS cutoffDerivativeBound_spec.1 cutoffDerivativeBound_spec.2 P.small (patchIndex c) _ zd).le
  have reducePow {k : ℕ} (hk : k≤46) : P.a^46≤P.a^k := pow_le_pow_of_le_one P.ha.le ha hk
  cases c with
  | core b s p =>
    have ⟨u,l⟩ := core_energy_distortion ha hs small b s ok.1 (ordinaryMap x) v q hit.symm
    rw [←hit] at u l
    change P.a^26*coordinateEnergy P (.core b s p) x v≤11*(2+128*‖ordinaryMap x‖)^4*128^2*‖v‖^2 at u
    change P.a^46*‖v‖^2≤40*(2+128*‖ordinaryMap x‖)^8*64^2*coordinateEnergy P (.core b s p) x v at l
    have w₁ : 11*(2+128*‖ordinaryMap x‖)^4*128^2≤11*B^4*128^2 := by gcongr
    have w₂ : 40*(2+128*‖ordinaryMap x‖)^8*64^2≤40*B^8*64^2 := by gcongr
    exact ⟨(mul_le_mul_of_nonneg_right (reducePow (by decide : 26≤46)) nonneg).trans
      (u.trans (mul_le_mul_of_nonneg_right (w₁.trans cU) (sq_nonneg _))),
      l.trans (mul_le_mul_of_nonneg_right (w₂.trans cL) nonneg)⟩
  | shell b s r p =>
    have ⟨u,l⟩ := shell_energy_distortion ha hs small ok hx v q hit.symm
    rw [←hit] at u l
    change P.a^4*coordinateEnergy P (.shell b s r p) x v≤4*‖v‖^2 at u
    change P.a^6*‖v‖^2≤4*coordinateEnergy P (.shell b s r p) x v at l
    exact ⟨(mul_le_mul_of_nonneg_right (reducePow (by decide : 4≤46)) nonneg).trans
      (u.trans (mul_le_mul_of_nonneg_right c4 (sq_nonneg _))),
      (mul_le_mul_of_nonneg_right (reducePow (by decide : 6≤46)) (sq_nonneg _)).trans
        (l.trans (mul_le_mul_of_nonneg_right c4 nonneg))⟩
  | window t =>
    have eqn : coordinateEnergy P (.window t) x v=flatNorm v := by
      simp [coordinateEnergy,patchCoordinates,patchIndex,ChartIndex.background]
    rw [eqn] at nonneg ⊢
    obtain ⟨lo,hi⟩ := flatNorm_bounds v
    have a1 := pow_le_one₀ P.ha.le ha (n:=46)
    refine ⟨(mul_le_of_le_one_left nonneg a1).trans (hi.trans (mul_le_mul_of_nonneg_right (by linarith only [c4]) (sq_nonneg _))),?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) a1).trans (lo.trans (le_mul_of_one_le_left nonneg (by linarith only [c4])))

theorem transition_speed_of_energy {a C E p q : ℝ} (ha : 0≤a) (hC : 0≤C) (p0 : 0≤p) (q0 : 0≤q)
    (source : a^46*E≤C*p^2) (target : a^46*q^2≤C*E) : a^46*q≤C*p := by
  have pow := pow_nonneg ha 46
  have l := mul_le_mul_of_nonneg_left target pow
  have r := mul_le_mul_of_nonneg_left source hC
  have sum : (a^46*q)^2≤(C*p)^2 := by nlinarith only [l,r]
  exact (sq_le_sq₀ (mul_nonneg pow q0) (mul_nonneg hC p0)).mp sum

end Ricci5.Kummer.Variational
