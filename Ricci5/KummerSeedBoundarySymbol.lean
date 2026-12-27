import Ricci5.KummerTubeEventBounds
import Ricci5.KummerTubeMetricSymbol

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Uniform ellipticity of the material principal symbol on the moving
lateral sphere, for the actual Fourier seed and the explicit Kummer
background. The constants are chosen before the event position and time. -/
noncomputable section
open Set Function Filter Topology
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric Annular CircleHeat

private theorem boundary_scale (P : BackgroundScale) (hS : P.S^4=P.a) (small : P.a<1/100) :
    (P.a^tubePower)^2<P.S ∧ P.a^4/((P.a^tubePower)^2)^2≤1/6 := by
  have a1 : P.a<1 := by linarith
  have S : P.S=P.a^(1/4:ℝ) := by
    rw [←hS,←Real.rpow_natCast_mul P.hS.le]
    norm_num
  constructor
  · rw [S,←Real.rpow_mul_natCast P.ha.le]
    exact Real.rpow_lt_rpow_of_exponent_gt P.ha a1 (by norm_num [tubePower])
  · rw [←pow_mul,←Real.rpow_mul_natCast P.ha.le,←Real.rpow_natCast P.a 4,←Real.rpow_sub P.ha]
    have e : P.a^((4:ℝ)-tubePower*(↑(2*2:ℕ):ℝ))≤P.a^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge P.ha a1.le (by norm_num [tubePower])
    rw [Real.rpow_one] at e
    exact e.trans (by linarith)

theorem seed_boundary_elliptic (m : ℕ) (hm : 8≤m) :
    ∃ amp₀ r₀ : ℝ, 0<amp₀ ∧ 0<r₀ ∧ ∀ lam∈Ioo (0:ℝ) amp₀, ∀ s x r : ℝ,
      s≤0 → 0<r → r≤r₀ → r^2=x^2-s → ∀ e∈({Real.pi/2,-(Real.pi/2)} : Set ℝ),
      ∀ P : BackgroundScale, P.a=seedRadius m lam s (e+x) → P.S^4=P.a →
      ∀ y w : C2, flatNorm y=1 → ∀ ξ : ℝ,
      let R := tubeRadius m lam s (e+x)
      let v := deriv (tubeRadius m lam s) (e+x)
      (ξ^2+flatNorm w)/2≤principal P (R • y) y w ξ v ∧
        principal P (R • y) y w ξ v≤3/2*(ξ^2+flatNorm w) := by
  obtain ⟨C,R,hC,hR,hR1,freeze⟩ := tube_boundary_freezes m hm
  obtain ⟨_,B,S,_,hB,hS,rad⟩ := seed_radius_bounds m
  have cont : Continuous (fun l : ℝ => C*l^tubePower) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num [tubePower]))
  have hnear : ∀ᶠ l in 𝓝 (0:ℝ), C*l^tubePower<1/6 :=
    cont.continuousAt.eventually_lt continuousAt_const (by norm_num [tubePower,Real.zero_rpow])
  obtain ⟨ε,hε,close⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min ε (1/(100*B)),min R S,lt_min hε (by positivity),lt_min hR hS,?_⟩
  intro lam hlam s x r hs hr hrs he e he' P hP hS' y w hy ξ
  have M : C*lam^tubePower<1/6 := close (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hlam.1]; exact hlam.2.trans_le (min_le_left _ _))
  have r1 := (hrs.trans (min_le_left _ _)).trans hR1
  have v := (freeze s x r hs hr (hrs.trans (min_le_left _ _)) he e he' lam hlam.1).2.1
  have v' : |deriv (tubeRadius m lam s) (e+x)|≤1/6 :=
    v.trans ((mul_le_of_le_one_right (mul_nonneg hC (Real.rpow_nonneg hlam.1.le _)) r1).trans M.le)
  have small : P.a<1/100 := by
    have a := (rad lam s x r hlam.1 hs hr (hrs.trans (min_le_right _ _)) he e he').2
    have upper := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<100) hB)).mp
      (hlam.2.trans_le (min_le_right _ _))
    rw [hP]
    exact a.trans_lt ((mul_le_of_le_one_right (mul_nonneg hlam.1.le hB.le)
      (pow_le_one₀ hr.le r1)).trans_lt (by linarith))
  obtain ⟨inner,met⟩ := boundary_scale P hS' small
  let rad := tubeRadius m lam s (e+x)
  have sqr : flatNorm (rad • y)=(P.a^tubePower)^2 := by
    rw [flatNorm_scale,hy,mul_one,hP]; rfl
  have point := inner_principal_close P (z:=rad • y) (y:=y)
    (by rw [sqr]; exact sq_pos_of_pos (Real.rpow_pos_of_pos P.ha _))
    (sqr.trans_lt inner) hy.le w ξ (by norm_num : 0≤(1/6:ℝ)) (by norm_num) v' (sqr ▸ met)
  obtain ⟨lo,hi⟩ := abs_le.mp point
  dsimp only
  change (ξ^2+flatNorm w)/2≤principal P (rad • y) y w ξ _ ∧ _
  constructor <;> linarith

end Ricci5.Kummer.MovingDisk
