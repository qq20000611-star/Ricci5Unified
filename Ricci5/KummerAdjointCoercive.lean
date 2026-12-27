import Ricci5.KummerAdjointGap

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

theorem cyclic_signed {A B C : Two} {h : formPf A ≠ 0}
    {a b c d e σ : ℝ}
    (r : RatioRelations (symRatio A B h) (symRatio A C h) a b c d e)
    (dp : 0 < ratioDisc a b c d e) (gap : ratioNorm a b c d e < ratioDisc a b c d e)
    (sg : ∀ v, v ≠ 0 → 0 < σ * ratioEnergy A (symRatio A B h) (symRatio A C h) v)
    {x y z : ChartDual} (adj : ∀ w, wedgeBracket A x w + wedgeBracket B y w +
      wedgeBracket C z w = 0) :
    0 ≤ -σ * cyclicPair A B C x y z ∧
      (-σ * cyclicPair A B C x y z = 0 → x = 0 ∧ y = 0 ∧ z = 0) := by
  let T := symRatio A B h
  let U := symRatio A C h
  let Q := ratioEnergy A T U
  let D := ratioDisc a b c d e
  let N := ratioNorm a b c d e
  let w := ratioCom T U y - ratioAux T U a b d e z
  have id : D * (-σ * cyclicPair A B C x y z) = σ * Q w + (D-N) * (σ * Q z) := by
    have hw : Q w = D*Q y + N*Q z - D*wedgeBracket A y (ratioAux T U a b d e z) :=
      ratio_completion r y z
    have eq : cyclicPair A B C x y z = wedgeBracket A y (ratioAux T U a b d e z) - Q y - Q z :=
      cyclic_decomposition r adj
    rw [eq,hw]; ring
  have nn (v) : 0 ≤ σ * Q v := by
    by_cases hv : v = 0
    · simp [Q,ratioEnergy,hv]
    exact (sg v hv).le
  have gn : 0 < D - N := sub_pos.mpr gap
  refine ⟨nonneg_of_mul_nonneg_right (show 0 ≤ D * (-σ * cyclicPair A B C x y z) by rw [id]; exact add_nonneg (nn w) (mul_nonneg gn.le (nn z))) dp,?_⟩
  intro zero
  rw [zero,mul_zero] at id
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (nn w) (mul_nonneg gn.le (nn z))).mp id.symm
  have zw : w = 0 := by by_contra ne; exact (sg w ne).ne' h₁
  have zz : z = 0 := by by_contra ne; exact (mul_pos gn (sg z ne)).ne' h₂
  have zy : y = 0 := by
    have k : ratioCom T U y = 0 := by simpa [w,zz,ratioAux] using zw
    have m : ratioCom T U (ratioCom T U y) = (-D) • y := com_square r _
    rw [k,show ratioCom T U 0 = 0 by simp [ratioCom]] at m
    exact (smul_eq_zero.mp m.symm).resolve_left (neg_ne_zero.mpr dp.ne')
  refine ⟨?_,zy,zz⟩
  apply (bracketIso A h).injective
  change wedgeBracket A x = wedgeBracket A 0
  ext t
  simpa only [zy,zz,map_zero,LinearMap.zero_apply,add_zero] using adj t

def adjointEquation (M : IndependentMarking) (y : Resolved) (x : Fin 3 → ChartDual) : Prop :=
  let F := M.atlas.frame y
  let A := M.blockForm F.index F.parameter.val
  ∀ w, wedgeBracket (A 0) (x 0) w + wedgeBracket (A 1) (x 1) w + wedgeBracket (A 2) (x 2) w = 0

def cyclicDensity (M : IndependentMarking) (y : Resolved) (x : Fin 3 → ChartDual) : ℝ :=
  let F := M.atlas.frame y
  let A := M.blockForm F.index F.parameter.val
  cyclicPair (A 0) (A 1) (A 2) (x 0) (x 1) (x 2) / (2 * Complex.normSq F.index.areaCoefficient)

theorem adjoint_coercive (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y)) :
    ∃ t : ℝ, ∀ y x, M.adjointEquation y x →
      0 ≤ t * M.cyclicDensity y x ∧ (t * M.cyclicDensity y x = 0 → ∀ i, x i = 0) := by
  obtain ⟨σ,_,sg⟩ := M.adjointQ_global_sign
  refine ⟨-σ,?_⟩
  intro y x adj
  let F := M.atlas.frame y
  have pos : 0 < 2 * Complex.normSq F.index.areaCoefficient :=
    lt_of_le_of_ne (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (area_nonzero F.index).symm
  obtain ⟨hn,hz⟩ := cyclic_signed (M.block_relations y) (gap y).1 (gap y).2
    (σ:=σ) (sg y) (x:=x 0) (y:=x 1) (z:=x 2) adj
  unfold cyclicDensity
  dsimp only
  rw [←mul_div_assoc]
  refine ⟨div_nonneg hn pos.le,?_⟩
  intro he i
  obtain ⟨e₀,e₁,e₂⟩ := hz ((div_eq_zero_iff.mp he).resolve_right pos.ne')
  fin_cases i <;> assumption
end Ricci5.Kummer.Forms.IndependentMarking
