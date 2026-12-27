import Ricci5.KummerAdjointClifford

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

variable {A B C : Two} {h : formPf A ≠ 0}
variable {a b c d e : ℝ}

def ratioEnergy (A : Two) (T U : Module.End ℝ ChartDual) (x : ChartDual) :=
  wedgeBracket A (T x) (U x)

def cyclicPair (A B C : Two) (x y z : ChartDual) :=
  wedgeBracket A y z + wedgeBracket B z x + wedgeBracket C x y

theorem ratioEnergy_double (A B C : Two) (h : formPf A ≠ 0) (x : ChartDual) :
    let T := symRatio A B h
    let U := symRatio A C h
    2 * ratioEnergy A T U x = wedgeBracket A x (ratioCom T U x) := by
  intro T U
  unfold ratioEnergy ratioCom T U
  rw [map_sub,symRatio_right A B h x,symRatio_right A C h x,←symRatio_eval A B h x,←symRatio_eval A C h x,
    wedgeBracket_skew A (symRatio A C h x)]
  ring

theorem ratioCom_skew (A B C : Two) (h : formPf A ≠ 0) (x y : ChartDual) :
    let K := ratioCom (symRatio A B h) (symRatio A C h)
    wedgeBracket A (K x) y = -wedgeBracket A x (K y) := by
  simp only [ratioCom,map_sub,LinearMap.sub_apply,symRatio_eval,symRatio_right]
  rw [←symRatio_right A B h,←symRatio_right A C h,←symRatio_eval A B h,←symRatio_eval A C h]
  ring

theorem ratioAux_shift (A B C : Two) (h : formPf A ≠ 0) (x y : ChartDual) :
    let L := ratioAux (symRatio A B h) (symRatio A C h) a b d e
    wedgeBracket A (L x) y = wedgeBracket A x (L y) := by
  simp only [ratioAux,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    symRatio_eval,symRatio_right]

theorem ratio_completion (r : RatioRelations (symRatio A B h) (symRatio A C h) a b c d e)
    (y z : ChartDual) :
    let T := symRatio A B h
    let U := symRatio A C h
    let K := ratioCom T U
    let L := ratioAux T U a b d e
    let Q := ratioEnergy A T U
    let D := ratioDisc a b c d e
    let N := ratioNorm a b c d e
    Q (K y - L z) = D * Q y + N * Q z - D * wedgeBracket A y (L z) := by
  intro T U K L Q D N
  have ks (x w) : wedgeBracket A (K x) w = -wedgeBracket A x (K w) :=
    ratioCom_skew _ _ _ _ _ _
  have ls (x w) : wedgeBracket A (L x) w = wedgeBracket A x (L w) :=
    ratioAux_shift _ _ _ _ _ _
  have k2 (x) : K (K x) = (-D) • x := com_square r x
  have l2 (x) : L (L x) = (2*(1-d-e)+a^2+b^2) • L x - N • x := aux_square r x
  have kl (x) : K (L x) = (2*(1-d-e)+a^2+b^2) • K x - L (K x) := com_aux r x
  have lin (v w) : K (v-w) = K v - K w := by simp only [K,ratioCom,map_sub]; abel
  have q (x) : 2 * Q x = wedgeBracket A x (K x) := ratioEnergy_double _ _ _ _ _
  have ll : wedgeBracket A (L z) (K (L z)) = N * wedgeBracket A z (K z) := by
    rw [kl,map_sub,map_smul,ls,ls,l2,map_sub,map_smul,map_smul]
    simp only [smul_eq_mul]; ring
  have eq := q (K y - L z)
  rw [lin,map_sub,map_sub (wedgeBracket A),LinearMap.sub_apply,LinearMap.sub_apply,ll,ks,ks,k2,k2,k2,
    map_smul,map_smul,map_smul,←q,←q,wedgeBracket_skew A (L z) y] at eq
  simp only [smul_eq_mul] at eq
  linarith

theorem cyclic_decomposition (r : RatioRelations (symRatio A B h) (symRatio A C h) a b c d e)
    {x y z : ChartDual} (adj : ∀ w, wedgeBracket A x w + wedgeBracket B y w +
      wedgeBracket C z w = 0) :
    let T := symRatio A B h
    let U := symRatio A C h
    let Q := ratioEnergy A T U
    cyclicPair A B C x y z = wedgeBracket A y (ratioAux T U a b d e z) - Q y - Q z := by
  let T := symRatio A B h
  let U := symRatio A C h
  have hx : x = -(T y + U z) := by
    apply (bracketIso A h).injective
    change wedgeBracket A x = wedgeBracket A _
    ext w
    rw [map_neg,map_add,LinearMap.neg_apply,LinearMap.add_apply]
    unfold T U
    rw [symRatio_eval,symRatio_eval]
    linarith [adj w]
  change cyclicPair A B C x y z =
    wedgeBracket A y (ratioAux T U a b d e z) - ratioEnergy A T U y - ratioEnergy A T U z
  have eq : ratioAux T U a b d e z = z + T (T z) + U (U z) := by
    unfold ratioAux T U; rw [r.tt,r.uu]; module
  rw [eq,cyclicPair,hx,←symRatio_eval A B h z,←symRatio_right A C h _ y]
  unfold ratioEnergy
  change wedgeBracket A y z + wedgeBracket A (T z) (-(T y + U z)) +
    wedgeBracket A (-(T y + U z)) (U y) = _
  simp only [map_neg,map_add,LinearMap.add_apply,LinearMap.neg_apply]
  rw [wedgeBracket_skew A (T z) (T y),wedgeBracket_skew A (U z) (U y)]
  unfold T U
  rw [symRatio_eval A B h y,symRatio_eval A C h y,symRatio_right A B h y,symRatio_right A C h y]
  ring
end Ricci5.Kummer.Forms.IndependentMarking
