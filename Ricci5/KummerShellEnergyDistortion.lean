import Ricci5.KummerCoreArithmetic
import Ricci5.KummerCoreEnergyDistortion
import Ricci5.KummerConeTriple

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! On an annulus the affine coordinate of a cap can be arbitrarily large.
Use the exact pullback to the flat cover before estimating its energy. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Radial Schauder Concentration Annular Forms

theorem flatNorm_bounds (v : C2) : ‖v‖^2≤flatNorm v ∧ flatNorm v≤2*‖v‖^2 := by
  simp only [flatNorm,Complex.normSq_eq_norm_sq,Prod.norm_def]
  rcases max_cases ‖v.1‖ ‖v.2‖ with ⟨eqn,le⟩|⟨eqn,le⟩ <;> rw [eqn]
  · constructor <;> nlinarith only [sq_nonneg ‖v.2‖,pow_le_pow_left₀ (norm_nonneg _) le 2]
  · constructor <;> nlinarith only [sq_nonneg ‖v.1‖,pow_le_pow_left₀ (norm_nonneg _) le.le 2]

private theorem flatEnergy_sandwich {a Q D : ℝ} {u : C2} (ha : 0<a) (hu : a≤1)
    (lo : a^4≤flatNorm u) (hi : flatNorm u≤1) (ql : a^2≤Q) (qu : Q≤2)
    (dl : 1/2≤D) (du : D≤2) (v : C2) :
    a^4*flatEnergy Q D u v≤2*flatNorm v ∧ a^4*flatNorm v≤4*flatEnergy Q D u v := by
  let x := flatNorm u
  let b := Complex.normSq (area u v)/x
  let c := Complex.normSq (radialLinear u v)/x
  have xp : 0<x := (pow_pos ha 4).trans_le lo
  have qp : 0<Q := (sq_pos_of_pos ha).trans_le ql
  have bp : 0≤b := div_nonneg (Complex.normSq_nonneg _) xp.le
  have cp : 0≤c := div_nonneg (Complex.normSq_nonneg _) xp.le
  have sum : b+c=flatNorm v := by
    dsimp [b,c,x]; rw [←add_div,flat_lagrange_identity, mul_div_cancel_left₀ _ (show flatNorm u≠0 from xp.ne')]
  have val : flatEnergy Q D u v=(Q/x)*b+(D*x/Q)*c := by
    dsimp [flatEnergy,b,c,x] at *
    field_simp [xp.ne',qp.ne']
  have a4le2 : a^4≤a^2 := pow_le_pow_of_le_one (by positivity) hu (by decide : 2≤4)
  have c1 : a^4*(Q/x)≤2 := by
    rw [←mul_div_assoc,div_le_iff₀ xp]
    exact (mul_le_mul_of_nonneg_right lo qp.le).trans (by nlinarith only [mul_le_mul_of_nonneg_left qu xp.le])
  have c2 : a^4*(D*x/Q)≤2 := by
    rw [←mul_div_assoc,div_le_iff₀ qp]
    have xD := mul_le_mul du hi xp.le (by norm_num : (0:ℝ)≤2)
    have dp := (by linarith only [dl] : 0≤D)
    have bound := mul_le_mul (a4le2.trans ql) xD (mul_nonneg dp xp.le) qp.le
    nlinarith only [bound]
  have c3 : a^4≤4*(Q/x) := by
    rw [←mul_div_assoc,le_div_iff₀ xp]
    have u := (mul_le_of_le_one_right (pow_nonneg ha.le 4) hi).trans (a4le2.trans ql)
    linarith only [u,qp]
  have c4 : a^4≤4*(D*x/Q) := by
    rw [←mul_div_assoc,le_div_iff₀ qp]
    have u := mul_le_mul_of_nonneg_left qu (pow_nonneg ha.le 4)
    have w := mul_le_mul_of_nonneg_right dl xp.le
    change a^4≤x at lo
    nlinarith only [u,lo,w]
  rw [val,←sum]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right c1 bp,mul_le_mul_of_nonneg_right c2 cp]
  · nlinarith only [mul_le_mul_of_nonneg_right c3 bp,mul_le_mul_of_nonneg_right c4 cp]

theorem shell_energy_distortion {P : BackgroundScale} (ha : P.a≤1) (hs : P.a^2≤P.S)
    (small : seedError P≤1/2) {b : Tip} {s : Bool} {r h : ℝ} {p : C2}
    (ok : Admissible P h (.shell b s r p)) {x : E} (hx : x∈closedBall (0:E) h)
    (v : C2) (q : affineDomain) (hit : q.val=patchCoordinates P (.shell b s r p) (ordinaryMap x)) :
    let D := fderiv ℂ (patchCoordinates P (.shell b s r p)) (ordinaryMap x) v
    let energy := backgroundEnergy P.a P.S q D
    P.a^4*energy≤4*‖v‖^2 ∧ P.a^6*‖v‖^2≤4*energy := by
  let a := P.a
  let y := p+ordinaryMap x
  let u := r • y
  have hr : 0<r := P.ha.trans_le ok.1
  have hu := shell_lead ok hx
  change lead s u≠0 at hu
  have hi : r≤1 := ok.2.1.trans core_le_one
  have leadbd := (ok.2.2.2 x hx).1
  rw [annular_location] at leadbd
  have key : ‖lead s y‖^2≤flatNorm y := by
    cases s <;> simp [lead,flatNorm,Complex.normSq_eq_norm_sq] <;> nlinarith [sq_nonneg ‖y.1‖,sq_nonneg ‖y.2‖]
  have low : a^4≤flatNorm u := by
    change _≤flatNorm (r • y)
    rw [flatNorm_scale]
    have inner := (pow_le_pow_left₀ P.ha.le leadbd 2).trans key
    have outer := pow_le_pow_left₀ P.ha.le ok.1 2
    calc
      _ = a^2*a^2 := by ring
      _ ≤ _ := mul_le_mul outer inner (sq_nonneg a) (sq_nonneg r)
  change q.val=encodeFlat s u at hit
  have rad : radiusSq q.val=flatNorm u := hit ▸ (encode_pullbacks s hu).1
  have top : flatNorm u≤1 := rad ▸ (le_of_lt q.property).trans (core_sq_le.trans (by norm_num))
  obtain ⟨ql,qu⟩ := affine_momentum_bounds ha hs q
  obtain ⟨dl,du⟩ := affine_density_bounds small b s q
  simp only [capQ,capD,rad] at ql qu dl du
  let tz := (r:ℂ) • v
  have same : tz=r • v := rfl
  have scl : flatNorm tz=r^2*flatNorm v := by rw [same,flatNorm_scale]
  have pull : backgroundEnergy P.a P.S q
      (fderiv ℂ (patchCoordinates P (.shell b s r p)) (ordinaryMap x) v)=coneEnergy P u tz := by
    have der := ((encode_analytic s hu).differentiableAt (by simp)).hasFDerivAt.comp
      (ordinaryMap x) (scaled_add_deriv r p (ordinaryMap x))
    change HasFDerivAt (patchCoordinates P (.shell b s r p)) _ (ordinaryMap x) at der
    rw [der.fderiv,hit]
    exact encode_energy P s hu tz
  dsimp only
  rw [pull]
  have ⟨up,down⟩ := flatEnergy_sandwich P.ha ha low top ql qu dl du tz
  change a^4*coneEnergy P u tz≤2*flatNorm tz at up
  change a^4*flatNorm tz≤4*coneEnergy P u tz at down
  rw [scl] at up down
  have smallR := pow_le_one₀ hr.le hi (n:=2)
  have bigR := pow_le_pow_left₀ P.ha.le ok.1 2
  have ⟨vl,vu⟩ := flatNorm_bounds v
  have vp := (sq_nonneg ‖v‖).trans vl
  constructor
  · have cmp := mul_le_of_le_one_left vp smallR
    linarith only [up,cmp,vu]
  · have cmp := mul_le_mul bigR vl (sq_nonneg ‖v‖) (sq_nonneg r)
    have scaled := mul_le_mul_of_nonneg_left cmp (pow_nonneg P.ha.le 4)
    change a^2*‖v‖^2≤r^2*flatNorm v at cmp
    change a^4*(a^2*‖v‖^2)≤a^4*(r^2*flatNorm v) at scaled
    change a^6*‖v‖^2≤_
    nlinarith only [scaled,down]

end Ricci5.Kummer.Variational
