import Ricci5.KummerScalarSchauder

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The weighted scalar forcing bounds on the actual K3 are compatible
with linear combinations. This also applies to finite differences of
successive nonlinear corrections. -/
noncomputable section
open Set Metric Filter Topology
open scoped Manifold
namespace Ricci5.Kummer.Variational
open CanonicalForm CapMetric Schauder Concentration RealGeometry FibreWeight

theorem ScalarForcingBound.weaken {P : BackgroundScale} {δ α U V : ℝ} {f : Resolved → ℝ}
    (H : ScalarForcingBound P δ α f U) (uv : U≤V) : ScalarForcingBound P δ α f V := by
  intro c h hh h1 ok
  obtain ⟨val,osc⟩ := H c h hh h1 ok
  have wp := rowWeight_pos δ hh c
  refine ⟨fun x hx p px => (val x hx p px).trans (div_le_div_of_nonneg_right uv wp.le),?_⟩
  intro x hx y hy p q px qy
  exact (osc x hx y hy p q px qy).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right uv (mul_pos wp (Real.rpow_pos_of_pos hh _)).le)
    (Real.rpow_nonneg (norm_nonneg _) _))

theorem ScalarForcingBound.combine {P : BackgroundScale} {δ α U V : ℝ} {f g : Resolved → ℝ}
    (F : ScalarForcingBound P δ α f U) (G : ScalarForcingBound P δ α g V) (s t : ℝ) :
    ScalarForcingBound P δ α (fun y => s*f y+t*g y) (|s| *U+|t| *V) := by
  intro c h hh h1 ok
  obtain ⟨fv,fd⟩ := F c h hh h1 ok
  obtain ⟨gv,gd⟩ := G c h hh h1 ok
  let k := scalarRowFactor P δ c
  let w := rowWeight δ h c
  have bound (a b A B : ℝ) (ha : |a|≤A) (hb : |b|≤B) : |s*a+t*b|≤|s| *A+|t| *B := by
    have hs : |s*a|≤|s| *A := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg s)
    have ht : |t*b|≤|t| *B := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg t)
    exact (abs_add_le _ _).trans (add_le_add hs ht)
  constructor
  · intro x hx p px
    change |k*(2*(s*f p+t*g p))|≤_
    rw [show k*(2*(s*f p+t*g p))=s*(k*(2*f p))+t*(k*(2*g p)) by ring]
    exact (bound _ _ _ _ (fv x hx p px) (gv x hx p px)).trans_eq (by ring)
  · intro x hx y hy p q px qy
    change |k*(2*(s*f p+t*g p))-k*(2*(s*f q+t*g q))|≤_
    rw [show k*(2*(s*f p+t*g p))-k*(2*(s*f q+t*g q))=
        s*(k*(2*f p)-k*(2*f q))+t*(k*(2*g p)-k*(2*g q)) by ring]
    exact (bound _ _ _ _ (fd x hx y hy p q px qy) (gd x hx y hy p q px qy)).trans_eq (by ring)

theorem scalar_zero_forcing (P : BackgroundScale) (δ α : ℝ) :
    ScalarForcingBound P δ α (fun _ => 0) 0 := by
  intro c h hh h1 ok
  constructor <;> intros <;> simp

theorem ScalarForcingBound.rescale {P : BackgroundScale} {δ α U : ℝ} {f : Resolved → ℝ}
    (F : ScalarForcingBound P δ α f U) (s : ℝ) :
    ScalarForcingBound P δ α (fun y => s*f y) (|s| *U) := by
  simpa using F.combine (scalar_zero_forcing P δ α) s 0

theorem ScalarForcingBound.difference {P : BackgroundScale} {δ α U V : ℝ} {f g : Resolved → ℝ}
    (F : ScalarForcingBound P δ α f U) (G : ScalarForcingBound P δ α g V) :
    ScalarForcingBound P δ α (fun y => f y-g y) (U+V) := by
  simpa only [abs_one,abs_neg,one_mul,neg_one_mul,sub_eq_add_neg] using F.combine G 1 (-1)

end Ricci5.Kummer.Variational
