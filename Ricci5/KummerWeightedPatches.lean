import Ricci5.KummerWeightedComparison
import Ricci5.KummerConeWeightLimit

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The zero-order term of the local real Hodge estimate is measured
using a single geometric one-form on the compact resolution. -/
noncomputable section
open Set Metric Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine Schauder Annular

def Compared (K A V : ℝ) : Prop := V≤K*A ∧ A≤K*V

theorem compared_of_bounds {l u D V K : ℝ} (hl : 0<l) (hd : 0≤D) (hv : 0≤V)
    (h₁ : l*D≤V) (h₂ : V≤u*D) (hk : max l⁻¹ u≤K) : Compared K D V := by
  refine ⟨h₂.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hk) hd),?_⟩
  calc
    D ≤ V/l := (le_div_iff₀ hl).mpr (by simpa [mul_comm] using h₁)
    _ = l⁻¹*V := div_eq_inv_mul V l
    _ ≤ K*V := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hk) hv

def coreReal (P : BackgroundScale) (δ : ℝ) (b : Tip) (s : Bool) (p : C2) (u : OneForm) :=
  ComplexChart.realForm (CenteredCap.pullForm p (capNormal P.a δ u b s))

def shellReal (r δ : ℝ) (b : Tip) (s : Bool) (z : C2) (u : OneForm) :=
  ComplexChart.realForm (inFrame z (coneNormal r δ u b s))

def windowReal (t : Torus) (u : OneForm) (j : I) (x : E) :=
  coneComponent (representative u (.window t) (complexCoordinates x)) j

def sumSquares (v : I → E → ℝ) (x : E) := ∑ j,(v j x)^2

theorem sumSquares_nonneg (v : I → E → ℝ) (x : E) : 0≤sumSquares v x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem realForm_square (w : C2 → C2) (x : E) :
    sumSquares (ComplexChart.realForm w) x=realSquare (w (ComplexChart.physical x)) := by
  let v:=w (ComplexChart.physical x)
  rw [sumSquares,Fin.sum_univ_four]
  change v.1.re^2+(-v.1.im)^2+(v.2.re+v.2.re)^2+(-(v.2.im+v.2.im))^2=realSquare v
  simp [realSquare,Complex.normSq_apply]; ring

theorem coreReal_square (P : BackgroundScale) (δ : ℝ) (b : Tip) (s : Bool) (p : C2) (u : OneForm) (x : E) :
    sumSquares (coreReal P δ b s p u) x=
      realSquare ((CenteredCap.adapted p).dual (capNormal P.a δ u b s (CenteredCap.location p x))) := realForm_square _ _

theorem shellReal_square (r δ : ℝ) (b : Tip) (s : Bool) (z : C2) (u : OneForm) (x : E) :
    sumSquares (shellReal r δ b s z u) x=flatNorm (coneNormal r δ u b s (location z x)) := by
  rw [shellReal,realForm_square]
  change realSquare (squeeze.dual (coneNormal r δ u b s (location z x)))=_
  simp [realSquare,flatNorm,squeeze,Frame.dual_apply,Complex.normSq_mul]; ring

theorem windowReal_square (t : Torus) (u : OneForm) (x : E) :
    sumSquares (windowReal t u) x=flatNorm (representative u (.window t) (complexCoordinates x)) :=
  components_square _

theorem coordinate_bound {u : I → E → ℝ} {K M : ℝ} {x : E} (h : sumSquares u x≤K*M) (j : I) :
    |u j x|≤Real.sqrt (K*M) := by
  have hj : (u j x)^2≤sumSquares u x := Finset.single_le_sum (f:=fun k => (u k x)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (Real.le_sqrt (abs_nonneg _) ((sumSquares_nonneg _ _).trans h)).mpr (by rw [sq_abs]; exact hj.trans h)

def CorePatch (P : BackgroundScale) (δ α d C K : ℝ) (y : Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (p : C2), y∈chartSet b s ∧ CapHodgeScale.linear P.a p=coordinates b s y ∧
    CenteredCap.InteriorAt α d C P.a P.ha p ∧ ∀ x∈closedBall (0:E) d,
      ∃ f : affineDomain, f.val=CapHodgeScale.linear P.a (CenteredCap.location p x) ∧ ∀ u : OneForm,
        Compared K (mass P δ u (chartParam b s f)) (sumSquares (coreReal P δ b s p u) x)

def ShellPatch (P : BackgroundScale) (δ α d C K : ℝ) (y : Resolved) : Prop :=
  ∃ (b : Tip) (s : Bool) (r : ℝ) (z : C2), 0<r ∧ y∈chartSet b s ∧ encodeFlat s (r • z)=coordinates b s y ∧
    flatNorm z=1 ∧ InteriorAt α d C P.a P.S r z ∧ ∀ x∈closedBall (0:E) d,
      lead s (location z x)≠0 ∧ ∃ f : affineDomain, f.val=encodeFlat s (r • location z x) ∧ ∀ u : OneForm,
        Compared K (mass P δ u (chartParam b s f)) (sumSquares (shellReal r δ b s z u) x)

def WindowPatch (P : BackgroundScale) (δ α d C K : ℝ) (y : Resolved) : Prop :=
  FlatInterior α d C ∧ ∃ (t : Torus) (p : windowDomain t), p.val=0 ∧ windowParam t p=y ∧
    ∀ x∈closedBall (0:E) d, ∃ f : windowDomain t, f.val=complexCoordinates x ∧ windowParam t f∈exterior P.S ∧
      ∀ u : OneForm, Compared K (mass P δ u (windowParam t f)) (sumSquares (windowReal t u) x)

/-- Convert a two-sided comparison on a whole coordinate cube into the
component bound used by the existing interior estimate. -/
theorem bounded_components {P : BackgroundScale} {δ M K : ℝ} {u : OneForm} (hn : Bounded P δ M u)
    (hK : 0≤K) {v : I → E → ℝ} {x : E} {y : Resolved}
    (h : Compared K (mass P δ u y) (sumSquares v x)) (j : I) : |v j x|≤Real.sqrt (K*M) :=
  coordinate_bound (h.1.trans (mul_le_mul_of_nonneg_left (hn y) hK)) j

end Ricci5.Kummer.FibreWeight
