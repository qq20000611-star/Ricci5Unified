import Ricci5.KummerOrbitB1PhysicalPeriods

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instOrbitB1PhysicalCoverTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

/-! The fixed rescaled core in physical units and the same chart identification
for the two-forms and the covariant tensors. -/
namespace Length
variable {P : BackgroundScale} {R l a c C ε : ℝ} {d : ModeConstants c C}
  {s : Labels → ModeSlice P R} {p : Labels}

def core (l : ℝ) (b : Tip) (a N : ℝ) : Set Resolved :=
  {y | ∃ (j : Bool) (q : affineDomain), chartParam b j q = y ∧
    l^2 * radiusSq q.val ≤ (N*a)^2}

theorem core_eq (hl : 0 < l) (b : Tip) (a N : ℝ) :
    core l b (l*a) N = modelZone b a N := by
  ext y
  simp only [core,modelZone,mem_ofPred_eq,show N*(l*a) = l*(N*a) by ring,
    mul_pow, mul_le_mul_iff_right₀ (pow_pos hl 2)]

omit flatShapeData in
theorem normalize {E : Type} [AddCommGroup E] [Module ℝ E] (hl : 0 < l) (a : ℝ) (X Y : E) :
    (l*a)^2 • ((l^2)⁻¹ • X - (l^2)⁻¹ • Y) = a^2 • (X-Y) := by
  rw [←smul_sub,smul_smul,mul_pow,mul_comm (l^2),mul_assoc,
    mul_inv_cancel₀ (pow_pos hl 2).ne',mul_one]

def PhysicalCover (l : ℝ) (h : GluingFamily d ε p s) (N : ℝ) : Prop :=
  ∀ b y, y ∈ core l b (l*R^8) N →
  ∃ (z : ScaleChart (relativeFloor c) (shiftFactor c C))
    (za : z.a = R^8) (hm : z.M.atlas = P) (w : z.width d.θ)
    (ac : z.site.active z.M.collarAtlas) (j : Bool) (cap : z.i = .cap b j)
    (size : 2 * radiusAt z.a z.y ^ 2 < relativeFloor c * z.a),
    let i : EHChart d ε := ⟨h.chart z za hm w ac,b,j,cap,size⟩
    z.y = y ∧ z.r = 1/64 ∧ (l*R^8)^2/64 ≤ l^2*z.t ∧
    l^2*z.t ≤ (1+N^2)*(l*R^8)^2/64 ∧
    ∀ u, ∀ hu : u ∈ d.ball, let t := i.model u hu
      t.site = z.site ∧ t.FramedModel b ∧
      ∀ x ∈ modeBall, let v := modeContraction x
        i.formGap u x = (l*R^8)^2 • ((l^2)⁻¹ • t.coreForm b v - (l^2)⁻¹ • z.site.omega s b u v) ∧
        i.tensorGap u x = (l*R^8)^2 • ((l^2)⁻¹ • tensorSlots (t.bare v,t.coreForm b v) -
          (l^2)⁻¹ • z.site.tensorRead (s u).M (s u).A (s u).seq ((s u).Q b) v)

theorem cover_units (hl : 0 < l) (h : GluingFamily d ε p s) {N : ℝ}
    (hk : h.HasModelCover N) : PhysicalCover l h N := by
  intro b y hy
  rw [core_eq hl] at hy
  obtain ⟨z,za,hm,w,ac,j,cap,size,zy,r,lo,hi,f⟩ := hk b y hy
  refine ⟨z,za,hm,w,ac,j,cap,size,zy,r,?_,?_,?_⟩
  · exact (show (l*R^8)^2/64 = l^2*((R^8)^2/64) by ring).le.trans
      (mul_le_mul_of_nonneg_left lo (sq_nonneg l))
  · exact (mul_le_mul_of_nonneg_left hi (sq_nonneg l)).trans_eq (by ring)
  · intro u hu t
    obtain ⟨st,fr,g⟩ := f u hu
    refine ⟨st,fr,?_⟩
    intro x hx v
    exact ⟨(g x hx).1.trans (normalize hl (R^8) (t.coreForm b v) (z.site.omega s b u v)).symm,
      (g x hx).2.trans (normalize hl (R^8) (tensorSlots (t.bare v,t.coreForm b v))
        (z.site.tensorRead (s u).M (s u).A (s u).seq ((s u).Q b) v)).symm⟩

theorem covers (hl : 0 < l) (b : B1Uniform d ε) (N : ℝ) (hn : 0 < N) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {P : BackgroundScale} {R : ℝ} {p : Labels} {s : Labels → ModeSlice P R},
      ∀ h : GluingFamily d ε p s, l*R^8 < ρ → PhysicalCover l h N := by
  obtain ⟨ρ,hρ,k⟩ := b.cover N hn
  exact ⟨l*ρ,mul_pos hl hρ,fun {_ _ _ _} h r =>
    cover_units hl h (k h ((mul_lt_mul_iff_right₀ hl).mp r))⟩

end Length

end Ricci5.Kummer.Forms.IndependentMarking
