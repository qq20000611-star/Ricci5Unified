import Ricci5.KummerMovingDiskBoundary
import Ricci5.KummerCapTangentFrame

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Explicit boundary coordinates on the closed cap, including the
parameter that fixes its moving boundary. The two caps charts have the
same radial coordinate. The inverse extends smoothly across the boundary. -/
noncomputable section
open Set Filter Function Topology Metric
namespace Ricci5.Kummer.MovingDisk
open CanonicalForm CapMetric

def unitFibre (A : Cut) (p : C2) : ℂ := ((CapMetric.weight p.1/A.val : ℝ):ℂ)*p.2
def fromUnit (A : Cut) (s w : ℂ) : C2 := (s,((A.val/CapMetric.weight s:ℝ):ℂ)*w)

theorem unitFibre_norm (A : Cut) (p : C2) : ‖unitFibre A p‖=radiusSq p/A.val := by
  simp only [unitFibre,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (CapMetric.weight_pos _) A.property.1),radiusSq]; ring

theorem unitFibre_change (A : Cut) {p : C2} (h : p.1≠0) :
    unitFibre A (affineChange p)=CapFrame.phaseFactor p.1*unitFibre A p := by
  have hn : (Complex.normSq p.1:ℂ)≠0 := by exact_mod_cast (Complex.normSq_pos.mpr h).ne'
  have ha : (A.val:ℂ)≠0 := by exact_mod_cast A.property.1.ne'
  simp only [unitFibre,affineChange,weight_inv h,Complex.ofReal_div,CapFrame.phaseFactor]
  field_simp [hn,ha] <;> ring

theorem unitFibre_scale (A B : Cut) (p : C2) :
    unitFibre B (multiplyFibre (B.val/A.val) p)=unitFibre A p := by
  have a : (A.val:ℂ)≠0 := by exact_mod_cast A.property.1.ne'
  have b : (B.val:ℂ)≠0 := by exact_mod_cast B.property.1.ne'
  simp only [unitFibre,multiplyFibre,Complex.ofReal_div]
  field_simp [a,b]

theorem unitFibre_inverse (A : Cut) (p : C2) (w : ℂ) :
    fromUnit A p.1 (unitFibre A p)=p ∧ unitFibre A (fromUnit A p.1 w)=w := by
  have a : (A.val:ℂ)≠0 := by exact_mod_cast A.property.1.ne'
  have b : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos _).ne'
  constructor
  · apply Prod.ext; exact rfl
    simp only [unitFibre,fromUnit,Complex.ofReal_div]; field_simp [a,b]
  · simp only [unitFibre,fromUnit,Complex.ofReal_div]; field_simp [a,b]

def boundaryDepth (w : ℂ) := 1-Complex.normSq w
def diskToHalf (w : ℂ) : ℝ × ℝ := (w.im,boundaryDepth w)
def halfToDisk (v : ℝ × ℝ) : ℂ := ⟨Real.sqrt (1-v.1^2-v.2),v.1⟩

theorem depth_nonneg (w : ℂ) : 0≤boundaryDepth w ↔ ‖w‖≤1 := by
  rw [boundaryDepth,Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith only [h,norm_nonneg w]

theorem diskToHalf_inverse {w : ℂ} (h : 0<w.re) : halfToDisk (diskToHalf w)=w := by
  apply Complex.ext
  · change Real.sqrt (1-w.im^2-(1-Complex.normSq w))=w.re
    rw [show 1-w.im^2-(1-Complex.normSq w)=w.re^2 by rw [Complex.normSq_apply]; ring,
      Real.sqrt_sq h.le]
  · rfl

theorem halfToDisk_inverse {v : ℝ × ℝ} (h : 0<1-v.1^2-v.2) : diskToHalf (halfToDisk v)=v := by
  apply Prod.ext
  · rfl
  · change 1-Complex.normSq (halfToDisk v)=v.2
    rw [Complex.normSq_apply]
    change 1-(Real.sqrt _*Real.sqrt _+v.1*v.1)=v.2
    rw [Real.mul_self_sqrt h.le]; ring

theorem diskToHalf_smooth : ContDiff ℝ (⊤:ℕ∞) diskToHalf := by
  exact Complex.imCLM.contDiff.prodMk (contDiff_const.sub normSq_smooth)

theorem halfToDisk_smooth {v : ℝ × ℝ} (h : 0<1-v.1^2-v.2) :
    ContDiffAt ℝ (⊤:ℕ∞) halfToDisk v := by
  have smooth : ContDiffAt ℝ (⊤:ℕ∞) (fun p : ℝ × ℝ => 1-p.1^2-p.2) v := by fun_prop
  have q := smooth.sqrt h.ne'
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v (q.prodMk contDiffAt_fst)

theorem actual_depth (b : Tip) (A : Cut) (y : disk b A) {s : Bool} (h : y.val∈chartSet b s) :
    0≤boundaryDepth (unitFibre A (coordinates b s y)) ∧
    (boundaryDepth (unitFibre A (coordinates b s y))=0 ↔ denominator b (blowdown y)=A.val) := by
  let p := affineChart b s ⟨y.val,h⟩
  have hit : chartParam b s p=y.val := congrArg Subtype.val ((affineChart b s).symm_apply_apply ⟨y.val,h⟩)
  have d := (cap_radius_data b s p).2
  rw [hit] at d
  change _=radiusSq (coordinates b s y) at d
  have n := unitFibre_norm A (coordinates b s y)
  rw [←d] at n
  refine ⟨(depth_nonneg _).mpr (n.trans_le ((div_le_one A.property.1).mpr y.property.2)),?_⟩
  simp only [boundaryDepth,Complex.normSq_eq_norm_sq,n]
  have ge := (radiusSq_nonneg (coordinates b s y))
  rw [←d] at ge
  constructor
  · intro e
    have pos := div_nonneg ge A.property.1.le
    have one : denominator b (blowdown y)/A.val=1 := by nlinarith only [e,pos]
    exact (div_eq_one_iff_eq A.property.1.ne').mp one
  · intro e; rw [e,div_self A.property.1.ne']; norm_num

end Ricci5.Kummer.MovingDisk
