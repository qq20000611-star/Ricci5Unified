import Ricci5.KummerSurfaceWeight
import Ricci5.KummerConeCovectors

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The physical weighted norm and its exact expression on the two
rescaled models. The field is a single covector section on the surface. -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FibreWeight
open CanonicalForm CapMetric HodgeAffine

def mass (P : BackgroundScale) (δ : ℝ) (u : OneForm) (y : Resolved) :=
  dualSquare P y (u y)/(fourth P.a y)^(δ/2)

def Bounded (P : BackgroundScale) (δ M : ℝ) (u : OneForm) := ∀ y, mass P δ u y≤M

theorem bounded_iff (P : BackgroundScale) (δ M : ℝ) (u : OneForm) :
    Bounded P δ M u ↔ ∀ y, dualSquare P y (u y)≤M*(fourth P.a y)^(δ/2) :=
  forall_congr' fun y => div_le_iff₀ (Real.rpow_pos_of_pos (fourth_pos P.ha y) _)

theorem mass_nonneg (P : BackgroundScale) (δ : ℝ) (u : OneForm) (y : Resolved) : 0≤mass P δ u y :=
  div_nonneg (dual_nonneg _ _ _) (Real.rpow_nonneg (fourth_pos P.ha _).le _)

def multiplier (r δ : ℝ) := (r*(r^4)^(δ/4))⁻¹

theorem multiplier_pos {r : ℝ} (hr : 0<r) (δ : ℝ) : 0<multiplier r δ :=
  inv_pos.mpr (mul_pos hr (Real.rpow_pos_of_pos (pow_pos hr 4) _))

theorem multiplier_eq {r : ℝ} (hr : 0<r) (δ : ℝ) : multiplier r δ=r^(-(1+δ)) := by
  rw [multiplier,Real.rpow_neg hr.le,Real.rpow_add hr,Real.rpow_one]
  congr 2
  rw [←Real.rpow_natCast_mul hr.le]
  congr 1
  push_cast
  ring

private theorem multiplier_sq {r : ℝ} (hr : 0<r) (δ : ℝ) :
    (multiplier r δ)^2=(r^2*(r^4)^(δ/2))⁻¹ := by
  have e : ((r^4)^(δ/4))^2=(r^4)^(δ/2) := by
    rw [pow_two,←Real.rpow_add (pow_pos hr 4),show δ/4+δ/4=δ/2 by ring]
  rw [multiplier,inv_pow,mul_pow,e]

theorem cancel_weight {r n : ℝ} (hr : 0<r) (hn : 0<n) (δ K : ℝ) :
    ((multiplier r δ)^2*(r^2*K))/n^(δ/2)=K/(r^4*n)^(δ/2) := by
  rw [multiplier_sq hr,Real.mul_rpow (pow_nonneg hr.le 4) hn.le]
  field_simp [hr.ne',(Real.rpow_pos_of_pos (pow_pos hr 4) (δ/2)).ne',(Real.rpow_pos_of_pos hn (δ/2)).ne']

theorem capDual_smul (Q D : ℝ) (p w : C2) (c : ℝ) : capDual Q D p (c • w)=c^2*capDual Q D p w := by
  have e : HodgeOverlap.toCoframe p (c • w)=c • HodgeOverlap.toCoframe p w := by
    apply Prod.ext <;> simp [HodgeOverlap.toCoframe,Complex.real_smul] <;> ring
  simp only [capDual,e,diagonal,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem capDual_dilate {a Q : ℝ} (ha : 0<a) (hQ : 0<Q) (p w : C2) :
    capDual Q 1 p (CapHodgeScale.linear a w)=a^2*capDual (a^2*Q) 1 (CapHodgeScale.linear a p) w := by
  have e : HodgeOverlap.toCoframe p (CapHodgeScale.linear a w)=
      CapHodgeScale.linear a (HodgeOverlap.toCoframe (CapHodgeScale.linear a p) w) := by
    apply Prod.ext <;> simp [HodgeOverlap.toCoframe,CapHodgeScale.linear_apply,CapScale.dilate,coefficient,Complex.real_smul] <;> ring
  unfold capDual
  rw [e]
  simp only [diagonal,CapHodgeScale.linear_apply,CapScale.dilate,Complex.real_smul,Complex.normSq_mul,Complex.normSq_ofReal]
  field_simp [ha.ne',hQ.ne',(CapMetric.weight_pos p.1).ne']

theorem coneDual_smul (Q D : ℝ) (p w : C2) (c : ℝ) : coneDual Q D p (c • w)=c^2*coneDual Q D p w := by
  have e (z : C2) : covPair (c • w) z=(c:ℂ)*covPair w z := by simp [covPair,Complex.real_smul]; ring
  simp only [coneDual,diagonal,e,Complex.normSq_mul,Complex.normSq_ofReal]; ring

theorem coneDual_dilate {r : ℝ} (hr : 0<r) (Q D : ℝ) (p w : C2) :
    coneDual (r^2*Q) D (r • p) w=coneDual Q D p w := by
  have e (z : C2) : covPair w (r • z)=(r:ℂ)*covPair w z := by simp [covPair,Complex.real_smul]; ring
  have tr : Annular.transverse (r • p)=r • Annular.transverse p := by
    simp [Annular.transverse,Complex.real_smul,star_mul']
  simp only [coneDual,diagonal,tr,e,Annular.flatNorm_scale,Complex.normSq_mul,Complex.normSq_ofReal]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv]
  field_simp [hr.ne']

def capNormal (a δ : ℝ) (u : OneForm) (b : Tip) (s : Bool) (z : C2) :=
  multiplier a δ • CapHodgeScale.pull a (representative u (.cap b s)) z

def coneNormal (r δ : ℝ) (u : OneForm) (b : Tip) (s : Bool) (z : C2) :=
  multiplier r δ • Annular.dilation r (inLift u b s) z

/-- Identity for the weighted squared dual length, without comparison constants. -/
theorem cap_mass (P : BackgroundScale) (δ : ℝ) (u : OneForm) (b : Tip) (s : Bool)
    (z : C2) (f : affineDomain) (hf : CapHodgeScale.linear P.a z=f.val) (hc : P.a^2*radiusSq z<P.S) :
    HodgeOverlap.affineDualSquare 1 z (capNormal P.a δ u b s z)/(1+fibreSquare z)^(δ/2)=mass P δ u (chartParam b s f) := by
  let w:=representative u (.cap b s) f.val
  have hd : dualSquare P (chartParam b s f) (u _)=capDual (capQ P.a P.S f.val) (capD P.a P.S f.val) f.val w := by
    exact (dual_in_frame P ((ChartIndex.cap b s).atParam f) (mem_univ _) (u _)).trans
      (congrArg (capDual _ _ f.val) (representative_at u (.cap b s) f).symm)
  obtain ⟨hq,hD⟩ := CapScale.core_momentum P.ha P.hS hc
  have hrad := fourth_core b s f z hf.symm
  have hdual : capDual (EHMaximum.Q 1 z) 1 z (CapHodgeScale.linear P.a w)=P.a^2*dualSquare P (chartParam b s f) (u _) := by
    rw [capDual_dilate P.ha (EHMaximum.Q_pos one_pos z),hd,←hf,←hq,←hD]
    rfl
  rw [←unit_dual,capNormal,capDual_smul,CapHodgeScale.pull,hf]
  change (multiplier P.a δ)^2*capDual (EHMaximum.Q 1 z) 1 z (CapHodgeScale.linear P.a w)/_=_
  rw [hdual,cancel_weight P.ha (add_pos_of_pos_of_nonneg one_pos (fibreSquare_nonneg z)),mass,hrad]

def normalizedConeDual (t s : ℝ) (z w : C2) :=
  coneDual (Annular.momentumN t s (flatNorm z)) (Annular.densityN t s (flatNorm z)) z w

theorem shell_mass (P : BackgroundScale) (δ : ℝ) (u : OneForm) (b : Tip) (s : Bool)
    {r : ℝ} (hr : 0<r) (z : C2) (f : affineDomain) (hf : encodeFlat s (r • z)=f.val)
    (hl : lead s (r • z)≠0) (hz : 0<flatNorm z) :
    normalizedConeDual ((P.a/r)^4) (r^2/P.S) z (coneNormal r δ u b s z)/((P.a/r)^4+(flatNorm z)^2)^(δ/2)=
      mass P δ u (chartParam b s f) := by
  have hb : 0<flatNorm (r • z) := by rw [Annular.flatNorm_scale]; exact mul_pos (sq_pos_of_pos hr) hz
  have hv := dual_in_lift P u b s hf hl hb
  obtain ⟨hq,hD⟩ := Annular.rescale hr P.hS P.a (flatNorm z)
  rw [Annular.flatNorm_scale,hq,hD,coneDual_dilate hr] at hv
  have hrad := fourth_shell (a:=P.a) hr b s f z hl hf.symm
  rw [normalizedConeDual,coneNormal,Annular.dilation,coneDual_smul,coneDual_smul,←hv]
  rw [cancel_weight hr (by positivity),mass,hrad]

end Ricci5.Kummer.FibreWeight
