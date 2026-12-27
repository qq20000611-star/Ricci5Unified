import Ricci5.KummerAdjointSquare

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 2200000

abbrev blockForm (M : IndependentMarking) (i : ChartIndex) (p : C2) (k : Fin 3) :=
  M.markedTest (component k) i p

theorem block_pos (M : IndependentMarking) (i : ChartIndex) (p : C2) (k : Fin 3) :
    0 < formPf (M.blockForm i p k) := by
  apply positive_oriented (M.tip (index i)) i p rfl
  intro e
  fin_cases k
  · exact one_ne_zero (α:=ℝ) (congrArg (fun q : ℍ => q.imI) e)
  · exact one_ne_zero (α:=ℝ) (congrArg (fun q : ℍ => q.imJ) e)
  · exact one_ne_zero (α:=ℝ) (congrArg (fun q : ℍ => q.imK) e)

def rowRatio (M : IndependentMarking) (i : ChartIndex) (p : C2) (k : Fin 3) :=
  symRatio (M.blockForm i p 0) (M.blockForm i p k) (M.block_pos i p 0).ne'

def adjointQ (M : IndependentMarking) (i : ChartIndex) (p : C2) :=
  ratioEnergy (M.blockForm i p 0) (M.rowRatio i p 1) (M.rowRatio i p 2)

theorem adjointQ_alt (M : IndependentMarking) (i : ChartIndex) (p : C2) (x : ChartDual) :
    M.adjointQ i p x = wedgeBracket (M.blockForm i p 2) (M.rowRatio i p 1 x) x :=
  symRatio_right _ _ _ _ _

theorem adjointQ_ne (M : IndependentMarking) (i : ChartIndex) (p : C2) {x : ChartDual}
    (hx : x ≠ 0) : M.adjointQ i p x ≠ 0 := by
  let A := M.blockForm i p
  let T := M.rowRatio i p 1
  intro eq
  have z (k : Fin 3) : wedgeBracket (A k) (T x) x = 0 := by
    fin_cases k
    · exact (symRatio_eval _ _ _ _ _).trans (wedgeBracket_self _ _)
    · change wedgeBracket (A 1) (T x) x = 0
      rw [←symRatio_right (A 0) (A 1) (M.block_pos i p 0).ne']
      exact wedgeBracket_self _ _
    · exact (M.adjointQ_alt i p x).symm.trans eq
  have two : simpleTwo (T x) x = 0 := by
    apply M.simple_pairRows_kernel i p
    funext k
    exact div_eq_zero_iff.mpr (Or.inl (z k))
  obtain ⟨w,hw⟩ : ∃ w, x w ≠ 0 := by
    by_contra! no
    exact hx (ContinuousLinearMap.ext no)
  let c := T x w / x w
  have tx : T x = c • x := by
    apply ContinuousLinearMap.ext
    intro v
    have ev := DFunLike.congr_fun two ![w,v]
    rw [simpleTwo_eval] at ev
    change T x w * x v - T x v * x w = 0 at ev
    change T x v = T x w / x w * x v
    field_simp; linarith
  have s : 0 < formPf (A 1 - c • A 0) := by
    have hp := M.markedPlane_positive i p ![-c,1,0] (by
      intro h; have e := congrFun h 1; norm_num at e)
    change 0 < formPf ((-c) • A 0 + (1:ℝ) • A 1 + (0:ℝ) • A 2) at hp
    rw [show (-c) • A 0 = -(c • A 0) by ext w; simp,one_smul,zero_smul,add_zero,add_comm,←sub_eq_add_neg] at hp
    exact hp
  have bz : wedgeBracket (A 1 - c • A 0) x = 0 := by
    ext v
    have et : wedgeBracket (A 0) (T x) v = wedgeBracket (A 1) x v :=
      symRatio_eval _ _ _ _ _
    rw [tx,map_smul,LinearMap.smul_apply,smul_eq_mul] at et
    change wedgeBracket _ x v = 0
    have hsub : wedgeBracket (A 1 - c • A 0) x v =
        wedgeBracket (A 1) x v - c * wedgeBracket (A 0) x v := by
      simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,
        sub_eq_add_neg,ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
      ring
    rw [hsub,et,sub_self]
  exact hx ((bracketIso _ s.ne').injective (bz.trans (map_zero _).symm))

theorem adjointQ_cont (M : IndependentMarking) (i : ChartIndex) (p : C2) :
    Continuous (M.adjointQ i p) := by
  have c (k : Fin 3) (j : Fin 4) : Continuous (fun x => M.rowRatio i p k x (oriented j)) :=
    (M.rowRatio i p k).continuous_of_finiteDimensional.clm_apply continuous_const
  unfold adjointQ ratioEnergy
  simp only [wedgeBracket_eval,formPfCross,formPf,pf,ContinuousAlternatingMap.add_apply,simpleTwo_eval]
  fun_prop (disch := apply c)
end Ricci5.Kummer.Forms.IndependentMarking
