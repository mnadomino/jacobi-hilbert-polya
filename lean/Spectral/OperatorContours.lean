import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Resolvent moments on two circles, powers §3. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric
open scoped Real

namespace HilbertPolya.Spectral.Contours

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {T : A} {a b r : ℝ}

private theorem nz {z : ℂ} (hr : 0 < r) (hz : z ∈ sphere (0:ℂ) r) : z ≠ 0 :=
  norm_pos_iff.mp (hr.trans_eq (mem_sphere_zero_iff_norm.mp hz).symm)

omit [CompleteSpace A] in
theorem res_left {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    T * resolvent T z = z • resolvent T z - 1 := by
  have h : (algebraMap ℂ A z - T) * resolvent T z = 1 := Ring.mul_inverse_cancel _ hz
  rw [sub_mul,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at h
  rw [← h]
  abel

omit [CompleteSpace A] in
theorem res_right {z : ℂ} (hz : z ∈ resolventSet ℂ T) :
    resolvent T z * T = z • resolvent T z - 1 := by
  have h : resolvent T z * (algebraMap ℂ A z - T) = 1 := Ring.inverse_mul_cancel _ hz
  rw [mul_sub,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one] at h
  rw [← h]
  abel

omit [CompleteSpace A] in
theorem difference {z w : ℂ} (hz : z ∈ resolventSet ℂ T) (hw : w ∈ resolventSet ℂ T) :
    (w-z) • (resolvent T z * resolvent T w) = resolvent T z - resolvent T w := by
  have h := mul_assoc (resolvent T z) T (resolvent T w)
  rw [res_right hz,res_left hw,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm] at h
  rw [sub_smul]
  rw [← eq_sub_iff_add_eq.mp h]
  abel

def moment (r : ℝ) (T : A) (m : ℤ) : A :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0,r), z^m • resolvent T z

omit [CompleteSpace A] in
theorem moment_le (hr : 0 < r) {M : ℝ} (hb : ∀ z ∈ sphere (0:ℂ) r, ‖resolvent T z‖ ≤ M)
    (m : ℤ) : ‖moment r T m‖ ≤ r * (r^m * M) := by
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le ?_
  intro z hz
  rw [norm_smul,norm_zpow,mem_sphere_zero_iff_norm.mp hz]
  exact mul_le_mul_of_nonneg_left (hb z hz) (by positivity)

private theorem residue (hr : 0 < r) (m : ℤ) :
    (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(0,r), z^m • (1 : A)) =
      if m = -1 then 1 else 0 := by
  rw [circleIntegral.integral_smul_const,smul_smul]
  split_ifs with hm
  · subst m
    have hv : (∮ z in C(0,r), z^(-1:ℤ)) = 2 * π * Complex.I := by
      simpa using circleIntegral.integral_sub_center_inv 0 hr.ne'
    rw [hv,inv_mul_cancel₀ (by simp [Real.pi_ne_zero]),one_smul]
  · have hv : (∮ z in C(0,r), z^m) = 0 := by
      simpa using circleIntegral.integral_sub_zpow_of_ne hm 0 0 r
    rw [hv,mul_zero,zero_smul]

private theorem shift (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    (L : A →L[ℂ] A) (hL : ∀ z ∈ sphere (0:ℂ) r, L (resolvent T z) = z • resolvent T z - 1)
    (m : ℤ) : L (moment r T m) = moment r T (m+1) - if m = -1 then 1 else 0 := by
  have hc : ContinuousOn (resolvent T) (sphere (0:ℂ) r) := by
    intro z hz
    exact ((NormedRing.inverse_continuousAt (h hz).unit).comp
      (f := fun w : ℂ => algebraMap ℂ A w - T)
      (by simp only [Algebra.algebraMap_eq_smul_one]; fun_prop)).continuousWithinAt
  have hp (n : ℤ) : ContinuousOn (fun z : ℂ => z^n) (sphere (0:ℂ) r) :=
    (continuousOn_zpow₀ n).mono fun _ hz => nz hr hz
  have hi (n : ℤ) : CircleIntegrable (fun z => z^n • resolvent T z) 0 r :=
    ((hp n).smul hc).circleIntegrable hr.le
  have hj : CircleIntegrable (fun z => z^m • (1:A)) 0 r :=
    ((hp m).smul continuousOn_const).circleIntegrable hr.le
  have he : L (∮ z in C(0,r), z^m • resolvent T z) =
      ∮ z in C(0,r), L (z^m • resolvent T z) := by
    rw [circleIntegral,← L.intervalIntegral_comp_comm (hi m).out,circleIntegral]
    simp only [map_smul]
  rw [moment,map_smul,he,← residue (A := A) hr m,moment,← smul_sub,
    ← circleIntegral.integral_sub (hi (m+1)) hj]
  congr 1
  refine circleIntegral.integral_congr hr.le fun z hz => ?_
  rw [map_smul,hL z hz,smul_sub,smul_smul,zpow_add₀ (nz hr hz),zpow_one]

theorem shift_left (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    (m : ℤ) : T * moment r T m = moment r T (m+1) - if m = -1 then 1 else 0 :=
  shift hr h (ContinuousLinearMap.mul ℂ A T) (fun _ hz => res_left (h hz)) m

theorem shift_right (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    (m : ℤ) : moment r T m * T = moment r T (m+1) - if m = -1 then 1 else 0 :=
  shift hr h ((ContinuousLinearMap.mul ℂ A).flip T) (fun _ hz => res_right (h hz)) m

#check res_left
#print axioms res_left
#check res_right
#print axioms res_right
#check difference
#print axioms difference
#check moment
#print axioms moment
#check moment_le
#print axioms moment_le
#check shift_left
#print axioms shift_left
#check shift_right
#print axioms shift_right
theorem power (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T) (k : ℕ) :
    T^k * moment r T 0 = moment r T k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih,shift_left hr h,ite_eq_right (by omega),sub_zero]
    simp

theorem inverse_power (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    {k : ℕ} (hk : 0 < k) :
    -moment r T (-(k:ℤ)) * T^k = 1 - moment r T 0 := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one,pow_one,neg_mul,shift_right hr h]
    simp
  | succ k hk ih =>
    rw [pow_succ',← mul_assoc,neg_mul,shift_right hr h,ite_eq_right (by omega),sub_zero,
      show -(↑(k+1):ℤ) + 1 = -(k:ℤ) by omega]
    exact ih

theorem opposite (ha : 0 < a) (hab : a < b) (h₁ : sphere (0:ℂ) a ⊆ resolventSet ℂ T)
    (h₂ : sphere (0:ℂ) b ⊆ resolventSet ℂ T) {M : ℝ}
    (hM : 0 < M) (hA : ∀ z ∈ sphere (0:ℂ) a, ‖resolvent T z‖ ≤ M)
    (hB : ∀ z ∈ sphere (0:ℂ) b, ‖resolvent T z‖ ≤ M) :
    (1 - moment b T 0) * moment a T 0 = 0 := by
  have hb := ha.trans hab
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha hb).le
    ((div_lt_one hb).mpr hab)).const_mul (a * b * M^2)
  rw [mul_zero] at ht
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [← inverse_power hb h₂ hk,mul_assoc,power ha h₁]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_neg]
  refine le_trans (mul_le_mul (moment_le hb hB (-(k:ℤ))) (moment_le ha hA k)
    (norm_nonneg _) (by positivity)) ?_
  rw [zpow_neg,zpow_natCast,zpow_natCast,div_pow,div_eq_mul_inv]
  exact le_of_eq (by ring)

#check power
#print axioms power
#check inverse_power
#print axioms inverse_power
#check opposite
#print axioms opposite

theorem moment_commute (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    (m : ℤ) : Commute T (moment r T m) :=
  (shift_left hr h m).trans (shift_right hr h m).symm

section Operator

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {S : H →L[ℂ] H}

theorem outer_compact (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S)
    (hc : IsCompactOperator S) :
    IsCompactOperator ((1 : H →L[ℂ] H) - moment r S 0) := by
  have e := inverse_power hr h (show 0 < (1:ℕ) by decide)
  rw [pow_one] at e
  rw [← e]
  exact hc.clm_comp (-moment r S (-(↑(1:ℕ):ℤ)))

theorem small (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S)
    {M : ℝ} (hb : ∀ z ∈ sphere (0:ℂ) r, ‖resolvent S z‖ ≤ M)
    (k : ℕ) {x : H} (hx : moment r S 0 x = x) :
    ‖(S^k) x‖ ≤ r*M * r^k * ‖x‖ := by
  have hl : ‖S^k * moment r S 0‖ ≤ r*M * r^k := by
    rw [power hr h,mul_right_comm]
    simpa only [zpow_natCast, mul_assoc] using moment_le hr hb k
  have hv := (S^k * moment r S 0).le_of_opNorm_le hl x
  rwa [mul_apply_eq_comp,hx] at hv

theorem large (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S)
    {M : ℝ} (hb : ∀ z ∈ sphere (0:ℂ) r, ‖resolvent S z‖ ≤ M)
    {k : ℕ} (hk : 0 < k) {x : H} (hx : moment r S 0 x = 0) :
    r^k * ‖x‖ ≤ r*M * ‖(S^k) x‖ := by
  have he : -moment r S (-(k:ℤ)) * S^k = 1 - moment r S 0 := inverse_power hr h hk
  have he' : (-moment r S (-(k:ℤ))) ((S^k) x) = x := by
    rw [← mul_apply_eq_comp,he,sub_apply,one_apply_eq_self,hx,sub_zero]
  have hb' : ‖-moment r S (-(k:ℤ))‖ ≤ (r^k)⁻¹ * (r*M) := by
    rw [norm_neg,mul_left_comm]
    simpa only [zpow_neg,zpow_natCast] using moment_le hr hb (-(k:ℤ))
  have hv := (-moment r S (-(k:ℤ))).le_of_opNorm_le hb' ((S^k) x)
  rwa [he',mul_assoc,le_inv_mul_iff₀ (by positivity : 0 < r^k)] at hv

end Operator

#check moment_commute
#print axioms moment_commute
#check outer_compact
#print axioms outer_compact
#check small
#print axioms small
#check large
#print axioms large

theorem inverse_right (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    {k : ℕ} (hk : 0 < k) :
    T^k * (-moment r T (-(k:ℤ))) = 1 - moment r T 0 := by
  rw [mul_neg,((moment_commute hr h _).pow_left k).eq,← neg_mul,inverse_power hr h hk]

private theorem negative_shift (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    {j : ℕ} (hj : 0 < j) (k : ℕ) :
    moment r T (-(j:ℤ)-k) * T^k = moment r T (-(j:ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',← mul_assoc,shift_right hr h,ite_eq_right (by omega),sub_zero,
      show -(j:ℤ)-↑(k+1)+1 = -(j:ℤ)-k by omega]
    exact ih

/-- The inverse moment on the larger circle kills the inner summand,
so the inverse power is already extended by zero. -/
theorem negative_inside (ha : 0 < a) (hab : a < b) (h₁ : sphere (0:ℂ) a ⊆ resolventSet ℂ T)
    (h₂ : sphere (0:ℂ) b ⊆ resolventSet ℂ T) {M : ℝ}
    (hM : 0 < M) (hA : ∀ z ∈ sphere (0:ℂ) a, ‖resolvent T z‖ ≤ M)
    (hB : ∀ z ∈ sphere (0:ℂ) b, ‖resolvent T z‖ ≤ M) {j : ℕ} (hj : 0 < j) :
    moment b T (-(j:ℤ)) * moment a T 0 = 0 := by
  have hb := ha.trans hab
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha hb).le
    ((div_lt_one hb).mpr hab)).const_mul (a * b * M^2 * (b^j)⁻¹)
  rw [mul_zero] at ht
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto ht (Eventually.of_forall fun k => ?_)
  rw [← negative_shift hb h₂ hj k,mul_assoc,power ha h₁]
  refine (norm_mul_le _ _).trans ?_
  refine le_trans (mul_le_mul (moment_le hb hB (-(j:ℤ)-k)) (moment_le ha hA k)
    (norm_nonneg _) (by positivity)) ?_
  rw [zpow_sub₀ hb.ne',zpow_neg,zpow_natCast,zpow_natCast,zpow_natCast,div_pow]
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

#check inverse_right
#print axioms inverse_right
#check negative_inside
#print axioms negative_inside

/-- Explicit decomposition data on two resolvent circles. -/
structure Circles (T : A) (a b M : ℝ) : Prop where
  pos : 0 < a
  gap : a < b
  bound : 0 < M
  left : sphere (0:ℂ) a ⊆ resolventSet ℂ T
  right : sphere (0:ℂ) b ⊆ resolventSet ℂ T
  le_left : ∀ z ∈ sphere (0:ℂ) a, ‖resolvent T z‖ ≤ M
  le_right : ∀ z ∈ sphere (0:ℂ) b, ‖resolvent T z‖ ≤ M

variable {M : ℝ}

theorem Circles.project {D : A} (c : Circles T a b M)
    (hl : D = 1 - moment a T 0) (hr : D = 1 - moment b T 0) : D*D = D := by
  have hz := opposite c.pos c.gap c.left c.right c.bound c.le_left c.le_right
  rw [← hr,show moment a T 0 = 1-D by rw [hl]; abel,mul_sub,mul_one] at hz
  exact (sub_eq_zero.mp hz).symm

def inverseOn (b : ℝ) (T : A) (k : ℕ) := -moment b T (-(k:ℤ))

theorem Circles.inverse {D : A} (c : Circles T a b M)
    (hl : D = 1 - moment a T 0) (hr : D = 1 - moment b T 0)
    {k : ℕ} (hk : 0 < k) :
    inverseOn b T k * T^k = D ∧ T^k * inverseOn b T k = D ∧
    inverseOn b T k * D = inverseOn b T k ∧ D * inverseOn b T k = inverseOn b T k ∧
    ‖inverseOn b T k‖ ≤ b*M * (b^k)⁻¹ := by
  have hb := c.pos.trans c.gap
  have he : inverseOn b T k * T^k = D := (inverse_power hb c.right hk).trans hr.symm
  have hf : T^k * inverseOn b T k = D := (inverse_right hb c.right hk).trans hr.symm
  have hg : inverseOn b T k * D = inverseOn b T k := by
    rw [hl,mul_sub,mul_one,inverseOn,neg_mul,
      negative_inside c.pos c.gap c.left c.right c.bound c.le_left c.le_right hk,
      neg_zero,sub_zero]
  refine ⟨he,hf,hg,?_,?_⟩
  · rw [← he,mul_assoc,hf,hg]
  · rw [inverseOn,norm_neg,mul_right_comm,mul_assoc]
    simpa only [zpow_neg,zpow_natCast] using moment_le hb c.le_right (-(k:ℤ))

section Splitting
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {S D : H →L[ℂ] H}

theorem Circles.estimates (c : Circles S a b M)
    (hl : D = 1 - moment a S 0) (hr : D = 1 - moment b S 0)
    {k : ℕ} (hk : 0 < k) :
    (∀ x : H, D x = 0 → ‖(S^k) x‖ ≤ b*M * a^k * ‖x‖) ∧
    (∀ x : H, x ∈ D.toLinearMap.range → b^k * ‖x‖ ≤ b*M * ‖(S^k) x‖) := by
  constructor
  · intro x hx
    rw [hl,sub_apply,one_apply_eq_self,sub_eq_zero] at hx
    refine (small c.pos c.left c.le_left k hx.symm).trans ?_
    have h₀ := c.bound
    have ha := c.pos
    have hab := c.gap.le
    gcongr
  · intro x hx
    have hv : D x = x := by
      obtain ⟨y,rfl⟩ := hx
      exact DFunLike.congr_fun (c.project hl hr) y
    rw [hr,sub_apply,one_apply_eq_self,sub_eq_self] at hv
    exact large (c.pos.trans c.gap) c.right c.le_right hk hv

end Splitting

#check Circles
#print axioms Circles
#check Circles.project
#print axioms Circles.project
#check inverseOn
#print axioms inverseOn
#check Circles.inverse
#print axioms Circles.inverse
#check Circles.estimates
#print axioms Circles.estimates

/-- All integral powers, including negative exponents, can be moved
across a closed annulus in the resolvent set. -/
theorem move (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → z ∈ resolventSet ℂ T) (m : ℤ) :
    moment b T m = moment a T m := by
  have hd (z : ℂ) (hz : z ∈ closedBall 0 b \ ball 0 a) :
      DifferentiableAt ℂ (fun w => w^m • resolvent T w) z := by
    have he : ‖z‖ ∈ Icc a b :=
      ⟨le_of_not_gt (mt mem_ball_zero_iff.mpr hz.2),mem_closedBall_zero_iff.mp hz.1⟩
    have hc : Differentiable ℂ (fun w : ℂ => algebraMap ℂ A w - T) := by
      simp only [Algebra.algebraMap_eq_smul_one]
      fun_prop
    exact (differentiableAt_zpow.mpr (Or.inl (norm_pos_iff.mp (ha.trans_le he.1)))).smul
      ((differentiableAt_inverse (h z he)).comp z hc.differentiableAt)
  unfold moment
  congr 1
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable ha hab countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
  exact fun z hz => hd z ⟨ball_subset_closedBall hz.1.1,mt
    (fun h' => ball_subset_closedBall h') hz.1.2⟩

theorem of_band (ha : 0 < a) (har : a < r) (hrb : r < b) (hM : 0 < M)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → z ∈ resolventSet ℂ T)
    (hB : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ‖resolvent T z‖ ≤ M) :
    Circles T a b M ∧ moment r T 0 = moment a T 0 ∧ moment r T 0 = moment b T 0 := by
  have hab := har.trans hrb
  have la (z : ℂ) (hz : z ∈ sphere 0 a) : ‖z‖ ∈ Icc a b := by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact ⟨le_rfl,hab.le⟩
  have lb (z : ℂ) (hz : z ∈ sphere 0 b) : ‖z‖ ∈ Icc a b := by
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact ⟨hab.le,le_rfl⟩
  exact ⟨⟨ha,hab,hM,fun z hz => h z (la z hz),fun z hz => h z (lb z hz),
    fun z hz => hB z (la z hz),fun z hz => hB z (lb z hz)⟩,
    move ha har.le (fun z hz => h z ⟨hz.1,hz.2.trans hrb.le⟩) 0,
    (move (ha.trans har) hrb.le (fun z hz => h z ⟨har.le.trans hz.1,hz.2⟩) 0).symm⟩

/-- On a circle outside the norm, even the inverse-power moments vanish. -/
theorem outer_trivial (hr : ‖T‖ < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T)
    (hb : ∀ z ∈ sphere (0:ℂ) r, ‖resolvent T z‖ ≤ M) (hM : 0 < M) :
    moment r T 0 = 1 ∧ ∀ k : ℕ, 0 < k → moment r T (-(k:ℤ)) = 0 := by
  have hp := lt_of_le_of_lt (norm_nonneg T) hr
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg T) hp.le)
    ((div_lt_one hp).mpr hr)
  constructor
  · apply Eq.symm
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    have hu := ht.const_mul (r*M)
    rw [mul_zero] at hu
    refine ge_of_tendsto hu ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← inverse_power hp h hn]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_neg]
    refine le_trans (mul_le_mul (moment_le hp hb (-(n:ℤ))) (norm_pow_le' T hn)
      (norm_nonneg _) (by positivity)) ?_
    rw [zpow_neg,zpow_natCast,div_pow,div_eq_mul_inv]
    exact le_of_eq (by ring)
  · intro k hk
    have hu := ht.const_mul (r*M*(r^k)⁻¹)
    rw [mul_zero] at hu
    apply norm_le_zero_iff.mp
    refine ge_of_tendsto hu ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← negative_shift hp h hk n]
    refine (norm_mul_le _ _).trans ?_
    refine le_trans (mul_le_mul (moment_le hp hb (-(k:ℤ)-n)) (norm_pow_le' T hn)
      (norm_nonneg _) (by positivity)) ?_
    rw [zpow_sub₀ hp.ne',zpow_neg,zpow_natCast,zpow_natCast,div_pow]
    simp only [div_eq_mul_inv]
    exact le_of_eq (by ring)

#check move
#print axioms move
#check of_band
#print axioms of_band
#check outer_trivial
#print axioms outer_trivial

/-- Outer cut, definitionally the complement of the fixed circle integral. -/
def outer (r : ℝ) (T : A) : A :=
  1 - (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0,r), resolvent T z

omit [CompleteSpace A] in
theorem outer_eq (r : ℝ) (T : A) : outer r T = 1 - moment r T 0 := by
  simp only [outer,moment,zpow_zero,one_smul]

theorem commutes (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T) :
    Commute T (outer r T) := by
  rw [outer_eq]
  exact (Commute.one_right T).sub_right (moment_commute hr h _)

theorem split_of_band (ha : 0 < a) (har : a < r) (hrb : r < b) (hM : 0 < M)
    (h : ∀ z : ℂ, ‖z‖ ∈ Icc a b → z ∈ resolventSet ℂ T)
    (hB : ∀ z : ℂ, ‖z‖ ∈ Icc a b → ‖resolvent T z‖ ≤ M) :
    Circles T a b M ∧ outer r T = 1 - moment a T 0 ∧ outer r T = 1 - moment b T 0 := by
  obtain ⟨hc,h₁,h₂⟩ := of_band ha har hrb hM h hB
  rw [outer_eq,h₁,← h₂,← h₁]
  exact ⟨hc,rfl,rfl⟩

/-- Vary radius and operator simultaneously, keeping the angle on the
unit circle. This gives one choice of constants across the whole gap. -/
theorem nearby (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T) :
    ∃ a b M : ℝ, 0 < a ∧ a < r ∧ r < b ∧ 0 < M ∧
      ∀ᶠ S in 𝓝 T, Circles S a b M ∧ outer r S = 1 - moment a S 0 ∧
        outer r S = 1 - moment b S 0 := by
  let P (y : (A × ℝ) × ℂ) := algebraMap ℂ A (y.1.2 • y.2) - y.1.1
  have hc : Continuous P := by unfold P; fun_prop
  have hu (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : IsUnit (P ((T,r),z)) := by
    refine h (show r • z ∈ sphere (0:ℂ) r from ?_)
    rw [mem_sphere_zero_iff_norm,norm_smul,mem_sphere_zero_iff_norm.mp hz,
      mul_one,Real.norm_eq_abs,abs_of_pos hr]
  let F (y : (A × ℝ) × ℂ) := Ring.inverse (P y)
  have hf (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ContinuousAt F ((T,r),z) :=
    (NormedRing.inverse_continuousAt (hu z hz).unit).comp (f := P) hc.continuousAt
  have hi : ContinuousOn (fun z => F ((T,r),z)) (sphere (0:ℂ) 1) :=
    fun z hz => ((hf z hz).comp (f := fun w => ((T,r),w))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨L,hL,hb⟩ := ((isCompact_sphere _ _).image_of_continuousOn hi).isBounded.exists_pos_norm_lt
  let W := {y | IsUnit (P y) ∧ ‖F y‖ < L}
  have hw : ({(T,r)} : Set (A × ℝ)) ×ˢ sphere (0:ℂ) 1 ⊆ interior W := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = (T,r) at hy
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    exact inter_mem ((Units.isOpen.preimage hc).mem_nhds (hu z hz))
      ((hf z hz).norm (gt_mem_nhds (hb _ (mem_image_of_mem _ hz))))
  obtain ⟨U,V,hU,_,h₀,h₁,h₂⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hw
  obtain ⟨S,hS,J,hJ,hsub⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds (h₀ (mem_singleton (T,r))))
  obtain ⟨a,b,_,hmem,hI⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem hJ (lt_mem_nhds hr))
  obtain ⟨har,hrb⟩ := Icc_mem_nhds_iff.mp hmem
  have ha : 0 < a := (hI (left_mem_Icc.mpr (har.trans hrb).le)).2
  refine ⟨a,b,L,ha,har,hrb,hL,?_⟩
  filter_upwards [hS] with B hB
  have hg (z : ℂ) (hz : ‖z‖ ∈ Icc a b) :
      z ∈ resolventSet ℂ B ∧ ‖resolvent B z‖ ≤ L := by
    have hn := ha.trans_le hz.1
    let w := ‖z‖⁻¹ • z
    have hw' : w ∈ sphere (0:ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have hx : ((B,‖z‖),w) ∈ W := interior_subset (h₂ ⟨hsub ⟨hB,(hI hz).1⟩,h₁ hw'⟩)
    change IsUnit (algebraMap ℂ A (‖z‖ • w) - B) ∧ ‖resolvent B (‖z‖ • w)‖ < L at hx
    rw [show ‖z‖ • w = z from smul_inv_smul₀ hn.ne' z] at hx
    exact ⟨hx.1,hx.2.le⟩
  exact split_of_band ha har hrb hL (fun z hz => (hg z hz).1) (fun z hz => (hg z hz).2)

#check outer
#print axioms outer
#check outer_eq
#print axioms outer_eq
#check commutes
#print axioms commutes
#check split_of_band
#print axioms split_of_band
#check nearby
#print axioms nearby

theorem idempotent (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ T) :
    outer r T * outer r T = outer r T := by
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := nearby hr h
  obtain ⟨c,hl,hb⟩ := hs.self_of_nhds
  exact c.project hl hb

section Application
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
variable {S : H →L[ℂ] H}

theorem compact (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S) (hc : IsCompactOperator S) :
    IsCompactOperator (outer (A := H →L[ℂ] H) r S) := by
  rw [outer_eq]
  exact outer_compact hr h hc

theorem estimates (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S) :
    ∃ a b C : ℝ, 0 < a ∧ a < r ∧ r < b ∧ 0 < C ∧
      ∀ᶠ U : H →L[ℂ] H in 𝓝 S, ∀ k : ℕ, 0 < k →
        (∀ x : H, outer r U x = 0 → ‖(U^k) x‖ ≤ C * a^k * ‖x‖) ∧
        (∀ x : H, x ∈ (outer r U).toLinearMap.range → b^k / C * ‖x‖ ≤ ‖(U^k) x‖) := by
  obtain ⟨a,b,L,ha,har,hrb,hL,hs⟩ := nearby hr h
  have hp : 0 < b*L := mul_pos (hr.trans hrb) hL
  refine ⟨a,b,b*L,ha,har,hrb,hp,?_⟩
  filter_upwards [hs] with U hu k hk
  obtain ⟨h₁,h₂⟩ := hu.1.estimates hu.2.1 hu.2.2 hk
  refine ⟨h₁,fun x hx => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm ‖(U^k) x‖]
  exact h₂ x hx

end Application

#check idempotent
#print axioms idempotent
#check compact
#print axioms compact
#check estimates
#print axioms estimates

section Comparison
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem separates {D P B : H →L[ℂ] H} {l u : ℝ} (hlt : u < l)
    (hl : ∀ x : H, x ∈ D.toLinearMap.range → l * ‖x‖ ≤ ‖B x‖)
    (hu : ∀ x : H, P x = 0 → ‖B x‖ ≤ u * ‖x‖) :
    Function.Injective (P.toLinearMap.rangeRestrict.comp D.toLinearMap.range.subtype) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  have hz : P x = 0 := congrArg Subtype.val hx
  by_contra hn
  have hp : 0 < ‖(x:H)‖ := norm_pos_iff.mpr (fun h => hn (Subtype.ext h))
  exact (not_lt_of_ge ((hl x x.property).trans (hu x hz))) (mul_lt_mul_of_pos_right hlt hp)

/-- The inequalities used from a singular-value cut at level t.
The first controls its full output, including on the slow subspace. -/
structure Cut (B P : H →L[ℂ] H) (t : ℝ) : Prop where
  project : P*P = P
  high : ∀ x : H, t * ‖P x‖ ≤ ‖B x‖
  low : ∀ x : H, P x = 0 → ‖B x‖ ≤ t * ‖x‖

#check Cut
#print axioms Cut

theorem cut_rank {D P B : H →L[ℂ] H} {l u t : ℝ} (hut : u < t) (htl : t < l)
    (hl : ∀ x : H, x ∈ D.toLinearMap.range → l * ‖x‖ ≤ ‖B x‖)
    (hu : ∀ x : H, D x = 0 → ‖B x‖ ≤ u * ‖x‖)
    (hc : Cut B P t) (hd : FiniteDimensional ℂ D.toLinearMap.range) :
    FiniteDimensional ℂ P.toLinearMap.range ∧
    Module.finrank ℂ P.toLinearMap.range = Module.finrank ℂ D.toLinearMap.range := by
  have hp (x : H) (hx : x ∈ P.toLinearMap.range) : t * ‖x‖ ≤ ‖B x‖ := by
    have e : P x = x := by
      obtain ⟨y,rfl⟩ := hx
      exact DFunLike.congr_fun hc.project y
    simpa only [e] using hc.high x
  have h₁ := separates hut hp hu
  have h₂ := separates htl hl hc.low
  have : FiniteDimensional ℂ P.toLinearMap.range := FiniteDimensional.of_injective _ h₁
  exact ⟨this,le_antisymm (LinearMap.finrank_le_finrank_of_injective h₁)
    (LinearMap.finrank_le_finrank_of_injective h₂)⟩

variable [CompleteSpace H] {S : H →L[ℂ] H}

theorem comparison (hr : 0 < r) (h : sphere (0:ℂ) r ⊆ resolventSet ℂ S) :
    ∃ (e : ℕ → ℝ) (N : ℕ), Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ U : H →L[ℂ] H in 𝓝 S, ∀ k : ℕ, N ≤ k → ∀ P : H →L[ℂ] H,
        Cut (U^k) P (r^k) →
        (∀ x : H, outer r U x = 0 → ‖P x‖ ≤ e k * ‖x‖) ∧
        (FiniteDimensional ℂ (outer r U).toLinearMap.range →
          FiniteDimensional ℂ P.toLinearMap.range ∧
          Module.finrank ℂ P.toLinearMap.range =
            Module.finrank ℂ (outer r U).toLinearMap.range) := by
  obtain ⟨a,b,C,ha,har,hrb,hC,hs⟩ := estimates hr h
  have hb := hr.trans hrb
  have decay {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
      Tendsto (fun n : ℕ => C * (p/q)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hp.le (hp.trans hpq).le) ((div_lt_one (hp.trans hpq)).mpr hpq)).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_gt_atTop (0 : ℕ)).and
    (((decay ha har).eventually (gt_mem_nhds one_pos)).and
      ((decay hr hrb).eventually (gt_mem_nhds one_pos))))
  refine ⟨_,N,decay ha har,?_⟩
  filter_upwards [hs] with U hu k hNk P hc
  obtain ⟨hk,h₁,h₂⟩ := hN k hNk
  obtain ⟨hf,he⟩ := hu k hk
  have hlt {p q : ℝ} (hq : 0 < q) (hv : C * (p/q)^k < 1) : C * p^k < q^k := by
    rwa [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hq k),one_mul] at hv
  have h₂' : r^k < b^k / C := by
    rw [lt_div_iff₀ hC,mul_comm]
    exact hlt hb h₂
  refine ⟨fun x hx => ?_,cut_rank (hlt hr h₁) h₂' he hf hc⟩
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hr k),mul_comm ‖P x‖]
  exact (hc.high x).trans (hf x hx)

end Comparison

#check cut_rank
#print axioms cut_rank
#check comparison
#print axioms comparison

end HilbertPolya.Spectral.Contours
