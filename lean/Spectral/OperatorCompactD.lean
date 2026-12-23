import Spectral.OperatorBasis
import Spectral.OperatorEnumerate
import Spectral.XiSpectrum
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Strip resolvent estimates and compactness for paper/quotient.tex §2.4. -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace HilbertPolya.Spectral.Translation.Blaschke
open Arithmetic Compression

variable {v : ℂ}

/-- The strip inequality holds up to the upper edge. -/
theorem strip_edge (v z : ℂ) (hz : z.im ≤ 1) :
    (v.im - 1) * ‖(z-v)⁻¹‖^2 ≤ ((z-v)⁻¹).im := by
  rw [Complex.inv_im, Complex.sub_im, Complex.normSq_eq_norm_sq, norm_inv, inv_pow,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

private def coeff (d : ℝ) : ℂ := ↑(2*d) * Complex.I

private theorem contract_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℝ} (hd : 0 < d) (x y : E) :
    ‖x + coeff d • y‖ ≤ ‖x‖ ↔ d * ‖y‖^2 ≤ (inner ℂ x y).im := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq (𝕜 := ℂ),
    inner_smul_right, norm_smul, coeff, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*d)]
  change ‖x‖ ^ 2 + 2 * (↑(2*d) * Complex.I * inner ℂ x y).re + _ ≤ _ ↔ _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ hd
    linarith
  · intro h
    linarith [mul_le_mul_of_nonneg_left h hd.le]

/-- Express the pointwise edge bound as a contractive strip symbol. -/
private theorem cayley_symbol (hv : 1 < v.im) :
    Symbol (fun z => 1 + coeff (v.im-1) * (z-v)⁻¹) 1 where
  analytic z hz := analyticAt_const.add (analyticAt_const.mul ((resolvent_symbol hv).analytic z hz))
  bound z hz := by
    have h := (contract_iff (sub_pos.mpr hv) (1 : ℂ) (z-v)⁻¹).mpr (by
      simpa using strip_edge v z ((le_abs_self _).trans hz.le))
    simpa only [smul_eq_mul, norm_one] using h

theorem resolvent_square (hv : 1 < v.im) (x : model) :
    (v.im-1) * ‖(resolvent_symbol hv).L x‖^2 ≤
      (inner ℂ x ((resolvent_symbol hv).L x)).im := by
  have he : (cayley_symbol hv).mult x.val =
      x.val + coeff (v.im-1) • (resolvent_symbol hv).mult x.val := by
    apply diskEval_ext
    intro z hz
    have hw := norm_stripB_lt_one z hz
    rw [← diskEvalCLM_apply _ hw, ← diskEvalCLM_apply _ hw, map_add, map_smul, smul_eq_mul,
      diskEvalCLM_apply, diskEvalCLM_apply, diskEvalCLM_apply,
      (cayley_symbol hv).eval_mult_strip _ hz, (resolvent_symbol hv).eval_mult_strip _ hz]
    ring
  have h := (cayley_symbol hv).L.le_of_opNorm_le (cayley_symbol hv).norm_L x
  rw [Symbol.L_apply, he, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    one_mul] at h
  exact (contract_iff (sub_pos.mpr hv) _ _).mp h

theorem basis_square (p : ℕ → Node) (hp : ListsZeros p) (hv : 1 < v.im) (n : ℕ) :
    ‖(resolvent_symbol hv).L (basis p hp n)‖^2 ≤
      ((stripInv (p n) - v)⁻¹).im / (v.im-1) := by
  have h := resolvent_square hv (basis p hp n)
  rw [basis_diagonal] at h
  exact (le_div_iff₀' (sub_pos.mpr hv)).mpr h

#check strip_edge
#print axioms strip_edge
#check resolvent_square
#print axioms resolvent_square
#check basis_square
#print axioms basis_square

def squareConstant (v : ℂ) : ℝ :=
  (v.im+1) * (2 + (1+2*v.re^2)/(v.im-1)^2) / (v.im-1)

theorem squareConstant_pos (hv : 1 < v.im) : 0 < squareConstant v := by
  have := sub_pos.mpr hv
  have : 0 < v.im := by linarith
  unfold squareConstant
  positivity

theorem resolvent_decay (hv : 1 < v.im) {z : ℂ} (hz : |z.im| ≤ 1) :
    ((z-v)⁻¹).im / (v.im-1) ≤ squareConstant v / (1+z.re^2) := by
  have hd := sub_pos.mpr hv
  have hb := (abs_le.mp (Complex.abs_im_le_norm (z-v))).1
  rw [Complex.sub_im] at hb
  have hd' : v.im-1 ≤ ‖z-v‖ := by linarith [(abs_le.mp hz).2]
  have hr := Complex.abs_re_le_norm (z-v)
  rw [Complex.sub_re] at hr
  have hsq : z.re^2 ≤ 2 * ‖z-v‖^2 + 2*v.re^2 := by
    nlinarith [sq_le_sq.mpr (hr.trans (le_abs_self _)), sq_nonneg (z.re - 2*v.re)]
  have hmul : 1+2*v.re^2 ≤ (1+2*v.re^2)/(v.im-1)^2 * ‖z-v‖^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hd' _) (by positivity)
  have hn : 0 < ‖z-v‖ := hd.trans_le hd'
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.sub_im, squareConstant,
    div_right_comm _ (v.im-1) (1+z.re^2)]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc (v.im+1)]
  exact mul_le_mul (by linarith [(abs_le.mp hz).1]) (by linarith) (by positivity) (by linarith)

theorem basis_decay (p : ℕ → Node) (hp : ListsZeros p) (hv : 1 < v.im) (n : ℕ) :
    ‖(resolvent_symbol hv).L (basis p hp n)‖^2 ≤
      squareConstant v / (1+(stripInv (p n)).re^2) :=
  (basis_square p hp hv n).trans (resolvent_decay hv (stripInv_mem (p n).property).le)

private theorem dyadic (x : ℝ) (hx : 0 ≤ x) :
    ∃ n : ℕ, 1 + x ≤ (2 : ℝ)^n ∧ (2 : ℝ)^n ≤ 2*(1+x) := by
  have h : ∃ n : ℕ, 1+x < (2 : ℝ)^n := pow_unbounded_of_one_lt _ one_lt_two
  refine ⟨Nat.find h, (Nat.find_spec h).le, ?_⟩
  generalize he : Nat.find h = n
  cases n with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have hh : ¬ 1+x < (2 : ℝ)^n := Nat.find_min h (by omega : n < Nat.find h)
    rw [pow_succ]
    linarith

private def level (s : XiZeros) : ℕ :=
  (dyadic |s.val.re| (abs_nonneg _)).choose

private theorem level_bounds (s : XiZeros) :
    ‖s.val‖ ≤ (2 : ℝ)^(level s) ∧
    ((2 : ℝ)^(level s))^2 ≤ 8 * (1+s.val.re^2) := by
  obtain ⟨hl,hu⟩ := (dyadic |s.val.re| (abs_nonneg _)).choose_spec
  unfold level
  constructor
  · linarith [s.val.norm_le_abs_re_add_abs_im, Xi_strip s.val s.property]
  · have hh := pow_le_pow_left₀ (by positivity) hu 2
    nlinarith only [hh, sq_abs s.val.re, sq_nonneg (1 - |s.val.re|)]

private theorem block_bound {K C : ℝ} (hK : 2 ≤ K) (hC : 0 ≤ C)
    (counting : ∀ L : ℝ, K ≤ L → ∀ u : Finset XiZeros,
      (∀ s ∈ u, ‖s.val‖ ≤ L) → (∑ s ∈ u, (XiOrder s : ℝ)) ≤ C * L * Real.log (2 + L))
    (u : Finset XiZeros) (n : ℕ) (hu : ∀ s ∈ u, level s = n) :
    (∑ s ∈ u, (XiOrder s : ℝ) / (1+s.val.re^2)) ≤
      8*C*K * ((2+K) * ((1/2 : ℝ)^n) + 2*((n : ℝ)*(1/2)^n)) := by
  have hK0 : 0 < K := by linarith
  have hp : 1 ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  have hL : K ≤ K * 2^n := le_mul_of_one_le_right hK0.le hp
  have hbound := counting _ hL u (fun s hs => by
    have h := (level_bounds s).1
    rw [hu s hs] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hlog : Real.log (2 + K * 2^n) ≤ 2+K+2*n := by
    calc
      _ ≤ Real.log ((2+K)*2^n) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0<2+K), Nat.cast_nonneg (α:=ℝ) n]
  calc
    _ ≤ ∑ s ∈ u, (XiOrder s : ℝ) * (8 / ((2 : ℝ)^n)^2) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [← hu s hs]
      exact (level_bounds s).2
    _ ≤ C * (K * 2^n) * (2+K+2*n) * (8 / ((2 : ℝ)^n)^2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (hbound.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (by positivity)
    _ = _ := by
      rw [one_div, inv_pow]
      field_simp

theorem summable_orders :
    Summable fun s : XiZeros => (XiOrder s : ℝ) / (1+s.val.re^2) := by
  classical
  obtain ⟨C,L,hC,hcount⟩ := Xi_count
  let K := max 2 L
  have hK : 2 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := by linarith
  have hr : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have hs : Summable (fun n : ℕ => 8*C*K * ((2+K) * ((1/2 : ℝ)^n) +
      2*((n : ℝ)*(1/2)^n))) := by
    apply Summable.mul_left
    apply Summable.add
    · exact (summable_geometric_of_norm_lt_one hr).mul_left _
    · simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 2
  refine summable_of_sum_le (c := ∑' n : ℕ, 8*C*K * ((2+K) * ((1/2 : ℝ)^n) +
    2*((n : ℝ)*(1/2)^n))) (fun _ => by positivity) ?_
  intro u
  refine le_trans ?_ (hs.sum_le_tsum (u.image level) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (g := level) (t := u.image level)
    (fun _ h => Finset.mem_image_of_mem level h)]
  exact Finset.sum_le_sum fun n _ => block_bound hK hC
    (fun R hR => hcount R ((le_max_right _ _).trans hR)) _ n
    fun _ h => (Finset.mem_filter.mp h).2

#check squareConstant
#print axioms squareConstant
#check squareConstant_pos
#print axioms squareConstant_pos
#check resolvent_decay
#print axioms resolvent_decay
#check basis_decay
#print axioms basis_decay
#check summable_orders
#print axioms summable_orders

variable (p : ℕ → Node)

def parameter (hp : ListsZeros p) (n : ℕ) : XiZeros := by
  refine ⟨stripInv (p n), (XiOrder_pos_iff _).mp ?_⟩
  apply lt_of_lt_of_le _ ((hp _ (stripInv_mem (p n).property)).1 (n+1))
  rw [count, Finset.sum_range_succ, stripB_stripInv (p n).property, ite_eq_left rfl]
  exact Nat.succ_pos _

theorem summable_nodes (hp : ListsZeros p) :
    Summable fun i => 1 / (1+(stripInv (p i)).re^2) := by
  classical
  let f := parameter p hp
  refine summable_of_sum_range_le
    (c := ∑' s : XiZeros, (XiOrder s : ℝ) / (1+s.val.re^2)) (fun _ => by positivity) ?_
  intro n
  refine le_trans ?_ (summable_orders.sum_le_tsum ((Finset.range n).image f) (fun _ _ => by positivity))
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := (Finset.range n).image f)
    (fun _ h => Finset.mem_image_of_mem f h)]
  apply Finset.sum_le_sum
  intro z _
  let S := (Finset.range n).filter (fun i => f i = z)
  have hcard : S.card ≤ XiOrder z := by
    have hz : |z.val.im| < 1 := (Xi_strip _ z.property).trans_lt (by norm_num)
    refine le_trans ?_ ((hp _ hz).1 n)
    rw [count, Finset.sum_boole, Nat.cast_id]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rw [← he]
    exact stripB_stripInv (p i).property
  calc
    _ = ∑ _i ∈ S, 1 / (1+z.val.re^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← (Finset.mem_filter.mp hi).2]
      rfl
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem summable_basis_square (hp : ListsZeros p) (hv : 1 < v.im) :
    Summable fun n => ‖(resolvent_symbol hv).L (basis p hp n)‖^2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((summable_nodes p hp).mul_left (squareConstant v))
  intro n
  rw [← mul_div_assoc, mul_one]
  exact basis_decay p hp hv n

/-- Pull the coefficient basis back to the original translation quotient. -/
def quotientBasis (hp : ListsZeros p) : HilbertBasis ℕ ℂ (Y Theta.K) :=
  ⟨Compression.unitary.trans (basis p hp).repr⟩

theorem quotientBasis_apply (hp : ListsZeros p) (n : ℕ) :
    Compression.unitary (quotientBasis p hp n) = basis p hp n :=
  Compression.unitary.apply_symm_apply _

theorem norm_D_basis (hp : ListsZeros p) (hv : 1 < v.im) (n : ℕ) :
    ‖D Theta.K v hv (quotientBasis p hp n)‖ =
      ‖(resolvent_symbol hv).L (basis p hp n)‖ := by
  rw [← Compression.unitary.norm_map (D _ _ _ _), unitary_D, quotientBasis_apply]

theorem hilbertSchmidt_D (hp : ListsZeros p) (hv : 1 < v.im) :
    Summable fun n => ‖D Theta.K v hv (quotientBasis p hp n)‖^2 := by
  simp_rw [norm_D_basis]
  exact summable_basis_square p hp hv

#check parameter
#print axioms parameter
#check summable_nodes
#print axioms summable_nodes
#check summable_basis_square
#print axioms summable_basis_square
#check quotientBasis
#print axioms quotientBasis
#check quotientBasis_apply
#print axioms quotientBasis_apply
#check norm_D_basis
#print axioms norm_D_basis
#check hilbertSchmidt_D
#print axioms hilbertSchmidt_D

section Truncation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis ℕ ℂ E) (A : E →L[ℂ] E)

private def trunc (s : Finset ℕ) : E →L[ℂ] E :=
  ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (A (b i))

private theorem trunc_apply (s : Finset ℕ) (x : E) :
    trunc b A s x = ∑ i ∈ s, inner ℂ (b i) x • A (b i) := by
  simp only [trunc, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private theorem trunc_compact (s : Finset ℕ) : IsCompactOperator (trunc b A s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [trunc, Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [trunc, Finset.sum_insert hi]
    have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (b i))).clm_comp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (A (b i)))
    exact h.add ih

private theorem trunc_pointwise (x : E) :
    Tendsto (fun s => trunc b A s x) atTop (𝓝 (A x)) := by
  have h := (b.hasSum_repr x).mapL A
  simp only [map_smul, HilbertBasis.repr_apply_apply] at h
  simp only [trunc_apply]
  exact h

private theorem trunc_bound (s : Finset ℕ) (x : E) :
    ‖trunc b A s x‖ ≤ Real.sqrt (∑ i ∈ s, ‖A (b i)‖^2) * ‖x‖ := by
  rw [trunc_apply, mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt s (fun i => ‖inner ℂ (b i) x‖)
    (fun i => ‖A (b i)‖)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt (b.orthonormal.sum_inner_products_le x)).trans_eq
    (Real.sqrt_sq (norm_nonneg _))

private theorem trunc_error (hs : Summable fun i => ‖A (b i)‖^2) (s : Finset ℕ) :
    ‖trunc b A s - A‖ ≤ Real.sqrt ((∑' i, ‖A (b i)‖^2) - ∑ i ∈ s, ‖A (b i)‖^2) := by
  rw [norm_sub_rev]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  refine le_of_tendsto (((trunc_pointwise b A x).sub_const (trunc b A s x)).norm) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have he : trunc b A t - trunc b A s = trunc b A (t \ s) := by
    unfold trunc
    rw [Finset.sum_sdiff_eq_sub ht]
  rw [← sub_apply, he]
  refine (trunc_bound b A _ _).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt ?_) (norm_nonneg _))
  rw [Finset.sum_sdiff_eq_sub ht]
  exact sub_le_sub (hs.sum_le_tsum t (fun _ _ => sq_nonneg _)) le_rfl

theorem compact_of_square_summable [CompleteSpace E]
    (hs : Summable fun i => ‖A (b i)‖^2) : IsCompactOperator A := by
  have h : Tendsto (trunc b A) atTop (𝓝 A) := by
    have ht := ((show Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ‖A (b i)‖^2) atTop _
      from hs.hasSum).const_sub (∑' i, ‖A (b i)‖^2)).sqrt
    rw [sub_self, Real.sqrt_zero] at ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (trunc_error b A hs) ht)
  exact isCompactOperator_of_tendsto h (Eventually.of_forall (trunc_compact b A))

end Truncation

/-- Compactness of the actual quotient resolvent throughout the upper half-plane
above the strip. -/
theorem compact_D (hv : 1 < v.im) : IsCompactOperator (D Theta.K v hv) :=
  compact_of_square_summable (quotientBasis Enumerate.nodes Enumerate.nodes_spec) _
    (hilbertSchmidt_D _ Enumerate.nodes_spec hv)

#check compact_of_square_summable
#print axioms compact_of_square_summable
#check compact_D
#print axioms compact_D

end HilbertPolya.Spectral.Translation.Blaschke
