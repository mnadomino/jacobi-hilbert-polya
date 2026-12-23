import Spectral.PrimeWeighted
import Spectral.PrimeHarmonic

/-! The signed harmonic average at inclusive cutoffs. -/

set_option autoImplicit false

namespace HilbertPolya.Spectral.PrimeBands.Dilation

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta

private theorem sum_log_floor {y : ℝ} (hy : 0 ≤ y) :
    (∑ d ∈ Ioc 0 ⌊y⌋₊, Real.log (d : ℝ)) =
      ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * (⌊y / (d : ℝ)⌋₊ : ℝ) := by
  have hz (z : ℝ) : T (ζ : ArithmeticFunction ℝ) (fun _ => 1) z = ⌊z⌋₊ := by
    calc
      _ = ∑ _ ∈ Ioc 0 ⌊z⌋₊, (1 : ℝ) := by
        apply sum_congr rfl
        intro d hd
        simp [natCoe_apply, zeta_apply, (mem_Ioc.mp hd).1.ne']
      _ = _ := by simp
  calc
    _ = T log (fun _ => 1) y := by simp [T, log_apply]
    _ = T Λ (T ζ (fun _ => 1)) y := by rw [← convolution _ _ _ hy, vonMangoldt_mul_zeta]
    _ = _ := by simp only [← hz, T]

private theorem sum_psi_min {y : ℝ} {K : ℕ} (hy : 0 ≤ y) :
    (∑ k ∈ Ioc 0 K, psi (y/k)) =
      ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * (min K ⌊y / (d : ℝ)⌋₊ : ℕ) := by
  calc
    _ = ∑ k ∈ Ioc 0 K, ∑ d ∈ Ioc 0 ⌊y⌋₊, if (k : ℝ)*d ≤ y then Λ d else 0 := by
      apply sum_congr rfl
      intro k hk
      have hp : (0 : ℝ) < k := by exact_mod_cast (mem_Ioc.mp hk).1
      have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Ioc.mp hk).1
      rw [psi, ← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Ioc, Nat.le_floor_iff hy,
        Nat.le_floor_iff (div_nonneg hy hp.le), le_div_iff₀ hp]
      constructor
      · rintro ⟨hd, hdy⟩
        rw [mul_comm] at hdy
        exact ⟨⟨hd, (le_mul_of_one_le_left (Nat.cast_nonneg _) h₁).trans hdy⟩, hdy⟩
      · rintro ⟨⟨hd, _⟩, hdy⟩
        exact ⟨hd, by rwa [mul_comm]⟩
    _ = ∑ d ∈ Ioc 0 ⌊y⌋₊, ∑ k ∈ Ioc 0 K, if (k : ℝ)*d ≤ y then Λ d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hp : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      have hs : (Ioc 0 K).filter (fun k : ℕ => (k : ℝ)*d ≤ y) = Ioc 0 (min K ⌊y / (d : ℝ)⌋₊) := by
        ext k
        simp only [mem_filter, mem_Ioc, le_min_iff, Nat.le_floor_iff (div_nonneg hy hp.le),
          le_div_iff₀ hp]
        tauto
      rw [← sum_filter, hs]
      simp [mul_comm]

private theorem sum_psi_cut {y : ℝ} {K : ℕ} (hK : 1 ≤ K) (hy : (K : ℝ) ≤ y) :
    (∑ d ∈ Ioc 0 ⌊y⌋₊, Real.log (d : ℝ)) - (∑ k ∈ Ioc 0 K, psi (y/k)) =
      ∑ d ∈ Ioc 0 ⌊y / (K : ℝ)⌋₊, Λ d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - K) := by
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℝ) < K := by linarith
  have hy₀ : 0 ≤ y := by linarith
  have hs : (Ioc 0 ⌊y⌋₊).filter (fun d => d ≤ ⌊y / (K : ℝ)⌋₊) = Ioc 0 ⌊y / (K : ℝ)⌋₊ := by
    ext d
    simp only [mem_filter, mem_Ioc]
    have hm := Nat.floor_mono (div_le_self hy₀ hK₁)
    omega
  rw [sum_log_floor hy₀, sum_psi_min hy₀, ← sum_sub_distrib, ← hs, sum_filter]
  apply sum_congr rfl
  intro d hd
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
  have he : K ≤ ⌊y / (d : ℝ)⌋₊ ↔ d ≤ ⌊y / (K : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg hy₀ hd₀.le), Nat.le_floor_iff (div_nonneg hy₀ hp.le),
      le_div_iff₀ hd₀, le_div_iff₀ hp, mul_comm (K : ℝ)]
  by_cases hh : d ≤ ⌊y / (K : ℝ)⌋₊
  · rw [min_eq_left (he.mpr hh)]
    simp only [hh, ite_true]
    ring
  · rw [min_eq_right (le_of_not_ge (mt he.mp hh))]
    simp [hh]

theorem signed_bound {y : ℝ} {K : ℕ} (hK : 1 ≤ K) (hy : (K : ℝ) ≤ y) :
    |∑ k ∈ Finset.Ioc 0 K, error (y/k) / (y/k) / k| ≤ 24 := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKp : (0 : ℝ) < K := by linarith
  have hy₁ : 1 ≤ y := hKr.trans hy
  have hyp : 0 < y := by linarith
  let z : ℝ := y/K
  have hz : 1 ≤ z := (one_le_div hKp).mpr hy
  let S := ∑ k ∈ Ioc 0 K, psi (y/k)
  let B := ∑ d ∈ Ioc 0 ⌊y⌋₊, Real.log (d : ℝ)
  let H := ∑ k ∈ Ioc 0 K, (k : ℝ)⁻¹
  let G := ∑ d ∈ Ioc 0 ⌊z⌋₊, Λ d * (y / (d : ℝ) - (⌊y / (d : ℝ)⌋₊ : ℝ))
  have hcut := sum_psi_cut hK hy
  change B - S = ∑ d ∈ Ioc 0 ⌊z⌋₊, Λ d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - K) at hcut
  have hdecomp : S = B - y * PrimeWeighted.weighted z + (K : ℝ) * psi z + G := by
    have hs : y * PrimeWeighted.weighted z - (K : ℝ) * psi z - G =
        ∑ d ∈ Ioc 0 ⌊z⌋₊, Λ d * ((⌊y / (d : ℝ)⌋₊ : ℝ) - K) := by
      unfold PrimeWeighted.weighted psi G
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d _
      ring
    linarith only [hcut, hs]
  have hG₀ : 0 ≤ G := by
    apply sum_nonneg
    intro d _
    exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))
  have hG₁ : G ≤ 6*y := by
    have h : G ≤ psi z := by
      apply sum_le_sum
      intro d _
      exact mul_le_of_le_one_right vonMangoldt_nonneg (by linarith [Nat.lt_floor_add_one (y/(d : ℝ))])
    exact h.trans ((PrimeChebyshev.psi_le_six hz).trans (by
      have hh : z ≤ y := div_le_self hyp.le hKr
      linarith))
  have hP₀ : 0 ≤ (K : ℝ) * psi z :=
    mul_nonneg hKp.le (sum_nonneg fun _ _ => vonMangoldt_nonneg)
  have hP₁ : (K : ℝ) * psi z ≤ 6*y := by
    calc
      _ ≤ (K : ℝ) * (6*z) := mul_le_mul_of_nonneg_left (PrimeChebyshev.psi_le_six hz) hKp.le
      _ = 6*y := by dsimp [z]; field_simp
  have hF : |B - y * Real.log y| ≤ 2*y := by
    have h₁ : |B - y * Real.log y + y| ≤ 1 + Real.log y := PrimeFactorial.abs_sum_log_sub hy₁
    have h₂ := abs_sub (B - y * Real.log y + y) y
    rw [add_sub_cancel_right, abs_of_nonneg hyp.le] at h₂
    linarith [Real.log_le_sub_one_of_pos hyp]
  have hM : |y * (PrimeWeighted.weighted z - Real.log z)| ≤ 8*y := by
    rw [abs_mul, abs_of_nonneg hyp.le, mul_comm (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left (PrimeWeighted.weighted_error hz) hyp.le
  have hH : |H - Real.log K| ≤ 2 := by
    have hh := PrimeHarmonic.centered hKr
    simp only [Nat.floor_natCast] at hh
    change |H - Real.log K - Real.eulerMascheroniConstant| ≤ (K : ℝ)⁻¹ at hh
    have hc := PrimeHarmonic.correction_constant_bounds
    have hi := inv_le_one_of_one_le₀ hKr
    have ha := abs_add_le (H - Real.log K - Real.eulerMascheroniConstant)
      Real.eulerMascheroniConstant
    rw [sub_add_cancel, abs_of_nonneg (by linarith [hc.1] : 0 ≤ Real.eulerMascheroniConstant)] at ha
    linarith [hc.2]
  have hHy : |y * (H - Real.log K)| ≤ 2*y := by
    rw [abs_mul, abs_of_nonneg hyp.le, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hH hyp.le
  have hnorm : (∑ k ∈ Ioc 0 K, error (y/k) / (y/k) / k) = (S - y*H)/y := by
    have heq : (∑ k ∈ Ioc 0 K, error (y/k) / (y/k) / k) =
        ∑ k ∈ Ioc 0 K, (psi (y/k)/y - (k : ℝ)⁻¹) := by
      apply sum_congr rfl
      intro k hk
      have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hk).1.ne'
      unfold error
      field_simp
    rw [heq, sum_sub_distrib, sub_div, mul_div_cancel_left₀ _ hyp.ne']
    simp only [S, H, div_eq_mul_inv, sum_mul]
  have hre : S - y*H = (B - y * Real.log y) - y * (PrimeWeighted.weighted z - Real.log z) +
      (K : ℝ) * psi z + G - y * (H - Real.log K) := by
    rw [hdecomp, show Real.log z = Real.log y - Real.log K from Real.log_div hyp.ne' hKp.ne']
    ring
  rw [hnorm, abs_div, abs_of_nonneg hyp.le, div_le_iff₀ hyp]
  rw [hre, abs_le]
  obtain ⟨hF₀,hF₁⟩ := abs_le.mp hF
  obtain ⟨hM₀,hM₁⟩ := abs_le.mp hM
  obtain ⟨hH₀,hH₁⟩ := abs_le.mp hHy
  constructor <;> linarith

#check signed_bound
#print axioms signed_bound

end HilbertPolya.Spectral.PrimeBands.Dilation
