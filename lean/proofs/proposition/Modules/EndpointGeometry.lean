import Target

open Filter
open scoped Topology

namespace EndpointGeometry

private theorem edge_sq (ell : ℝ) (j : ℕ) :
    cauchyEndpointEdge ell j ^ 2 = Real.exp (-(j : ℝ) * ell) := by
  rw [cauchyEndpointEdge, pow_two, ← Real.exp_add]
  congr 1
  ring

theorem select_cut :
    ∃ A₀ : ℝ, 1 < A₀ ∧
      ∀ (A ell : ℝ) (n : ℕ), A₀ ≤ A → 0 < ell → ell ≤ 1 →
        (n = ⌊(Real.log A - Real.log 2) / ell⌋₊ ∨ n = ⌊Real.log A / ell⌋₊) →
        ∃ j : ℕ, j < n ∧
          (let h := Real.sqrt (Real.log (Real.exp 1 * A) / A)
           let edge := cauchyEndpointEdge ell j
           let m := A * edge ^ 2 / 4
           let M := A * (1 - edge ^ 2) / 4
           10 * h ≤ edge ∧ cauchyEndpointEdge ell (j + 1) < 10 * h ∧
             0 < m ∧ m ≤ M) := by
  have hlimLog : Tendsto (fun A : ℝ => Real.log A / A) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlimConst : Tendsto (fun A : ℝ => 1 / A) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun A : ℝ => A⁻¹) atTop (𝓝 0))
  have hlim : Tendsto (fun A : ℝ => 100 * ((1 + Real.log A) / A)) atTop (𝓝 0) := by
    simp only [add_div]
    simpa using (hlimConst.add hlimLog).const_mul 100
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (hlim.eventually_lt_const (show 0 < (2 * Real.exp 1)⁻¹ by positivity))
  refine ⟨max 2 B, lt_of_lt_of_le (by norm_num) (le_max_left ..), ?_⟩
  intro A ell n hA hell hell₁ hn
  have hA₂ : 2 ≤ A := (le_max_left ..).trans hA
  have hApos : 0 < A := by linarith
  have hlog : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have he₄ : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  let h := Real.sqrt (Real.log (Real.exp 1 * A) / A)
  have hh : (10 * h) ^ 2 = 100 * ((1 + Real.log A) / A) := by
    dsimp [h]
    rw [Real.log_mul (Real.exp_pos _).ne' hApos.ne', Real.log_exp,
      mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hsmall := hB A ((le_max_right ..).trans hA)
  rw [← hh] at hsmall
  have hsmall' : (10 * h) ^ 2 * Real.exp 1 < 1 / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * Real.exp 1 by positivity)).mp
      (show (10 * h) ^ 2 < 1 / (2 * Real.exp 1) by simpa only [one_div] using hsmall)
    linarith only [h]
  have hcenter : 10 * h ≤ cauchyEndpointEdge ell 0 := by
    simp [cauchyEndpointEdge]
    by_contra! hcontra
    have hsq : 1 < (10 * h) ^ 2 := by nlinarith only [hcontra, sq_nonneg (10 * h - 1)]
    nlinarith only [hsmall', mul_lt_mul_of_pos_right hsq (Real.exp_pos 1), he]
  have hnlog : Real.log A - Real.log 2 < ((n : ℝ) + 1) * ell := by
    rcases hn with rfl | rfl
    · exact (div_lt_iff₀ hell).mp (Nat.lt_floor_add_one _)
    · exact (sub_le_self _ (Real.log_nonneg (by norm_num))).trans_lt
        ((div_lt_iff₀ hell).mp (Nat.lt_floor_add_one _))
  have hlast : cauchyEndpointEdge ell n < 10 * h := by
    have hbound : cauchyEndpointEdge ell n ^ 2 < 2 * Real.exp 1 / A := by
      rw [edge_sq, ← Real.exp_log hApos, ← Real.exp_log (by norm_num : 0 < (2 : ℝ)),
        ← Real.exp_add, ← Real.exp_sub]
      exact Real.exp_lt_exp.mpr (by linarith only [hnlog, hell₁])
    have hthreshold : 2 * Real.exp 1 / A < (10 * h) ^ 2 := by
      rw [hh, ← mul_div_assoc]
      exact (div_lt_div_iff_of_pos_right hApos).mpr (by linarith only [he₄, hlog])
    apply (sq_lt_sq₀ (Real.exp_pos _).le (by dsimp [h]; positivity)).mp
    exact hbound.trans hthreshold
  have hex : ∃ k, cauchyEndpointEdge ell k < 10 * h := ⟨n, hlast⟩
  let k := Nat.find hex
  have hk : cauchyEndpointEdge ell k < 10 * h := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex hlast
  have hkpos : 0 < k := by
    by_contra! hkzero
    have : k = 0 := by omega
    rw [this] at hk
    exact hk.not_ge hcenter
  let j := k - 1
  have hjk : j + 1 = k := by dsimp [j]; omega
  have hhigh : 10 * h ≤ cauchyEndpointEdge ell j := by
    exact le_of_not_gt (Nat.find_min (m := j) hex (by dsimp [j]; omega))
  refine ⟨j, by dsimp [j]; omega, hhigh, hjk ▸ hk, ?_, ?_⟩
  · dsimp [cauchyEndpointEdge]
    positivity
  · have hedge : cauchyEndpointEdge ell j ^ 2 =
        cauchyEndpointEdge ell (j + 1) ^ 2 * Real.exp ell := by
      simp only [edge_sq, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hnext : cauchyEndpointEdge ell (j + 1) < 10 * h := by rwa [hjk]
    have hsq := (sq_lt_sq₀ (Real.exp_pos _).le (by dsimp [h]; positivity)).mpr hnext
    have hedgebound : cauchyEndpointEdge ell j ^ 2 < 1 / 2 := by
      rw [hedge]
      calc
        _ < (10 * h) ^ 2 * Real.exp ell := mul_lt_mul_of_pos_right hsq (Real.exp_pos _)
        _ ≤ (10 * h) ^ 2 * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hell₁) (sq_nonneg _)
        _ < _ := hsmall'
    have h := mul_le_mul_of_nonneg_left (show cauchyEndpointEdge ell j ^ 2 ≤
      1 - cauchyEndpointEdge ell j ^ 2 by linarith) hApos.le
    nlinarith only [h]

end EndpointGeometry
