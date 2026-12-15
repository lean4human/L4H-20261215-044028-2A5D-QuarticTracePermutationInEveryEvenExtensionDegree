import Target

private theorem FK.pow_trace {K : Type} [Field K] [CharP K 2]
    (q j k : ℕ) (x : K) :
    fernandoKousikTrace q j x ^ (2 ^ k) =
      fernandoKousikTrace q j (x ^ (2 ^ k)) := by
  unfold fernandoKousikTrace
  change iterateFrobenius K 2 k (∑ i ∈ Finset.range j, x ^ (q ^ i)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [iterateFrobenius_def, ← pow_mul, ← pow_mul, mul_comm (q ^ i)]

private theorem FK.trace_succ {K : Type} [Field K]
    (q j : ℕ) (x : K) :
    fernandoKousikTrace q (j + 1) x =
      fernandoKousikTrace q j x + x ^ (q ^ j) :=
  Finset.sum_range_succ _ _

private theorem FK.shift_sum {K : Type} [Field K]
    (q i j : ℕ) (x : K) :
    fernandoKousikTrace q (i + j) x =
      fernandoKousikTrace q i x + fernandoKousikTrace q j (x ^ (q ^ i)) := by
  unfold fernandoKousikTrace
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add, pow_mul]

private theorem FK.trace_scale {K : Type} [Field K]
    (j : ℕ) (a x : K) (ha : a ^ 4 = a) :
    fernandoKousikTrace 4 j (a * x) = a * fernandoKousikTrace 4 j x := by
  unfold fernandoKousikTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  have h (i : ℕ) : a ^ (4 ^ i) = a := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ha]
  intro i _
  rw [mul_pow, h]

private theorem FK.fixed_trace {K : Type} [Field K] [CharP K 2]
    (e : ℕ) (x : K) (hx : x ^ (4 ^ e) = x) :
    fernandoKousikTrace 4 e x ^ 4 = fernandoKousikTrace 4 e x := by
  have h := FK.shift_sum 4 1 e x
  rw [show 1 + e = e + 1 by omega, FK.trace_succ, hx,
    show fernandoKousikTrace 4 1 x = x by simp [fernandoKousikTrace]] at h
  have hp := FK.pow_trace 4 e 2 x
  change fernandoKousikTrace 4 e x ^ 4 = fernandoKousikTrace 4 e (x ^ 4) at hp
  rw [hp]
  exact add_left_cancel (h.symm.trans (add_comm _ _))

private theorem FK.binary_trace {K : Type} [Field K] [CharP K 2]
    (j : ℕ) (x : K) :
    fernandoKousikTrace 2 (2 * j + 1) x =
      x + fernandoKousikTrace 4 j x ^ 2 + fernandoKousikTrace 4 j x ^ 4 := by
  induction j with
  | zero => simp [fernandoKousikTrace]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by omega,
      FK.trace_succ, FK.trace_succ, ih, FK.trace_succ]
    have hs : (x ^ (4 ^ j)) ^ 2 = x ^ (2 ^ (2 * j + 1)) := by
      rw [← pow_mul (a := x), pow_add, pow_mul 2 2 j]
      rfl
    have hq : (x ^ (4 ^ j)) ^ 4 = x ^ (2 ^ (2 * j + 2)) := by
      rw [← pow_mul (a := x), pow_add, pow_mul 2 2 j]
      rfl
    have hadd2 := add_pow_char (fernandoKousikTrace 4 j x) (x ^ (4 ^ j)) 2
    have hadd4 := add_pow_char_pow (fernandoKousikTrace 4 j x) (x ^ (4 ^ j)) 2 2
    norm_num only at hadd4
    rw [hadd2, hadd4, ← hs, ← hq]
    ring

private theorem FK.binary_inj {K : Type} [Field K] [CharP K 2]
    (m : ℕ) (hm : 0 < m) (hcycle : ∀ x : K, x ^ (2 ^ (4 * m)) = x) :
    Function.Injective (fernandoKousikTrace 2 (2 * m - 1) : K → K) := by
  intro x y heq
  let d := x - y
  have hd : fernandoKousikTrace 2 (2 * m - 1) d = 0 := by
    have hsub (i : ℕ) : d ^ (2 ^ i) = x ^ (2 ^ i) - y ^ (2 ^ i) := by
      change iterateFrobenius K 2 i (x - y) = _
      exact map_sub (iterateFrobenius K 2 i) x y
    simpa [fernandoKousikTrace, hsub, Finset.sum_sub_distrib] using sub_eq_zero.mpr heq
  have hstep := FK.shift_sum 2 1 (2 * m - 1) d
  rw [Nat.add_comm 1, FK.trace_succ, hd, zero_add,
    show fernandoKousikTrace 2 1 d = d by simp [fernandoKousikTrace]] at hstep
  have hp := FK.pow_trace 2 (2 * m - 1) 1 d
  change fernandoKousikTrace 2 (2 * m - 1) d ^ 2 =
    fernandoKousikTrace 2 (2 * m - 1) (d ^ 2) at hp
  rw [pow_one (2 : ℕ), ← hp, hd, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hstep
  have hdouble : d ^ (2 ^ ((2 * m - 1) + (2 * m - 1))) = d := by
    rw [pow_add, pow_mul, hstep, hstep]
  have hfour : d ^ 4 = d := by
    have hh := hcycle d
    rw [show 4 * m = ((2 * m - 1) + (2 * m - 1)) + 2 by omega,
      pow_add, pow_mul, hdouble] at hh
    exact hh
  have hEvenPow (j : ℕ) : d ^ (2 ^ (2 * j)) = d := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, pow_mul, ih]
      exact hfour
  have htwo : d ^ 2 = d := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, pow_add, pow_mul, hEvenPow] at hstep
    exact hstep
  have hall (i : ℕ) : d ^ (2 ^ i) = d := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, htwo]
  have hcast : ((2 * m - 1 : ℕ) : K) = 1 := by
    rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul]
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    simp [htwo]
  rw [fernandoKousikTrace, Finset.sum_congr rfl (fun i _ => hall i),
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, hcast, one_smul] at hd
  exact sub_eq_zero.mp hd

private def FK.traceHom (K : Type) [Field K] [CharP K 2] (e : ℕ) : K →+ K :=
  ∑ i ∈ Finset.range e, (iterateFrobenius K 2 (2 * i)).toAddMonoidHom

private theorem FK.traceHom_apply {K : Type} [Field K] [CharP K 2] (e : ℕ) (x : K) :
    FK.traceHom K e x = fernandoKousikTrace 4 e x := by
  unfold FK.traceHom fernandoKousikTrace
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [iterateFrobenius_def, pow_mul]

private theorem FK.trace_of_binary {K : Type} [Field K] [CharP K 2] (e j : ℕ) (x : K) :
    fernandoKousikTrace 4 e (fernandoKousikTrace 2 j x) =
      fernandoKousikTrace 2 j (fernandoKousikTrace 4 e x) := by
  rw [← FK.traceHom_apply]
  unfold fernandoKousikTrace
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [FK.traceHom_apply]
    exact (FK.pow_trace 4 e i x).symm

private theorem FK.odd_trace_one {K : Type} [Field K] [CharP K 2] (m : ℕ) (hm : 0 < m) :
    fernandoKousikTrace 2 (2 * m - 1) (1 : K) = 1 := by
  simp only [fernandoKousikTrace, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one]
  rw [show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.cast_add, Nat.cast_mul]
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  simp [htwo]

private theorem FK.expression {K : Type} [Field K] [CharP K 2]
    [DecidableEq K] (e m : ℕ) (hm : 0 < m) (he : e = 2 * m)
    (x : K) (hx : x ^ (4 ^ e) = x) :
    let a := fernandoKousikTrace 4 (m - 1) x
    let t := fernandoKousikTrace 4 e x
    let z := x ^ (4 ^ (e - 1))
    fernandoKousikQuestionSixSix e x =
      if t = 0 then z ^ 2 else t * x + a ^ 2 + t * a ^ 4 + t ^ 2 := by
  let a := fernandoKousikTrace 4 (m - 1) x
  let t := fernandoKousikTrace 4 e x
  let z := x ^ (4 ^ (e - 1))
  change fernandoKousikQuestionSixSix e x =
    if t = 0 then z ^ 2 else t * x + a ^ 2 + t * a ^ 4 + t ^ 2
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have ht : t ^ 4 = t := FK.fixed_trace e x hx
  have hpred : fernandoKousikTrace 4 (e - 1) x = t + z := by
    have h := FK.trace_succ 4 (e - 1) x
    rw [show e - 1 + 1 = e by omega] at h
    change t = fernandoKousikTrace 4 (e - 1) x + z at h
    linear_combination -h - z * htwo
  have hlong : fernandoKousikTrace 4 (3 * m - 1) x = t + a := by
    rw [show 3 * m - 1 = e + (m - 1) by omega, FK.shift_sum, hx]
  have hz : z ^ 4 = x := by
    dsimp only [z]
    rw [← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega, hx]
  have hshort : fernandoKousikTrace 4 m x ^ (4 ^ (e - 1)) = z + a := by
    have hp := FK.pow_trace 4 m (2 * (e - 1)) x
    simp only [pow_mul, Nat.reducePow] at hp
    rw [hp, show m = 1 + (m - 1) by omega, FK.shift_sum,
      show fernandoKousikTrace 4 1 z = z by simp [fernandoKousikTrace],
      show (4 : ℕ) ^ 1 = 4 by decide, hz]
  unfold fernandoKousikQuestionSixSix
  dsimp only
  rw [show e / 2 = m by omega, hpred, hlong, mul_comm 2 (4 ^ (e - 1)), pow_mul, hshort]
  change a ^ 2 + (z + a) ^ 2 + t * (t + a) + x * t +
    t * (t + z) ^ 2 * a ^ 2 + t * (t + a) +
      t * (t + a) ^ 2 * (a ^ 2 + (t + z) ^ 2) = _
  by_cases hzero : t = 0
  · simp only [hzero, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
    rw [add_pow_char z a 2]
    linear_combination a ^ 2 * htwo
  · have hcub : t ^ 3 = 1 := by
      apply mul_right_cancel₀ hzero
      simpa [← pow_succ] using ht
    simp only [hzero, ↓reduceIte]
    rw [add_pow_char z a 2, add_pow_char t z 2, add_pow_char t a 2]
    linear_combination (z ^ 2 + a ^ 2 + t ^ 2) * hcub +
      (a ^ 2 + t ^ 2 + a * t + z ^ 2 + t * a ^ 2 * (t ^ 2 + z ^ 2)) * htwo

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro K fieldK fintypeK e he hEven hcard
  obtain ⟨m, hm⟩ := hEven
  have heq : e = 2 * m := by omega
  have hmpos : 0 < m := by omega
  have hchar : ringChar K = 2 := by
    apply (FiniteField.even_card_iff_char_two (F := K)).mpr
    rw [hcard, ← Nat.even_iff]
    exact (by decide : Even 4).pow_of_ne_zero (by omega)
  let : CharP K 2 := ringChar.of_eq hchar
  have hcycle (x : K) : x ^ (4 ^ e) = x := by
    simpa only [← hcard] using FiniteField.pow_card x
  have hcycleBinary (x : K) : x ^ (2 ^ (4 * m)) = x := by
    rw [show 4 * m = 2 * e by omega, pow_mul]
    exact hcycle x
  let T := fernandoKousikTrace (K := K) 4 e
  let A := fernandoKousikTrace (K := K) 4 (m - 1)
  let D := fernandoKousikTrace (K := K) 2 (2 * m - 1)
  let F := fernandoKousikQuestionSixSix (K := K) e
  have hD : Function.Injective D := FK.binary_inj m hmpos hcycleBinary
  have hT (x : K) : T x ^ 4 = T x := FK.fixed_trace e x (hcycle x)
  have hTscale (r x : K) (hr : r ^ 4 = r) : T (r * x) = r * T x :=
    FK.trace_scale e r x hr
  have hTadd (x y : K) : T (x + y) = T x + T y := by
    simp only [T, ← FK.traceHom_apply, map_add]
  have hTOne : T 1 = 0 := by
    have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
    simp [T, fernandoKousikTrace, nsmul_eq_mul, heq, htwo]
  have hzero (x : K) (hx : T x = 0) : F x = (x ^ (4 ^ (e - 1))) ^ 2 := by
    have h := FK.expression e m hmpos heq x (hcycle x)
    change F x = if T x = 0 then (x ^ (4 ^ (e - 1))) ^ 2
      else T x * x + A x ^ 2 + T x * A x ^ 4 + T x ^ 2 at h
    simpa only [hx, ↓reduceIte] using h
  have hnonzero (x : K) (hx : T x ≠ 0) :
      F x = T x ^ 2 * (D (x / T x) + 1) := by
    have h := FK.expression e m hmpos heq x (hcycle x)
    change F x = if T x = 0 then (x ^ (4 ^ (e - 1))) ^ 2
      else T x * x + A x ^ 2 + T x * A x ^ 4 + T x ^ 2 at h
    simp only [hx, ↓reduceIte] at h
    have hD' (y : K) : D y = y + A y ^ 2 + A y ^ 4 := by
      have h := FK.binary_trace (m - 1) y
      rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega] at h
      exact h
    have hr : T x * (x / T x) = x := by field_simp
    have ha : T x * A (x / T x) = A x := by
      rw [← FK.trace_scale (m - 1) _ _ (hT x), hr]
    rw [h, hD', ← ha]
    linear_combination -T x * hr + A (x / T x) ^ 4 * T x * hT x
  have htraceF (x : K) : T (F x) = T x ^ 2 := by
    by_cases hx : T x = 0
    · rw [hzero x hx]
      have hp := FK.pow_trace 4 e (2 * (e - 1) + 1) x
      simp only [pow_add, pow_mul, Nat.reducePow] at hp
      change (T x ^ (4 ^ (e - 1))) ^ 2 = T ((x ^ (4 ^ (e - 1))) ^ 2) at hp
      rw [← hp, hx, zero_pow (pow_ne_zero _ (by decide : (4 : ℕ) ≠ 0))]
    · have hfixed : (T x ^ 2) ^ 4 = T x ^ 2 := by
        rw [← pow_mul, mul_comm (2 : ℕ), pow_mul, hT]
      have hnormalize : T (x / T x) = 1 := by
        have h := hTscale (T x) (x / T x) (hT x)
        rw [show T x * (x / T x) = x by field_simp] at h
        apply mul_left_cancel₀ hx
        simpa only [mul_one] using h.symm
      have hcomm (a : K) : T (D a) = D (T a) :=
        FK.trace_of_binary e (2 * m - 1) a
      have hDOne : D 1 = 1 := FK.odd_trace_one m hmpos
      rw [hnonzero x hx, hTscale _ _ hfixed, hTadd, hcomm, hnormalize, hDOne, hTOne,
        add_zero, mul_one]
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  have hsquare : Function.Injective (fun z : K => z ^ 2) :=
    (frobenius K 2).injective
  change F x = F y at hxy
  have hsame : T x = T y := hsquare (by
    change T x ^ 2 = T y ^ 2
    rw [← htraceF x, ← htraceF y, hxy])
  by_cases hx : T x = 0
  · have hy : T y = 0 := hsame.symm.trans hx
    have hp := hsquare (by simpa only [hzero x hx, hzero y hy] using hxy)
    have hroot (z : K) : (z ^ (4 ^ (e - 1))) ^ 4 = z := by
      rw [← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega, hcycle]
    have hz := congrArg (fun z : K => z ^ 4) hp
    change (x ^ (4 ^ (e - 1))) ^ 4 = (y ^ (4 ^ (e - 1))) ^ 4 at hz
    simpa only [hroot] using hz
  · have hy : T y ≠ 0 := hsame ▸ hx
    rw [hnonzero x hx, hnonzero y hy, ← hsame] at hxy
    have hg := add_right_cancel (mul_left_cancel₀ (pow_ne_zero 2 hx) hxy)
    exact (div_left_inj' hx).mp (hD hg)
