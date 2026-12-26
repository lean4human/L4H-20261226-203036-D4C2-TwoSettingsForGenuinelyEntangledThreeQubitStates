import Target

private abbrev Site3 := Fin 3
private abbrev Word3 := Site3 → Fin 2
private abbrev Cut3 := {S : Finset Site3 // S.Nonempty ∧ (Finset.univ \ S).Nonempty}
private abbrev Block3 (S : Finset Site3) := {i : Site3 // i ∈ S}
private abbrev BlockWord3 (S : Finset Site3) := Block3 S → Fin 2

private def restrict3 (S : Finset Site3) (a : Word3) (i : Block3 S) : Fin 2 := a i.1

private def nonsignaling3 (S : Finset Site3) (r : BlockWord3 S → BlockWord3 S → ℝ) : Prop :=
  (∀ x a, 0 ≤ r x a) ∧
  (∀ x, (∑ a : BlockWord3 S, r x a) = 1) ∧
  (∀ (T : Finset (Block3 S)) (x y b : BlockWord3 S),
    (∀ i ∈ T, x i = y i) →
    (∑ a : BlockWord3 S, if T.filter (fun i => a i = b i) = T then r x a else 0) =
      ∑ a : BlockWord3 S, if T.filter (fun i => a i = b i) = T then r y a else 0)

private def ns2_3 (p : Word3 → Word3 → ℝ) : Prop :=
  ∃ (count : ℕ) (weight : Fin count → ℝ) (cut : Fin count → Cut3)
    (left : (h : Fin count) → BlockWord3 (cut h).1 → BlockWord3 (cut h).1 → ℝ)
    (right : (h : Fin count) → BlockWord3 (Finset.univ \ (cut h).1) →
      BlockWord3 (Finset.univ \ (cut h).1) → ℝ),
    (∀ h, 0 ≤ weight h) ∧ (∑ h : Fin count, weight h) = 1 ∧
    (∀ h, nonsignaling3 (cut h).1 (left h)) ∧
    (∀ h, nonsignaling3 (Finset.univ \ (cut h).1) (right h)) ∧
    ∀ x a, p x a = ∑ h : Fin count,
      weight h * left h (restrict3 (cut h).1 x) (restrict3 (cut h).1 a) *
        right h (restrict3 (Finset.univ \ (cut h).1) x)
          (restrict3 (Finset.univ \ (cut h).1) a)

private def born3 (ψ : Word3 → ℂ) (basis : Site3 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Word3 → Word3 → ℝ :=
  fun x a => Complex.normSq (∑ j : Word3,
    (∏ i : Site3, star (basis i (x i) (a i) (j i))) * ψ j)

private def IsUnitary2 (M : Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ a b : Fin 2, (∑ j : Fin 2, star (M a j) * M b j) = if a = b then (1 : ℂ) else 0

private def IsOrthoBases (basis : Site3 → Fin 2 → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ i x, IsUnitary2 (basis i x)

private def IsGME3 (ψ : Word3 → ℂ) : Prop :=
  ∀ c : Cut3, ¬ ∃ (u : BlockWord3 c.1 → ℂ) (v : BlockWord3 (Finset.univ \ c.1) → ℂ),
    ∀ a, ψ a = u (restrict3 c.1 a) * v (restrict3 (Finset.univ \ c.1) a)

private def mkW (a b c : Fin 2) : Word3 := ![a, b, c]

private def bellI (p : Word3 → Word3 → ℝ) : ℝ :=
  p (mkW 0 0 0) (mkW 0 0 0)
  - p (mkW 1 0 0) (mkW 1 0 0)
  - p (mkW 0 1 0) (mkW 0 1 0)
  - p (mkW 0 0 1) (mkW 0 0 1)
  - p (mkW 1 1 0) (mkW 0 0 0)
  - p (mkW 1 0 1) (mkW 0 0 0)

/-! Part 1: Bell inequality for NS2 -/

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma singleton_sum_eq_one {S : Finset Site3} {k : Site3} (hS : S = {k})
    {r : BlockWord3 S → BlockWord3 S → ℝ} (hr : nonsignaling3 S r) (x : BlockWord3 S) :
    r x (fun _ => 0) + r x (fun _ => 1) = 1 := by
  have h1 := hr.2.1 x
  have huniv : (Finset.univ : Finset (BlockWord3 S)) = {fun _ => 0, fun _ => 1} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hk : ∀ i : Block3 S, i.1 = k := fun i => by
      have hi : i.1 ∈ ({k} : Finset Site3) := hS ▸ i.2
      exact Finset.mem_singleton.mp hi
    rcases fin2_cases (f ⟨k, by simp [hS]⟩) with h0 | h1
    · left; funext i; have : i = ⟨k, by simp [hS]⟩ := Subtype.ext (hk i); rw [this, h0]
    · right; funext i; have : i = ⟨k, by simp [hS]⟩ := Subtype.ext (hk i); rw [this, h1]
  have hne : (fun _ : Block3 S => (0 : Fin 2)) ≠ (fun _ => 1) := by
    intro h
    have := congr_fun h ⟨k, by simp [hS]⟩
    norm_num at this
  rw [huniv, Finset.sum_pair hne] at h1
  exact h1

private lemma pair_ns_bound {S : Finset Site3} {i j : Site3} (hij : i ≠ j)
    (hS : S = {i, j}) {r : BlockWord3 S → BlockWord3 S → ℝ} (hr : nonsignaling3 S r)
    (x y b : BlockWord3 S) (hxy : x ⟨j, by simp [hS]⟩ = y ⟨j, by simp [hS]⟩) :
    r x b ≤ r y b + r y (Function.update b ⟨i, by simp [hS]⟩ (1 - b ⟨i, by simp [hS]⟩)) := by
  let ib : Block3 S := ⟨i, by simp [hS]⟩
  let jb : Block3 S := ⟨j, by simp [hS]⟩
  let b' : BlockWord3 S := Function.update b ib (1 - b ib)
  have hijb : ib ≠ jb := fun h => hij (congr_arg Subtype.val h)
  have hbb' : b ≠ b' := by
    intro h
    have hval := congr_fun h ib
    simp only [b', Function.update_self] at hval
    rcases fin2_cases (b ib) with h0 | h1
    · rw [h0] at hval; norm_num at hval
    · rw [h1] at hval; norm_num at hval
  have hT : ∀ u ∈ ({jb} : Finset (Block3 S)), x u = y u := by
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact hxy
  have hns := hr.2.2 {jb} x y b hT
  have hu_mem : ∀ u : Block3 S, u = ib ∨ u = jb := by
    intro u
    have hmem : u.1 ∈ ({i, j} : Finset Site3) := hS ▸ u.2
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · left; exact Subtype.ext h1
    · right; exact Subtype.ext h2
  have hsum : ∀ (z : BlockWord3 S),
      (∑ a : BlockWord3 S, if ({jb} : Finset (Block3 S)).filter (fun u => a u = b u) = {jb}
        then r z a else 0) = r z b + r z b' := by
    intro z
    have hfilt : ∀ a : BlockWord3 S,
        (({jb} : Finset (Block3 S)).filter (fun u => a u = b u) = {jb}) ↔ a jb = b jb := by
      intro a
      by_cases h : a jb = b jb <;> simp [h]
    simp_rw [hfilt]
    rw [← Finset.sum_filter]
    have hset : Finset.univ.filter (fun a : BlockWord3 S => a jb = b jb) = {b, b'} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro haj
        have hcases : a ib = b ib ∨ a ib = 1 - b ib := by
          rcases fin2_cases (a ib) with ha0 | ha1
          · rcases fin2_cases (b ib) with hb0 | hb1
            · left; rw [ha0, hb0]
            · right; rw [ha0, hb1]; decide
          · rcases fin2_cases (b ib) with hb0 | hb1
            · right; rw [ha1, hb0]; decide
            · left; rw [ha1, hb1]
        rcases hcases with h1 | h2
        · left; funext u
          rcases hu_mem u with rfl | rfl <;> assumption
        · right; funext u
          rcases hu_mem u with rfl | rfl
          · simp [b', h2]
          · simp [b', Function.update_of_ne hijb.symm, haj]
      · intro ha
        rcases ha with rfl | rfl
        · rfl
        · simp [b', Function.update_of_ne hijb.symm]
    rw [hset, Finset.sum_pair hbb']
  rw [hsum x, hsum y] at hns
  have hnn : 0 ≤ r x b' := hr.1 x b'
  linarith

private lemma key_ineq {A0 A1 A2 B0 B1 B2 B3 B4 : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4)
    (hL0 : A0 ≤ 1) (hL1 : A2 + A1 = 1) (hR : B0 ≤ B3 + B1) :
    A0 * B0 - A1 * B0 - A0 * B1 - A0 * B2 - A2 * B3 - A2 * B4 ≤ 0 := by
  by_cases h : A0 ≤ A1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hB0, mul_nonneg hA0 hB1, mul_nonneg hA0 hB2,
      mul_nonneg hA2 hB3, mul_nonneg hA2 hB4]
  · push Not at h
    have hdiff_nn : 0 ≤ A0 - A1 := sub_nonneg.mpr h.le
    have hdiff_le_A2 : A0 - A1 ≤ A2 := by linarith
    nlinarith [mul_nonneg hdiff_nn (sub_nonneg.mpr hR),
      mul_nonneg (sub_nonneg.mpr hdiff_le_A2) hB3,
      mul_nonneg hA1 hB1, mul_nonneg hA0 hB2, mul_nonneg hA2 hB4]

private lemma key_ineq' {A0 A1 A2 B0 B1 B2 B3 B4 : ℝ}
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) (hB4 : 0 ≤ B4)
    (hL0 : A0 ≤ 1) (hL1 : A2 + A1 = 1) (hR : B0 ≤ B3 + B1) :
    A0 * B0 - A0 * B1 - A1 * B0 - A0 * B2 - A2 * B3 - A0 * B4 ≤ 0 := by
  by_cases h : A0 ≤ A1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) hB0, mul_nonneg hA0 hB1, mul_nonneg hA0 hB2,
      mul_nonneg hA2 hB3, mul_nonneg hA0 hB4]
  · push Not at h
    have hdiff_nn : 0 ≤ A0 - A1 := sub_nonneg.mpr h.le
    have hdiff_le_A2 : A0 - A1 ≤ A2 := by linarith
    nlinarith [mul_nonneg hdiff_nn (sub_nonneg.mpr hR),
      mul_nonneg (sub_nonneg.mpr hdiff_le_A2) hB3,
      mul_nonneg hA1 hB1, mul_nonneg hA0 hB2, mul_nonneg hA0 hB4]

private lemma prod_cut0_bellI_le_zero
    {L : BlockWord3 ({0} : Finset Site3) → BlockWord3 ({0} : Finset Site3) → ℝ}
    {R : BlockWord3 ({1, 2} : Finset Site3) → BlockWord3 ({1, 2} : Finset Site3) → ℝ}
    (hL : nonsignaling3 {0} L) (hR : nonsignaling3 {1, 2} R) :
    bellI (fun x a => L (restrict3 {0} x) (restrict3 {0} a) *
      R (restrict3 {1, 2} x) (restrict3 {1, 2} a)) ≤ 0 := by
  have hL0_le : L (restrict3 {0} (mkW 0 0 0)) (restrict3 {0} (mkW 0 0 0)) ≤ 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {0} (mkW 0 0 0))
    have h0eq : restrict3 {0} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [h0eq] at hs ⊢; have hnn := hL.1 (fun _ => 0) (fun _ => 1); linarith
  have hL1_sum : L (restrict3 {0} (mkW 1 1 0)) (restrict3 {0} (mkW 0 0 0)) +
      L (restrict3 {0} (mkW 1 0 0)) (restrict3 {0} (mkW 1 0 0)) = 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {0} (mkW 1 0 0))
    have hx : restrict3 {0} (mkW 1 1 0) = restrict3 {0} (mkW 1 0 0) := by
      funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha0 : restrict3 {0} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha1 : restrict3 {0} (mkW 1 0 0) = (fun _ => 1) := by
      funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [hx, ha0, ha1]; rw [ha1] at hs; exact hs
  have hR_ns : R (restrict3 {1, 2} (mkW 0 0 0)) (restrict3 {1, 2} (mkW 0 0 0)) ≤
      R (restrict3 {1, 2} (mkW 1 1 0)) (restrict3 {1, 2} (mkW 0 0 0)) +
      R (restrict3 {1, 2} (mkW 0 1 0)) (restrict3 {1, 2} (mkW 0 1 0)) := by
    have hns := pair_ns_bound (by decide : (1 : Site3) ≠ 2) rfl hR
      (restrict3 {1, 2} (mkW 0 0 0)) (restrict3 {1, 2} (mkW 1 1 0))
      (restrict3 {1, 2} (mkW 0 0 0)) (by simp [restrict3, mkW])
    have hx : restrict3 {1, 2} (mkW 1 1 0) = restrict3 {1, 2} (mkW 0 1 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h <;> simp [restrict3, mkW, h]
    have ha : Function.update (restrict3 {1, 2} (mkW 0 0 0))
        ⟨1, by simp⟩ (1 - restrict3 {1, 2} (mkW 0 0 0) ⟨1, by simp⟩) =
        restrict3 {1, 2} (mkW 0 1 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · have : u = ⟨1, by simp⟩ := Subtype.ext h; subst this; simp [restrict3, mkW]
      · have hne : u ≠ ⟨1, by simp⟩ := fun he => by
          have hv := congr_arg Subtype.val he; rw [h] at hv; exact absurd hv (by decide)
        simp [Function.update_of_ne hne, restrict3, mkW, h]
    rw [ha] at hns
    simpa [hx] using hns
  have hLeq1 : restrict3 {0} (mkW 0 1 0) = restrict3 {0} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq2 : restrict3 {0} (mkW 0 0 1) = restrict3 {0} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq3 : restrict3 {0} (mkW 1 0 1) = restrict3 {0} (mkW 1 1 0) := by
    funext i; have hi : i.1 = 0 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hReq1 : restrict3 {1, 2} (mkW 1 0 0) = restrict3 {1, 2} (mkW 0 0 0) := by
    funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h <;> simp [restrict3, mkW, h]
  unfold bellI; dsimp only
  rw [hLeq1, hLeq2, hLeq3, hReq1]
  exact key_ineq (hL.1 _ _) (hL.1 _ _) (hL.1 _ _) (hR.1 _ _) (hR.1 _ _) (hR.1 _ _) (hR.1 _ _)
    (hR.1 _ _) hL0_le hL1_sum hR_ns

private lemma prod_cut1_bellI_le_zero
    {L : BlockWord3 ({1} : Finset Site3) → BlockWord3 ({1} : Finset Site3) → ℝ}
    {R : BlockWord3 ({0, 2} : Finset Site3) → BlockWord3 ({0, 2} : Finset Site3) → ℝ}
    (hL : nonsignaling3 {1} L) (hR : nonsignaling3 {0, 2} R) :
    bellI (fun x a => L (restrict3 {1} x) (restrict3 {1} a) *
      R (restrict3 {0, 2} x) (restrict3 {0, 2} a)) ≤ 0 := by
  have hL0_le : L (restrict3 {1} (mkW 0 0 0)) (restrict3 {1} (mkW 0 0 0)) ≤ 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {1} (mkW 0 0 0))
    have h0eq : restrict3 {1} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [h0eq] at hs ⊢; have hnn := hL.1 (fun _ => 0) (fun _ => 1); linarith
  have hL1_sum : L (restrict3 {1} (mkW 1 1 0)) (restrict3 {1} (mkW 0 0 0)) +
      L (restrict3 {1} (mkW 0 1 0)) (restrict3 {1} (mkW 0 1 0)) = 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {1} (mkW 0 1 0))
    have hx : restrict3 {1} (mkW 1 1 0) = restrict3 {1} (mkW 0 1 0) := by
      funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha0 : restrict3 {1} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha1 : restrict3 {1} (mkW 0 1 0) = (fun _ => 1) := by
      funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [hx, ha0, ha1]; rw [ha1] at hs; exact hs
  have hR_ns : R (restrict3 {0, 2} (mkW 0 0 0)) (restrict3 {0, 2} (mkW 0 0 0)) ≤
      R (restrict3 {0, 2} (mkW 1 1 0)) (restrict3 {0, 2} (mkW 0 0 0)) +
      R (restrict3 {0, 2} (mkW 1 0 0)) (restrict3 {0, 2} (mkW 1 0 0)) := by
    have hns := pair_ns_bound (by decide : (0 : Site3) ≠ 2) rfl hR
      (restrict3 {0, 2} (mkW 0 0 0)) (restrict3 {0, 2} (mkW 1 1 0))
      (restrict3 {0, 2} (mkW 0 0 0)) (by simp [restrict3, mkW])
    have hx : restrict3 {0, 2} (mkW 1 1 0) = restrict3 {0, 2} (mkW 1 0 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h <;> simp [restrict3, mkW, h]
    have ha : Function.update (restrict3 {0, 2} (mkW 0 0 0))
        ⟨0, by simp⟩ (1 - restrict3 {0, 2} (mkW 0 0 0) ⟨0, by simp⟩) =
        restrict3 {0, 2} (mkW 1 0 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · have : u = ⟨0, by simp⟩ := Subtype.ext h; subst this; simp [restrict3, mkW]
      · have hne : u ≠ ⟨0, by simp⟩ := fun he => by
          have hv := congr_arg Subtype.val he; rw [h] at hv; exact absurd hv (by decide)
        simp [Function.update_of_ne hne, restrict3, mkW, h]
    rw [ha] at hns
    simpa [hx] using hns
  have hLeq1 : restrict3 {1} (mkW 1 0 0) = restrict3 {1} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq2 : restrict3 {1} (mkW 0 0 1) = restrict3 {1} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq3 : restrict3 {1} (mkW 1 0 1) = restrict3 {1} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 1 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hReq1 : restrict3 {0, 2} (mkW 0 1 0) = restrict3 {0, 2} (mkW 0 0 0) := by
    funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h <;> simp [restrict3, mkW, h]
  unfold bellI; dsimp only
  rw [hLeq1, hLeq2, hLeq3, hReq1]
  exact key_ineq' (hL.1 _ _) (hL.1 _ _) (hL.1 _ _) (hR.1 _ _) (hR.1 _ _) (hR.1 _ _) (hR.1 _ _)
    (hR.1 _ _) hL0_le hL1_sum hR_ns

private lemma prod_cut2_bellI_le_zero
    {L : BlockWord3 ({2} : Finset Site3) → BlockWord3 ({2} : Finset Site3) → ℝ}
    {R : BlockWord3 ({0, 1} : Finset Site3) → BlockWord3 ({0, 1} : Finset Site3) → ℝ}
    (hL : nonsignaling3 {2} L) (hR : nonsignaling3 {0, 1} R) :
    bellI (fun x a => L (restrict3 {2} x) (restrict3 {2} a) *
      R (restrict3 {0, 1} x) (restrict3 {0, 1} a)) ≤ 0 := by
  have hL0_le : L (restrict3 {2} (mkW 0 0 0)) (restrict3 {2} (mkW 0 0 0)) ≤ 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {2} (mkW 0 0 0))
    have h0eq : restrict3 {2} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [h0eq] at hs ⊢; have hnn := hL.1 (fun _ => 0) (fun _ => 1); linarith
  have hL1_sum : L (restrict3 {2} (mkW 1 0 1)) (restrict3 {2} (mkW 0 0 0)) +
      L (restrict3 {2} (mkW 0 0 1)) (restrict3 {2} (mkW 0 0 1)) = 1 := by
    have hs := singleton_sum_eq_one rfl hL (restrict3 {2} (mkW 0 0 1))
    have hx : restrict3 {2} (mkW 1 0 1) = restrict3 {2} (mkW 0 0 1) := by
      funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha0 : restrict3 {2} (mkW 0 0 0) = (fun _ => 0) := by
      funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    have ha1 : restrict3 {2} (mkW 0 0 1) = (fun _ => 1) := by
      funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
    rw [hx, ha0, ha1]; rw [ha1] at hs; exact hs
  have hR_ns : R (restrict3 {0, 1} (mkW 0 0 0)) (restrict3 {0, 1} (mkW 0 0 0)) ≤
      R (restrict3 {0, 1} (mkW 1 0 1)) (restrict3 {0, 1} (mkW 0 0 0)) +
      R (restrict3 {0, 1} (mkW 1 0 0)) (restrict3 {0, 1} (mkW 1 0 0)) := by
    have hns := pair_ns_bound (by decide : (0 : Site3) ≠ 1) rfl hR
      (restrict3 {0, 1} (mkW 0 0 0)) (restrict3 {0, 1} (mkW 1 0 1))
      (restrict3 {0, 1} (mkW 0 0 0)) (by simp [restrict3, mkW])
    have hx : restrict3 {0, 1} (mkW 1 0 1) = restrict3 {0, 1} (mkW 1 0 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h <;> simp [restrict3, mkW, h]
    have ha : Function.update (restrict3 {0, 1} (mkW 0 0 0))
        ⟨0, by simp⟩ (1 - restrict3 {0, 1} (mkW 0 0 0) ⟨0, by simp⟩) =
        restrict3 {0, 1} (mkW 1 0 0) := by
      funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · have : u = ⟨0, by simp⟩ := Subtype.ext h; subst this; simp [restrict3, mkW]
      · have hne : u ≠ ⟨0, by simp⟩ := fun he => by
          have hv := congr_arg Subtype.val he; rw [h] at hv; exact absurd hv (by decide)
        simp [Function.update_of_ne hne, restrict3, mkW, h]
    rw [ha] at hns
    simpa [hx] using hns
  have hLeq1 : restrict3 {2} (mkW 1 0 0) = restrict3 {2} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq2 : restrict3 {2} (mkW 0 1 0) = restrict3 {2} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hLeq3 : restrict3 {2} (mkW 1 1 0) = restrict3 {2} (mkW 0 0 0) := by
    funext i; have hi : i.1 = 2 := Finset.mem_singleton.mp i.2; simp [restrict3, mkW, hi]
  have hReq1 : restrict3 {0, 1} (mkW 0 0 1) = restrict3 {0, 1} (mkW 0 0 0) := by
    funext u; have hu := u.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h | h <;> simp [restrict3, mkW, h]
  unfold bellI; dsimp only
  rw [hLeq1, hLeq2, hLeq3, hReq1]
  have hki := key_ineq' (hL.1 _ _) (hL.1 _ _) (hL.1 _ _) (hR.1 _ _) (hR.1 _ _)
    (hR.1 (restrict3 {0, 1} (mkW 0 1 0)) (restrict3 {0, 1} (mkW 0 1 0)))
    (hR.1 _ _)
    (hR.1 (restrict3 {0, 1} (mkW 1 1 0)) (restrict3 {0, 1} (mkW 0 0 0)))
    hL0_le hL1_sum hR_ns
  linarith

private lemma cut_cases (c : Cut3) :
    (c.1 = {0} ∧ Finset.univ \ c.1 = {1, 2}) ∨
    (c.1 = {1} ∧ Finset.univ \ c.1 = {0, 2}) ∨
    (c.1 = {2} ∧ Finset.univ \ c.1 = {0, 1}) ∨
    (c.1 = {1, 2} ∧ Finset.univ \ c.1 = {0}) ∨
    (c.1 = {0, 2} ∧ Finset.univ \ c.1 = {1}) ∨
    (c.1 = {0, 1} ∧ Finset.univ \ c.1 = {2}) := by
  rcases c with ⟨S, hne1, hne2⟩
  by_cases h0 : (0 : Site3) ∈ S <;> by_cases h1 : (1 : Site3) ∈ S <;> by_cases h2 : (2 : Site3) ∈ S
  · exfalso; rcases hne2 with ⟨x, hx⟩
    rw [Finset.mem_sdiff] at hx; fin_cases x <;> tauto
  · right; right; right; right; right
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · right; right; right; right; left
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · left
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · right; right; right; left
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · right; left
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · right; right; left
    constructor <;> (ext x; fin_cases x <;> simp [h0, h1, h2])
  · exfalso; rcases hne1 with ⟨x, hx⟩; fin_cases x <;> tauto

private lemma prod_box_bellI_le_zero_aux {A B : Finset Site3}
    (hAB : (A = {0} ∧ B = {1, 2}) ∨ (A = {1} ∧ B = {0, 2}) ∨ (A = {2} ∧ B = {0, 1}) ∨
           (A = {1, 2} ∧ B = {0}) ∨ (A = {0, 2} ∧ B = {1}) ∨ (A = {0, 1} ∧ B = {2}))
    (L : BlockWord3 A → BlockWord3 A → ℝ) (R : BlockWord3 B → BlockWord3 B → ℝ)
    (hL : nonsignaling3 A L) (hR : nonsignaling3 B R) :
    bellI (fun x a => L (restrict3 A x) (restrict3 A a) *
      R (restrict3 B x) (restrict3 B a)) ≤ 0 := by
  have hswap : ∀ {X Y : Finset Site3}
      (f : BlockWord3 X → BlockWord3 X → ℝ) (g : BlockWord3 Y → BlockWord3 Y → ℝ),
      bellI (fun x a => f (restrict3 X x) (restrict3 X a) * g (restrict3 Y x) (restrict3 Y a)) =
      bellI (fun x a => g (restrict3 Y x) (restrict3 Y a) * f (restrict3 X x) (restrict3 X a)) := by
    intros; unfold bellI; ring
  rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact prod_cut0_bellI_le_zero hL hR
  · exact prod_cut1_bellI_le_zero hL hR
  · exact prod_cut2_bellI_le_zero hL hR
  · rw [hswap]; exact prod_cut0_bellI_le_zero hR hL
  · rw [hswap]; exact prod_cut1_bellI_le_zero hR hL
  · rw [hswap]; exact prod_cut2_bellI_le_zero hR hL

private lemma ns2_bellI_le_zero {p : Word3 → Word3 → ℝ} (hp : ns2_3 p) : bellI p ≤ 0 := by
  rcases hp with ⟨count, weight, cut, left, right, hw_nn, _, hL, hR, hp_eq⟩
  unfold bellI
  simp_rw [hp_eq]
  have hsum :
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 0 0 0)) (restrict3 (cut h).1 (mkW 0 0 0)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 0)) (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 0))) -
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 1 0 0)) (restrict3 (cut h).1 (mkW 1 0 0)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 1 0 0)) (restrict3 (Finset.univ \ (cut h).1) (mkW 1 0 0))) -
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 0 1 0)) (restrict3 (cut h).1 (mkW 0 1 0)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 0 1 0)) (restrict3 (Finset.univ \ (cut h).1) (mkW 0 1 0))) -
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 0 0 1)) (restrict3 (cut h).1 (mkW 0 0 1)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 1)) (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 1))) -
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 1 1 0)) (restrict3 (cut h).1 (mkW 0 0 0)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 1 1 0)) (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 0))) -
      (∑ h : Fin count, weight h * left h (restrict3 (cut h).1 (mkW 1 0 1)) (restrict3 (cut h).1 (mkW 0 0 0)) *
          right h (restrict3 (Finset.univ \ (cut h).1) (mkW 1 0 1)) (restrict3 (Finset.univ \ (cut h).1) (mkW 0 0 0))) =
      ∑ h : Fin count, weight h * bellI (fun x a =>
        left h (restrict3 (cut h).1 x) (restrict3 (cut h).1 a) *
        right h (restrict3 (Finset.univ \ (cut h).1) x) (restrict3 (Finset.univ \ (cut h).1) a)) := by
    simp only [bellI, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    ring
  rw [hsum]
  exact Finset.sum_nonpos (fun h _ =>
    mul_nonpos_of_nonneg_of_nonpos (hw_nn h)
      (prod_box_bellI_le_zero_aux (cut_cases (cut h)) (left h) (right h) (hL h) (hR h)))

/-! Part 2: Local unitary and party-permutation invariance -/

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private def applyLU (U : Site3 → Fin 2 → Fin 2 → ℂ) (ψ : Word3 → ℂ) : Word3 → ℂ :=
  fun a => ∑ j : Word3, (∏ i : Site3, star (U i (a i) (j i))) * ψ j

private lemma unitary2_cols {M : Fin 2 → Fin 2 → ℂ} (hM : IsUnitary2 M) :
    ∀ j k : Fin 2, (∑ a : Fin 2, star (M a j) * M a k) = if j = k then (1 : ℂ) else 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun a j => star (M a j))
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun j b => M b j)
  have hAB : A * B = 1 := by
    ext a b
    have h := hM a b
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply] using h
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  intro j k
  have hkj : (B * A) k j = (1 : Matrix (Fin 2) (Fin 2) ℂ) k j := by rw [hBA]
  simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hkj
  have hkj' : (∑ a : Fin 2, star (M a j) * M a k) = if k = j then (1 : ℂ) else 0 := by
    rw [← hkj]
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  rw [hkj']
  by_cases h : j = k
  · subst h; simp
  · have h' : k ≠ j := Ne.symm h; simp [h, h']

private lemma lu_transfer_bases {U : Site3 → Fin 2 → Fin 2 → ℂ} (hU : ∀ i, IsUnitary2 (U i))
    {ψ : Word3 → ℂ} {basis' : Site3 → Fin 2 → Fin 2 → Fin 2 → ℂ} (hb' : IsOrthoBases basis') :
    let basis := fun i x a j => ∑ k : Fin 2, U i k j * basis' i x a k
    IsOrthoBases basis ∧ born3 ψ basis = born3 (applyLU U ψ) basis' := by
  intro basis
  constructor
  · intro i x a b
    have hstep :
        (∑ j : Fin 2, star (basis i x a j) * basis i x b j) =
        ∑ k : Fin 2, ∑ l : Fin 2, star (basis' i x a k) * basis' i x b l *
          (∑ j : Fin 2, star (U i k j) * U i l j) := by
      have h1 : (∑ j : Fin 2, star (basis i x a j) * basis i x b j) =
          ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
            star (basis' i x a k) * basis' i x b l * (star (U i k j) * U i l j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [basis, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by ring))
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
    rw [hstep]
    have hstep2 :
        (∑ k : Fin 2, ∑ l : Fin 2, star (basis' i x a k) * basis' i x b l *
          (∑ j : Fin 2, star (U i k j) * U i l j)) =
        ∑ k : Fin 2, star (basis' i x a k) * basis' i x b k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp_rw [hU i k]
      simp
    rw [hstep2]
    exact hb' i x a b
  · funext x a
    unfold born3 applyLU
    congr 1
    have hprod : ∀ j : Word3,
        (∏ i : Site3, star (basis i (x i) (a i) (j i))) =
        ∑ k : Word3, (∏ i : Site3, star (basis' i (x i) (a i) (k i))) *
          (∏ i : Site3, star (U i (k i) (j i))) := by
      intro j
      simp only [basis, star_sum, star_mul']
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.prod_mul_distrib, mul_comm]
    simp_rw [hprod, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

private lemma lu_preserves_gme {U : Site3 → Fin 2 → Fin 2 → ℂ} (hU : ∀ i, IsUnitary2 (U i))
    {ψ : Word3 → ℂ} (hgme : IsGME3 ψ) : IsGME3 (applyLU U ψ) := by
  intro c ⟨u, v, huv⟩
  apply hgme c
  let u' : BlockWord3 c.1 → ℂ := fun b =>
    ∑ k : BlockWord3 c.1, (∏ i : Block3 c.1, U i.1 (k i) (b i)) * u k
  let v' : BlockWord3 (Finset.univ \ c.1) → ℂ := fun b =>
    ∑ l : BlockWord3 (Finset.univ \ c.1),
      (∏ i : Block3 (Finset.univ \ c.1), U i.1 (l i) (b i)) * v l
  refine ⟨u', v', fun a => ?_⟩
  have hinv : ψ a = ∑ k : Word3, (∏ i : Site3, U i (k i) (a i)) * applyLU U ψ k := by
    unfold applyLU
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdelta : ∀ j : Word3,
        (∑ k : Word3, (∏ i : Site3, U i (k i) (a i)) *
          ((∏ i : Site3, star (U i (k i) (j i))) * ψ j)) =
        if j = a then ψ a else 0 := by
      intro j
      have hfactor : (∑ k : Word3, (∏ i : Site3, U i (k i) (a i)) *
          ((∏ i : Site3, star (U i (k i) (j i))) * ψ j)) =
          (∏ i : Site3, ∑ m : Fin 2, star (U i m (j i)) * U i m (a i)) * ψ j := by
        rw [Fintype.prod_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have : (∏ i : Site3, star (U i (k i) (j i)) * U i (k i) (a i)) =
            (∏ i : Site3, U i (k i) (a i)) * (∏ i : Site3, star (U i (k i) (j i))) := by
          rw [Finset.prod_mul_distrib, mul_comm]
        rw [this]; ring
      rw [hfactor]
      simp_rw [unitary2_cols (hU _)]
      by_cases hja : j = a
      · subst hja; simp
      · simp only [hja, ↓reduceIte]
        have ⟨i0, hi0⟩ : ∃ i : Site3, j i ≠ a i := by
          by_contra h; push Not at h; exact hja (funext h)
        have hzero : (∏ i : Site3, if j i = a i then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        rw [hzero, zero_mul]
    simp_rw [hdelta]
    simp
  rw [hinv]
  simp_rw [huv]
  let e : Word3 ≃ BlockWord3 c.1 × BlockWord3 (Finset.univ \ c.1) :=
    { toFun := fun k => (restrict3 c.1 k, restrict3 (Finset.univ \ c.1) k)
      invFun := fun p i => if hi : i ∈ c.1 then p.1 ⟨i, hi⟩
        else p.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
      left_inv := fun k => by funext i; by_cases hi : i ∈ c.1 <;> simp [restrict3, hi]
      right_inv := fun p => by
        ext i
        · simp [restrict3, i.2]
        · have hi : i.1 ∉ c.1 := (Finset.mem_sdiff.mp i.2).2
          simp [restrict3, hi] }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  have hrhs : u' (restrict3 c.1 a) * v' (restrict3 (Finset.univ \ c.1) a) =
      ∑ k1 : BlockWord3 c.1, ∑ k2 : BlockWord3 (Finset.univ \ c.1),
        ((∏ i : Block3 c.1, U i.1 (k1 i) (restrict3 c.1 a i)) * u k1) *
        ((∏ i : Block3 (Finset.univ \ c.1), U i.1 (k2 i) (restrict3 (Finset.univ \ c.1) a i)) * v k2) := by
    simp only [u', v', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl (fun k1 _ => Finset.sum_congr rfl (fun k2 _ => ?_))
  have hprod_split : (∏ i : Site3, U i (e.symm (k1, k2) i) (a i)) =
      (∏ i : Block3 c.1, U i.1 (k1 i) (restrict3 c.1 a i)) *
      (∏ i : Block3 (Finset.univ \ c.1), U i.1 (k2 i) (restrict3 (Finset.univ \ c.1) a i)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Site3 => i ∈ c.1)]
    have hf1 : Finset.univ.filter (fun i : Site3 => i ∈ c.1) = c.1 := by ext x; simp
    have hf2 : Finset.univ.filter (fun i : Site3 => i ∉ c.1) = Finset.univ \ c.1 := by ext x; simp
    rw [hf1, hf2]
    congr 1
    · rw [← Finset.prod_attach c.1]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [e, restrict3, i.2]
    · rw [← Finset.prod_attach (Finset.univ \ c.1)]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi : i.1 ∉ c.1 := (Finset.mem_sdiff.mp i.2).2
      simp [e, restrict3, hi]
  have h1 : restrict3 c.1 (e.symm (k1, k2)) = k1 := by
    funext i; simp [e, restrict3, i.2]
  have h2 : restrict3 (Finset.univ \ c.1) (e.symm (k1, k2)) = k2 := by
    funext i; have hi : i.1 ∉ c.1 := (Finset.mem_sdiff.mp i.2).2; simp [e, restrict3, hi]
  rw [hprod_split, h1, h2]
  ring

private lemma nonsignaling3_cast {A B : Finset Site3} (h : A = B)
    {r : BlockWord3 A → BlockWord3 A → ℝ} (hr : nonsignaling3 A r) :
    nonsignaling3 B (fun x a => r (fun i => x ⟨i.1, h ▸ i.2⟩) (fun i => a ⟨i.1, h ▸ i.2⟩)) := by
  subst h; exact hr

private lemma perm_preserves_ns2 (σ : Equiv.Perm Site3) {p : Word3 → Word3 → ℝ}
    (hp : ns2_3 p) : ns2_3 (fun x a => p (x ∘ σ) (a ∘ σ)) := by
  rcases hp with ⟨count, weight, cut, left, right, hw_nn, hw_sum, hL, hR, hp_eq⟩
  let mapSet (S : Finset Site3) : Finset Site3 := S.map σ.toEmbedding
  have hcomp : ∀ S : Finset Site3, mapSet (Finset.univ \ S) = Finset.univ \ mapSet S := by
    intro S; ext i
    simp [mapSet, Finset.mem_sdiff]
  let cut' : Fin count → Cut3 := fun h =>
    ⟨mapSet (cut h).1,
      (cut h).2.1.map,
      by rw [← hcomp]; exact (cut h).2.2.map⟩
  let pullBW {S : Finset Site3} (f : BlockWord3 (mapSet S)) : BlockWord3 S :=
    fun i => f ⟨σ i.1, by simp [mapSet, i.2]⟩
  let pushBW {S : Finset Site3} (f : BlockWord3 S) : BlockWord3 (mapSet S) :=
    fun i => f ⟨σ.symm i.1, by
      have hi := i.2; simp only [mapSet, Finset.mem_map, Equiv.coe_toEmbedding] at hi
      rcases hi with ⟨j, hj, hji⟩; rw [← hji, Equiv.symm_apply_apply]; exact hj⟩
  have hpull_push : ∀ {S : Finset Site3} (f : BlockWord3 S), pullBW (pushBW f) = f := by
    intro S f; funext i; simp [pullBW, pushBW]
  have hpush_pull : ∀ {S : Finset Site3} (f : BlockWord3 (mapSet S)), pushBW (pullBW f) = f := by
    intro S f; funext i; simp [pullBW, pushBW]
  have hns_map : ∀ {S : Finset Site3} {r : BlockWord3 S → BlockWord3 S → ℝ},
      nonsignaling3 S r → nonsignaling3 (mapSet S) (fun x a => r (pullBW x) (pullBW a)) := by
    intro S r ⟨hnn, hsum, hns⟩
    refine ⟨fun x a => hnn _ _, fun x => ?_, fun T x y b hxy => ?_⟩
    · let eBW : BlockWord3 (mapSet S) ≃ BlockWord3 S :=
        ⟨pullBW, pushBW, hpush_pull, hpull_push⟩
      have := Equiv.sum_comp eBW (fun a => r (pullBW x) a)
      dsimp only [eBW, Equiv.coe_fn_mk] at this
      rw [this]
      exact hsum (pullBW x)
    · let eB : Block3 (mapSet S) ≃ Block3 S :=
        { toFun := fun i => ⟨σ.symm i.1, by
            have hi := i.2; simp only [mapSet, Finset.mem_map, Equiv.coe_toEmbedding] at hi
            rcases hi with ⟨j, hj, hji⟩; rw [← hji, Equiv.symm_apply_apply]; exact hj⟩
          invFun := fun j => ⟨σ j.1, by simp [mapSet, j.2]⟩
          left_inv := fun i => Subtype.ext (by simp)
          right_inv := fun j => Subtype.ext (by simp) }
      let T' : Finset (Block3 S) := T.map eB.toEmbedding
      have hxy' : ∀ j ∈ T', pullBW x j = pullBW y j := by
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        have h := hxy i hi
        simpa [pullBW, eB] using h
      let eBW : BlockWord3 (mapSet S) ≃ BlockWord3 S :=
        ⟨pullBW, pushBW, hpush_pull, hpull_push⟩
      have hcond : ∀ a : BlockWord3 (mapSet S),
          (T.filter (fun i => a i = b i) = T) ↔
          (T'.filter (fun j => pullBW a j = pullBW b j) = T') := by
        intro a
        simp only [Finset.filter_eq_self, T', Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · intro h j hj
          rcases hj with ⟨i, hi, rfl⟩
          simpa [pullBW, eB] using h i hi
        · intro h i hi
          have := h (eB i) ⟨i, hi, rfl⟩
          simpa [pullBW, eB] using this
      simp_rw [hcond]
      have h1 := Equiv.sum_comp eBW (fun a => if T'.filter (fun j => a j = pullBW b j) = T'
          then r (pullBW x) a else 0)
      have h2 := Equiv.sum_comp eBW (fun a => if T'.filter (fun j => a j = pullBW b j) = T'
          then r (pullBW y) a else 0)
      dsimp only [eBW, Equiv.coe_fn_mk] at h1 h2
      rw [h1, h2]
      exact hns T' (pullBW x) (pullBW y) (pullBW b) hxy'
  let left' : (h : Fin count) → BlockWord3 (cut' h).1 → BlockWord3 (cut' h).1 → ℝ :=
    fun h x a => left h (pullBW x) (pullBW a)
  let right' : (h : Fin count) → BlockWord3 (Finset.univ \ (cut' h).1) →
      BlockWord3 (Finset.univ \ (cut' h).1) → ℝ :=
    fun h x a => right h
      (pullBW (fun i => x ⟨i.1, (hcomp (cut h).1) ▸ i.2⟩))
      (pullBW (fun i => a ⟨i.1, (hcomp (cut h).1) ▸ i.2⟩))
  refine ⟨count, weight, cut', left', right', hw_nn, hw_sum,
    fun h => hns_map (hL h),
    fun h => nonsignaling3_cast (hcomp (cut h).1) (hns_map (hR h)),
    fun x a => ?_⟩
  dsimp only
  rw [hp_eq]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have h1 : pullBW (restrict3 (cut' h).1 x) = restrict3 (cut h).1 (x ∘ σ) := by
    funext i; simp [pullBW, restrict3]
  have h2 : pullBW (restrict3 (cut' h).1 a) = restrict3 (cut h).1 (a ∘ σ) := by
    funext i; simp [pullBW, restrict3]
  have h3 : pullBW (fun i => restrict3 (Finset.univ \ (cut' h).1) x ⟨i.1, (hcomp (cut h).1) ▸ i.2⟩) =
      restrict3 (Finset.univ \ (cut h).1) (x ∘ σ) := by
    funext i; simp [pullBW, restrict3]
  have h4 : pullBW (fun i => restrict3 (Finset.univ \ (cut' h).1) a ⟨i.1, (hcomp (cut h).1) ▸ i.2⟩) =
      restrict3 (Finset.univ \ (cut h).1) (a ∘ σ) := by
    funext i; simp [pullBW, restrict3]
  simp only [left', right', h1, h2, h3, h4]

private lemma perm_transfer {ψ : Word3 → ℂ} (σ : Equiv.Perm Site3)
    {basis' : Site3 → Fin 2 → Fin 2 → Fin 2 → ℂ} (hb' : IsOrthoBases basis')
    (hnot : ¬ ns2_3 (born3 (fun a => ψ (a ∘ σ)) basis')) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 ψ basis) := by
  refine ⟨fun i => basis' (σ i), fun i x => hb' (σ i) x, fun hns => hnot ?_⟩
  have heq : born3 (fun a => ψ (a ∘ σ)) basis' =
      fun x a => born3 ψ (fun i => basis' (σ i)) (x ∘ σ) (a ∘ σ) := by
    funext x a
    unfold born3
    congr 1
    let eW : Word3 ≃ Word3 :=
      ⟨fun j => j ∘ σ.symm, fun j => j ∘ σ,
       fun j => by funext i; simp, fun j => by funext i; simp⟩
    rw [← Equiv.sum_comp eW]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    · rw [← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [eW]
    · simp [eW, Function.comp_assoc]
  rw [heq]
  exact perm_preserves_ns2 σ hns

private lemma perm_preserves_gme {ψ : Word3 → ℂ} (σ : Equiv.Perm Site3) (hgme : IsGME3 ψ) :
    IsGME3 (fun a => ψ (a ∘ σ)) := by
  intro c ⟨u, v, huv⟩
  let S : Finset Site3 := c.1.map σ.symm.toEmbedding
  have hcomp : Finset.univ \ S = (Finset.univ \ c.1).map σ.symm.toEmbedding := by
    ext i; simp [S, Finset.mem_sdiff]
  let c' : Cut3 := ⟨S, c.2.1.map, by rw [hcomp]; exact c.2.2.map⟩
  apply hgme c'
  refine ⟨fun b => u (fun i => b ⟨σ.symm i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩),
          fun b => v (fun i => b ⟨σ.symm i.1, hcomp ▸ Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩),
          fun a => ?_⟩
  have h := huv (a ∘ σ.symm)
  dsimp only at h
  have ha : (a ∘ σ.symm) ∘ σ = a := by funext i; simp
  rw [ha] at h
  exact h

/-! Part 3: Generalized Schmidt decomposition for 3 qubits -/

private def canonicalState (α : ℂ) (b c d e : ℝ) : Word3 → ℂ := fun w =>
  match w 0, w 1, w 2 with
  | 0, 0, 0 => α
  | 0, 1, 1 => (b : ℂ)
  | 1, 0, 1 => (c : ℂ)
  | 1, 1, 0 => (d : ℂ)
  | 1, 1, 1 => (e : ℂ)
  | _, _, _ => 0

private noncomputable def unitPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma normSq_unitPhase (z : ℂ) : Complex.normSq (unitPhase z) = 1 := by
  unfold unitPhase
  split_ifs with hz
  · simp
  · rw [map_div₀, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, ← sq]
    have hpos : (‖z‖ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    exact div_self hpos

private lemma star_unitPhase_mul (z : ℂ) : star (unitPhase z) * z = (‖z‖ : ℂ) := by
  unfold unitPhase
  split_ifs with hz
  · simp [hz]
  · rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        ← Complex.star_def, star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hne]

private lemma star_mul_self_of_normSq_one {z : ℂ} (hz : Complex.normSq z = 1) :
    star z * z = 1 := by
  rw [star_mul_self_eq_normSq, hz, Complex.ofReal_one]

private lemma isUnitary2_of_unit (u : Fin 2 → ℂ) (hu : Complex.normSq (u 0) + Complex.normSq (u 1) = 1) :
    IsUnitary2 (fun a j => match a, j with
      | 0, 0 => u 0
      | 0, 1 => u 1
      | 1, 0 => -star (u 1)
      | 1, 1 => star (u 0)) := by
  have h1 : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
    rw [star_mul_self_eq_normSq, star_mul_self_eq_normSq, ← Complex.ofReal_add, hu,
      Complex.ofReal_one]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
  · exact h1
  · ring
  · ring
  · calc u 1 * star (u 1) + u 0 * star (u 0)
        = star (u 0) * u 0 + star (u 1) * u 1 := by ring
      _ = 1 := h1

private lemma isUnitary2_phase_rows {M : Fin 2 → Fin 2 → ℂ} (hM : IsUnitary2 M)
    (p : Fin 2 → ℂ) (hp : ∀ a, Complex.normSq (p a) = 1) :
    IsUnitary2 (fun a j => p a * M a j) := by
  intro a b
  have h := hM a b
  calc ∑ j : Fin 2, star (p a * M a j) * (p b * M b j)
      = (star (p a) * p b) * ∑ j : Fin 2, star (M a j) * M b j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [star_mul']; ring
    _ = (star (p a) * p b) * (if a = b then (1 : ℂ) else 0) := by rw [h]
    _ = if a = b then (1 : ℂ) else 0 := by
        split_ifs with hab
        · subst hab; rw [mul_one, star_mul_self_of_normSq_one (hp a)]
        · simp

private lemma phase_adjust_3qubit (ψ1 : Word3 → ℂ)
    (h100 : ψ1 (mkW 1 0 0) = 0) (h010 : ψ1 (mkW 0 1 0) = 0) (h001 : ψ1 (mkW 0 0 1) = 0) :
    ∃ (ph : Site3 → Fin 2 → ℂ) (α : ℂ),
      (∀ i a, Complex.normSq (ph i a) = 1) ∧
      ‖α‖ = ‖ψ1 (mkW 0 0 0)‖ ∧
      (fun w => (∏ i : Site3, star (ph i (w i))) * ψ1 w) =
        canonicalState α ‖ψ1 (mkW 0 1 1)‖ ‖ψ1 (mkW 1 0 1)‖ ‖ψ1 (mkW 1 1 0)‖ ‖ψ1 (mkW 1 1 1)‖ := by
  let p11 : ℂ := unitPhase (ψ1 (mkW 0 1 1))
  let p01 : ℂ := unitPhase (ψ1 (mkW 1 1 1)) * star p11
  let p10 : ℂ := unitPhase (ψ1 (mkW 1 0 1)) * star p01
  let p20 : ℂ := unitPhase (ψ1 (mkW 1 1 0)) * star p01 * star p11
  let ph : Site3 → Fin 2 → ℂ := fun i a =>
    match i, a with
    | 0, 0 => 1
    | 0, 1 => p01
    | 1, 0 => p10
    | 1, 1 => p11
    | 2, 0 => p20
    | 2, 1 => 1
  have hp11 : Complex.normSq p11 = 1 := normSq_unitPhase _
  have hns_star : ∀ z : ℂ, Complex.normSq (star z) = Complex.normSq z := fun z => by
    rw [Complex.star_def, Complex.normSq_conj]
  have hp01 : Complex.normSq p01 = 1 := by
    rw [map_mul, hns_star, normSq_unitPhase, hp11, mul_one]
  have hp10 : Complex.normSq p10 = 1 := by
    rw [map_mul, hns_star, normSq_unitPhase, hp01, mul_one]
  have hp20 : Complex.normSq p20 = 1 := by
    rw [map_mul, map_mul, hns_star, hns_star, normSq_unitPhase, hp01, hp11]
    ring
  have hph_norm : ∀ i a, Complex.normSq (ph i a) = 1 := by
    intro i a; fin_cases i <;> fin_cases a <;> simp [ph, hp11, hp01, hp10, hp20]
  have hp11_mul : star p11 * p11 = 1 := star_mul_self_of_normSq_one hp11
  have hp01_mul : star p01 * p01 = 1 := star_mul_self_of_normSq_one hp01
  let α : ℂ := (∏ i : Site3, star (ph i (mkW 0 0 0 i))) * ψ1 (mkW 0 0 0)
  have hα_norm : ‖α‖ = ‖ψ1 (mkW 0 0 0)‖ := by
    have h1 : Complex.normSq α = Complex.normSq (ψ1 (mkW 0 0 0)) := by
      rw [map_mul]
      have hprod1 : Complex.normSq (∏ i : Site3, star (ph i (mkW 0 0 0 i))) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one (fun i _ => by rw [hns_star, hph_norm])
      rw [hprod1, one_mul]
    have hsq : ‖α‖ ^ 2 = ‖ψ1 (mkW 0 0 0)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, h1]
    nlinarith [norm_nonneg α, norm_nonneg (ψ1 (mkW 0 0 0))]
  refine ⟨ph, α, hph_norm, hα_norm, ?_⟩
  funext w
  have hw_cases : w = mkW (w 0) (w 1) (w 2) := by
    funext i; fin_cases i <;> rfl
  rw [hw_cases]
  generalize w 0 = x0
  generalize w 1 = x1
  generalize w 2 = x2
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2
  · rfl
  · change _ * ψ1 (mkW 0 0 1) = 0; rw [h001, mul_zero]
  · change _ * ψ1 (mkW 0 1 0) = 0; rw [h010, mul_zero]
  · rw [Fin.prod_univ_three]
    change star (1 : ℂ) * star p11 * star (1 : ℂ) * ψ1 (mkW 0 1 1) = (‖ψ1 (mkW 0 1 1)‖ : ℂ)
    rw [star_one, one_mul, mul_one]
    exact star_unitPhase_mul (ψ1 (mkW 0 1 1))
  · change _ * ψ1 (mkW 1 0 0) = 0; rw [h100, mul_zero]
  · rw [Fin.prod_univ_three]
    change star p01 * star p10 * star (1 : ℂ) * ψ1 (mkW 1 0 1) = (‖ψ1 (mkW 1 0 1)‖ : ℂ)
    rw [star_one, mul_one]
    have h1 : star p10 = p01 * star (unitPhase (ψ1 (mkW 1 0 1))) := by
      simp only [p10, star_mul', star_star, mul_comm]
    rw [h1]
    calc star p01 * (p01 * star (unitPhase (ψ1 (mkW 1 0 1)))) * ψ1 (mkW 1 0 1)
        = (star p01 * p01) * (star (unitPhase (ψ1 (mkW 1 0 1))) * ψ1 (mkW 1 0 1)) := by ring
      _ = (‖ψ1 (mkW 1 0 1)‖ : ℂ) := by rw [hp01_mul, one_mul, star_unitPhase_mul]
  · rw [Fin.prod_univ_three]
    change star p01 * star p11 * star p20 * ψ1 (mkW 1 1 0) = (‖ψ1 (mkW 1 1 0)‖ : ℂ)
    have h1 : star p20 = p11 * (p01 * star (unitPhase (ψ1 (mkW 1 1 0)))) := by
      simp only [p20, star_mul', star_star]; ring
    rw [h1]
    calc star p01 * star p11 * (p11 * (p01 * star (unitPhase (ψ1 (mkW 1 1 0))))) * ψ1 (mkW 1 1 0)
        = (star p01 * p01) * (star p11 * p11) *
            (star (unitPhase (ψ1 (mkW 1 1 0))) * ψ1 (mkW 1 1 0)) := by ring
      _ = (‖ψ1 (mkW 1 1 0)‖ : ℂ) := by rw [hp01_mul, hp11_mul, one_mul, one_mul, star_unitPhase_mul]
  · rw [Fin.prod_univ_three]
    change star p01 * star p11 * star (1 : ℂ) * ψ1 (mkW 1 1 1) = (‖ψ1 (mkW 1 1 1)‖ : ℂ)
    rw [star_one, mul_one]
    have h1 : star p01 = p11 * star (unitPhase (ψ1 (mkW 1 1 1))) := by
      simp only [p01, star_mul', star_star, mul_comm]
    rw [h1]
    calc p11 * star (unitPhase (ψ1 (mkW 1 1 1))) * star p11 * ψ1 (mkW 1 1 1)
        = (star p11 * p11) * (star (unitPhase (ψ1 (mkW 1 1 1))) * ψ1 (mkW 1 1 1)) := by ring
      _ = (‖ψ1 (mkW 1 1 1)‖ : ℂ) := by rw [hp11_mul, one_mul, star_unitPhase_mul]

private lemma generalized_schmidt_3qubit (ψ : Word3 → ℂ)
    (hnorm : (∑ a : Word3, Complex.normSq (ψ a)) = 1) :
    ∃ (U : Site3 → Fin 2 → Fin 2 → ℂ) (α : ℂ) (b c d e : ℝ),
      (∀ i, IsUnitary2 (U i)) ∧
      0 < ‖α‖ ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧
      b ≤ ‖α‖ ∧ c ≤ ‖α‖ ∧ d ≤ ‖α‖ ∧ e ≤ ‖α‖ ∧
      applyLU U ψ = canonicalState α b c d e := by
  let S : Set (Site3 → Fin 2 → ℂ) :=
    {u | ∀ i : Site3, Complex.normSq (u i 0) + Complex.normSq (u i 1) = 1}
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ i : Site3, {u : Site3 → Fin 2 → ℂ |
        Complex.normSq (u i 0) + Complex.normSq (u i 1) = 1} := by
      ext u; simp [S]
    rw [heq]
    refine isClosed_iInter (fun i => isClosed_eq ?_ continuous_const)
    exact (Complex.continuous_normSq.comp ((continuous_apply 0).comp (continuous_apply i))).add
      (Complex.continuous_normSq.comp ((continuous_apply 1).comp (continuous_apply i)))
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hsum := hu i
    have hnn0 : 0 ≤ Complex.normSq (u i 0) := Complex.normSq_nonneg _
    have hnn1 : 0 ≤ Complex.normSq (u i 1) := Complex.normSq_nonneg _
    have hsq : ‖u i j‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      rcases fin2_cases j with rfl | rfl <;> linarith
    nlinarith [norm_nonneg (u i j)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_nonempty : S.Nonempty := by
    refine ⟨fun _ j => if j = 0 then 1 else 0, fun i => ?_⟩
    simp
  let amp : (Site3 → Fin 2 → ℂ) → ℂ := fun u =>
    ∑ a : Word3, (∏ i : Site3, star (u i (a i))) * ψ a
  let f : (Site3 → Fin 2 → ℂ) → ℝ := fun u => Complex.normSq (amp u)
  have hf_cont : Continuous f := by
    refine Complex.continuous_normSq.comp (continuous_finsetSum _ (fun a _ => ?_))
    refine (continuous_finsetProd _ (fun i _ => ?_)).mul continuous_const
    exact continuous_star.comp ((continuous_apply (a i)).comp (continuous_apply i))
  obtain ⟨u, huS, huMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hf_cont.continuousOn
  let U0 : Site3 → Fin 2 → Fin 2 → ℂ := fun i a j =>
    match a, j with
    | 0, 0 => u i 0
    | 0, 1 => u i 1
    | 1, 0 => -star (u i 1)
    | 1, 1 => star (u i 0)
  have hU0 : ∀ i, IsUnitary2 (U0 i) := fun i => isUnitary2_of_unit (u i) (huS i)
  let ψ1 := applyLU U0 ψ
  have hψ1_000 : ψ1 (mkW 0 0 0) = amp u := by
    unfold ψ1 applyLU amp
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h0 : mkW 0 0 0 i = 0 := by fin_cases i <;> rfl
    rw [h0]
    rcases fin2_cases (a i) with h | h <;> rw [h]
  have hmax_all : ∀ w : Word3, Complex.normSq (ψ1 w) ≤ Complex.normSq (ψ1 (mkW 0 0 0)) := by
    intro w
    rw [hψ1_000]
    let uw : Site3 → Fin 2 → ℂ := fun i j => U0 i (w i) j
    have huwS : uw ∈ S := by
      intro i
      have h := hU0 i (w i) (w i)
      simp only [↓reduceIte, Fin.sum_univ_two] at h
      rw [star_mul_self_eq_normSq, star_mul_self_eq_normSq, ← Complex.ofReal_add] at h
      exact Complex.ofReal_injective (by simpa [uw] using h)
    have hamp : amp uw = ψ1 w := rfl
    rw [← hamp]
    exact huMax huwS
  have hpos0 : 0 < Complex.normSq (ψ1 (mkW 0 0 0)) := by
    have ⟨a0, ha0⟩ : ∃ a : Word3, 0 < Complex.normSq (ψ a) := by
      by_contra h; push Not at h
      have hle : (∑ a : Word3, Complex.normSq (ψ a)) ≤ 0 :=
        Finset.sum_nonpos (fun a _ => h a)
      linarith
    let ua : Site3 → Fin 2 → ℂ := fun i j => if j = a0 i then 1 else 0
    have huaS : ua ∈ S := by
      intro i; rcases fin2_cases (a0 i) with h | h <;> simp [ua, h]
    have hamp_a : amp ua = ψ a0 := by
      unfold amp
      rw [Finset.sum_eq_single a0]
      · simp [ua]
      · intro b _ hba
        have ⟨i0, hi0⟩ : ∃ i : Site3, b i ≠ a0 i := by
          by_contra h; push Not at h; exact hba (funext h)
        have hzero : (∏ i : Site3, star (ua i (b i))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [ua, hi0])
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a0) h
    rw [hψ1_000]
    have hle : f ua ≤ f u := huMax huaS
    dsimp only [f] at hle
    rw [hamp_a] at hle
    linarith
  have hzero_single : ∀ k : Site3, ψ1 (Function.update (mkW 0 0 0) k 1) = 0 := by
    intro k
    let A := ψ1 (mkW 0 0 0)
    let B := ψ1 (Function.update (mkW 0 0 0) k 1)
    by_contra hB
    have hBpos : 0 < Complex.normSq B := Complex.normSq_pos.mpr hB
    let r : ℝ := Real.sqrt (Complex.normSq A + Complex.normSq B)
    have hr2 : r ^ 2 = Complex.normSq A + Complex.normSq B :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg A) (Complex.normSq_nonneg B))
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    let cA : ℂ := A / (r : ℂ)
    let cB : ℂ := B / (r : ℂ)
    let uk : Fin 2 → ℂ := fun j => cA * U0 k 0 j + cB * U0 k 1 j
    let u' : Site3 → Fin 2 → ℂ := Function.update u k uk
    have hstar_r : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have huk_unit : Complex.normSq (uk 0) + Complex.normSq (uk 1) = 1 := by
      have hsum_c : (Complex.normSq (uk 0) + Complex.normSq (uk 1) : ℂ) =
          ∑ j : Fin 2, star (uk j) * uk j := by
        simp only [Fin.sum_univ_two, star_mul_self_eq_normSq]
      have hcalc : (∑ j : Fin 2, star (uk j) * uk j) =
          star cA * cA * (∑ j : Fin 2, star (U0 k 0 j) * U0 k 0 j) +
          star cA * cB * (∑ j : Fin 2, star (U0 k 0 j) * U0 k 1 j) +
          star cB * cA * (∑ j : Fin 2, star (U0 k 1 j) * U0 k 0 j) +
          star cB * cB * (∑ j : Fin 2, star (U0 k 1 j) * U0 k 1 j) := by
        simp only [uk, star_add, star_mul', Fin.sum_univ_two]; ring
      rw [hU0 k 0 0, hU0 k 0 1, hU0 k 1 0, hU0 k 1 1] at hcalc
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, mul_one, mul_zero, add_zero] at hcalc
      have hAB : star cA * cA + star cB * cB = 1 := by
        have h1 : star cA * cA = (Complex.normSq A : ℂ) / (r : ℂ) ^ 2 := by
          simp only [cA, star_div₀, hstar_r]
          rw [div_mul_div_comm, star_mul_self_eq_normSq, ← sq]
        have h2 : star cB * cB = (Complex.normSq B : ℂ) / (r : ℂ) ^ 2 := by
          simp only [cB, star_div₀, hstar_r]
          rw [div_mul_div_comm, star_mul_self_eq_normSq, ← sq]
        rw [h1, h2, ← add_div, ← Complex.ofReal_add, ← hr2, Complex.ofReal_pow]
        exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hrpos.ne'))
      rw [hAB] at hcalc
      rw [hcalc] at hsum_c
      exact Complex.ofReal_injective (by simpa using hsum_c)
    have hu'S : u' ∈ S := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [u', huk_unit]
      · simp [u', Function.update_of_ne hik, huS i]
    have hamp_u' : amp u' = (r : ℂ) := by
      have hsplit : amp u' = star cA * A + star cB * B := by
        unfold amp A B ψ1 applyLU
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hprod_k : ∀ (g : Fin 2 → ℂ),
            (∏ i : Site3, star (Function.update u k g i (a i))) =
            star (g (a k)) * ∏ i ∈ Finset.univ.erase k, star (u i (a i)) := by
          intro g
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl (fun i hi => ?_)
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hu_eq : ∀ i, u i = U0 i 0 := by
          intro i; funext j; fin_cases j <;> rfl
        have hA_prod : (∏ i : Site3, star (U0 i (mkW 0 0 0 i) (a i))) =
            star (U0 k 0 (a k)) * ∏ i ∈ Finset.univ.erase k, star (u i (a i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          have h0k : mkW 0 0 0 k = 0 := by fin_cases k <;> rfl
          rw [h0k]
          congr 1
          refine Finset.prod_congr rfl (fun i _ => ?_)
          have h0i : mkW 0 0 0 i = 0 := by fin_cases i <;> rfl
          rw [h0i, hu_eq i]
        have hB_prod : (∏ i : Site3, star (U0 i (Function.update (mkW 0 0 0) k 1 i) (a i))) =
            star (U0 k 1 (a k)) * ∏ i ∈ Finset.univ.erase k, star (u i (a i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [Function.update_self]
          congr 1
          refine Finset.prod_congr rfl (fun i hi => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          have h0i : mkW 0 0 0 i = 0 := by fin_cases i <;> rfl
          rw [h0i, hu_eq i]
        rw [hprod_k uk, hA_prod, hB_prod]
        simp only [uk, star_add, star_mul']
        ring
      rw [hsplit]
      have h1 : star cA * A = (Complex.normSq A : ℂ) / (r : ℂ) := by
        simp only [cA, star_div₀, hstar_r, div_mul_eq_mul_div, star_mul_self_eq_normSq]
      have h2 : star cB * B = (Complex.normSq B : ℂ) / (r : ℂ) := by
        simp only [cB, star_div₀, hstar_r, div_mul_eq_mul_div, star_mul_self_eq_normSq]
      rw [h1, h2, ← add_div, ← Complex.ofReal_add, ← hr2, Complex.ofReal_pow, sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hrpos.ne')]
    have hle : f u' ≤ f u := huMax hu'S
    dsimp only [f] at hle
    rw [hamp_u', Complex.normSq_ofReal, ← sq, hr2, ← hψ1_000] at hle
    linarith
  have h100 : ψ1 (mkW 1 0 0) = 0 := by
    have : mkW 1 0 0 = Function.update (mkW 0 0 0) 0 1 := by funext i; fin_cases i <;> rfl
    rw [this]; exact hzero_single 0
  have h010 : ψ1 (mkW 0 1 0) = 0 := by
    have : mkW 0 1 0 = Function.update (mkW 0 0 0) 1 1 := by funext i; fin_cases i <;> rfl
    rw [this]; exact hzero_single 1
  have h001 : ψ1 (mkW 0 0 1) = 0 := by
    have : mkW 0 0 1 = Function.update (mkW 0 0 0) 2 1 := by funext i; fin_cases i <;> rfl
    rw [this]; exact hzero_single 2
  obtain ⟨ph, α, hph_norm, hα_norm, hcanon⟩ := phase_adjust_3qubit ψ1 h100 h010 h001
  let U : Site3 → Fin 2 → Fin 2 → ℂ := fun i a j => ph i a * U0 i a j
  have hU : ∀ i, IsUnitary2 (U i) := fun i => isUnitary2_phase_rows (hU0 i) (ph i) (hph_norm i)
  have hψ_rel : applyLU U ψ = fun w => (∏ i : Site3, star (ph i (w i))) * ψ1 w := by
    funext w
    change (∑ j : Word3, (∏ i : Site3, star (U i (w i) (j i))) * ψ j) =
      (∏ i : Site3, star (ph i (w i))) * ∑ j : Word3, (∏ i : Site3, star (U0 i (w i) (j i))) * ψ j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hprod : (∏ i : Site3, star (U i (w i) (j i))) =
        (∏ i : Site3, star (ph i (w i))) * (∏ i : Site3, star (U0 i (w i) (j i))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [U, star_mul']
    rw [hprod]; ring
  have hle_α : ∀ w : Word3, ‖ψ1 w‖ ≤ ‖α‖ := by
    intro w
    rw [hα_norm]
    have h := hmax_all w
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (ψ1 w), norm_nonneg (ψ1 (mkW 0 0 0))]
  have hα_pos : 0 < ‖α‖ := by
    rw [hα_norm, norm_pos_iff]
    exact Complex.normSq_pos.mp hpos0
  exact ⟨U, α, ‖ψ1 (mkW 0 1 1)‖, ‖ψ1 (mkW 1 0 1)‖, ‖ψ1 (mkW 1 1 0)‖, ‖ψ1 (mkW 1 1 1)‖,
    hU, hα_pos, norm_nonneg _, norm_nonneg _, norm_nonneg _, norm_nonneg _,
    hle_α _, hle_α _, hle_α _, hle_α _, hψ_rel.trans hcanon⟩

/-! Part 4: Orthonormal basis helper and Stachura-Makuta-Augusiak violation (b > c > 0) -/

private noncomputable def mkBasis2 (u0 u1 : ℂ) : Fin 2 → Fin 2 → ℂ :=
  let r : ℂ := (Real.sqrt (Complex.normSq u0 + Complex.normSq u1) : ℂ)
  fun a j =>
    match a, j with
    | 0, 0 => u0 / r
    | 0, 1 => u1 / r
    | 1, 0 => -star u1 / r
    | 1, 1 => star u0 / r

private lemma isUnitary2_mkBasis2 {u0 u1 : ℂ} (h : 0 < Complex.normSq u0 + Complex.normSq u1) :
    IsUnitary2 (mkBasis2 u0 u1) := by
  let s := Complex.normSq u0 + Complex.normSq u1
  let r := Real.sqrt s
  have hr2 : r ^ 2 = s := Real.sq_sqrt h.le
  have hunit : Complex.normSq (u0 / (r : ℂ)) + Complex.normSq (u1 / (r : ℂ)) = 1 := by
    rw [map_div₀, map_div₀, Complex.normSq_ofReal, ← sq, hr2, ← add_div]
    exact div_self h.ne'
  have hstar_r : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have heq : mkBasis2 u0 u1 = fun a j => match a, j with
      | 0, 0 => u0 / (r : ℂ)
      | 0, 1 => u1 / (r : ℂ)
      | 1, 0 => -star (u1 / (r : ℂ))
      | 1, 1 => star (u0 / (r : ℂ)) := by
    funext a j; fin_cases a <;> fin_cases j <;> simp [mkBasis2, r, s, star_div₀, hstar_r, neg_div]
  rw [heq]
  exact isUnitary2_of_unit (fun j => match j with | 0 => u0 / (r : ℂ) | 1 => u1 / (r : ℂ)) hunit

private def ampCanon (α : ℂ) (b c d e : ℝ) (x0 x1 y0 y1 z0 z1 : ℂ) : ℂ :=
  star x0 * star y0 * star z0 * α +
  star x0 * star y1 * star z1 * (b : ℂ) +
  star x1 * star y0 * star z1 * (c : ℂ) +
  star x1 * star y1 * star z0 * (d : ℂ) +
  star x1 * star y1 * star z1 * (e : ℂ)

private lemma sum_canonicalState (α : ℂ) (b c d e : ℝ) (v : Site3 → Fin 2 → ℂ) :
    (∑ j : Word3, (∏ i : Site3, star (v i (j i))) * canonicalState α b c d e j) =
    ampCanon α b c d e (v 0 0) (v 0 1) (v 1 0) (v 1 1) (v 2 0) (v 2 1) := by
  let eW : Word3 ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun w => (w 0, w 1, w 2)
      invFun := fun t => mkW t.1 t.2.1 t.2.2
      left_inv := fun w => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp eW.symm]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, eW, Equiv.coe_fn_symm_mk,
    Fin.prod_univ_three, mkW, canonicalState, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, zero_add]
  unfold ampCanon
  ring

private def pickVec (p : ℂ × ℂ) (a : Fin 2) : ℂ × ℂ :=
  if a = 0 then p else (-star p.2, star p.1)

private lemma born3_mkBasis2_canonical (α : ℂ) (b c d e : ℝ)
    (u : Site3 → Fin 2 → ℂ × ℂ)
    (hu : ∀ i x, 0 < Complex.normSq (u i x).1 + Complex.normSq (u i x).2)
    (x0 x1 x2 a0 a1 a2 : Fin 2) :
    let basis := fun i s => mkBasis2 (u i s).1 (u i s).2
    let p0 := pickVec (u 0 x0) a0
    let p1 := pickVec (u 1 x1) a1
    let p2 := pickVec (u 2 x2) a2
    let n0 : ℝ := Complex.normSq (u 0 x0).1 + Complex.normSq (u 0 x0).2
    let n1 : ℝ := Complex.normSq (u 1 x1).1 + Complex.normSq (u 1 x1).2
    let n2 : ℝ := Complex.normSq (u 2 x2).1 + Complex.normSq (u 2 x2).2
    born3 (canonicalState α b c d e) basis (mkW x0 x1 x2) (mkW a0 a1 a2) =
      Complex.normSq (ampCanon α b c d e p0.1 p0.2 p1.1 p1.2 p2.1 p2.2) / (n0 * n1 * n2) := by
  intro basis p0 p1 p2 n0 n1 n2
  unfold born3
  rw [sum_canonicalState]
  have hmk : ∀ (q : ℂ × ℂ) (a : Fin 2),
      mkBasis2 q.1 q.2 a 0 = (pickVec q a).1 / (Real.sqrt (Complex.normSq q.1 + Complex.normSq q.2) : ℂ) ∧
      mkBasis2 q.1 q.2 a 1 = (pickVec q a).2 / (Real.sqrt (Complex.normSq q.1 + Complex.normSq q.2) : ℂ) := by
    intro q a; rcases fin2_cases a with rfl | rfl <;> simp [mkBasis2, pickVec]
  have hstar_r : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h0 := hmk (u 0 x0) a0
  have h1 := hmk (u 1 x1) a1
  have h2 := hmk (u 2 x2) a2
  have hamp :
      ampCanon α b c d e
        (basis 0 (mkW x0 x1 x2 0) (mkW a0 a1 a2 0) 0)
        (basis 0 (mkW x0 x1 x2 0) (mkW a0 a1 a2 0) 1)
        (basis 1 (mkW x0 x1 x2 1) (mkW a0 a1 a2 1) 0)
        (basis 1 (mkW x0 x1 x2 1) (mkW a0 a1 a2 1) 1)
        (basis 2 (mkW x0 x1 x2 2) (mkW a0 a1 a2 2) 0)
        (basis 2 (mkW x0 x1 x2 2) (mkW a0 a1 a2 2) 1) =
      ampCanon α b c d e p0.1 p0.2 p1.1 p1.2 p2.1 p2.2 /
        ((Real.sqrt n0 : ℂ) * (Real.sqrt n1 : ℂ) * (Real.sqrt n2 : ℂ)) := by
    change ampCanon α b c d e
      (mkBasis2 (u 0 x0).1 (u 0 x0).2 a0 0) (mkBasis2 (u 0 x0).1 (u 0 x0).2 a0 1)
      (mkBasis2 (u 1 x1).1 (u 1 x1).2 a1 0) (mkBasis2 (u 1 x1).1 (u 1 x1).2 a1 1)
      (mkBasis2 (u 2 x2).1 (u 2 x2).2 a2 0) (mkBasis2 (u 2 x2).1 (u 2 x2).2 a2 1) = _
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    dsimp only [p0, p1, p2, n0, n1, n2, ampCanon]
    simp only [star_div₀, hstar_r]
    ring
  rw [hamp, map_div₀, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    Complex.normSq_ofReal, ← sq, ← sq, ← sq,
    Real.sq_sqrt (hu 0 x0).le, Real.sq_sqrt (hu 1 x1).le, Real.sq_sqrt (hu 2 x2).le]

private lemma sma_for_angle {α : ℂ} {b c d e : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b ≤ ‖α‖) (_he : 0 ≤ e)
    (t : ℝ) (hsa : 0 < Real.sin t) (hca : 0 < Real.cos t)
    (hpos :
      let a := ‖α‖
      let ca := Real.cos t
      let sa := Real.sin t
      let η1 := c ^ 4 * sa ^ 2 + a ^ 4 * ca ^ 2
      let η2 := c ^ 2 * sa ^ 2 + (b * ca + e * sa) ^ 2
      let F := a ^ 2 * c ^ 2 * sa * ca + (a ^ 2 * e * ca - b * c ^ 2 * sa) * (b * ca + e * sa)
      0 < c ^ 2 * sa ^ 2 - c ^ 6 * sa ^ 2 / η1 - F ^ 2 / (η1 * η2)) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α b c d e) basis) := by
  let a : ℝ := ‖α‖
  let ca := Real.cos t
  let sa := Real.sin t
  let η1 := c ^ 4 * sa ^ 2 + a ^ 4 * ca ^ 2
  let η2 := c ^ 2 * sa ^ 2 + (b * ca + e * sa) ^ 2
  let F := a ^ 2 * c ^ 2 * sa * ca + (a ^ 2 * e * ca - b * c ^ 2 * sa) * (b * ca + e * sa)
  have ha_pos : 0 < a := lt_of_lt_of_le (lt_trans hc hcb) hba
  have hα_sq : star α * α = ((a ^ 2 : ℝ) : ℂ) := by
    rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
  have hα_ns : Complex.normSq α = a ^ 2 := Complex.normSq_eq_norm_sq α
  let u : Site3 → Fin 2 → ℂ × ℂ := fun i s =>
    match i, s with
    | 0, 0 => ((ca : ℂ), (sa : ℂ))
    | 0, 1 => (((-c ^ 2 * sa : ℝ) : ℂ), ((a ^ 2 * ca : ℝ) : ℂ))
    | 1, 0 => (1, 0)
    | 1, 1 => (((c * sa : ℝ) : ℂ), (((b * ca + e * sa : ℝ)) : ℂ))
    | 2, 0 => (0, 1)
    | 2, 1 => (α * (ca : ℂ), ((c * sa : ℝ) : ℂ))
  have hη1 : 0 < η1 := by positivity
  have hη2 : 0 < η2 := by positivity
  have hη3 : 0 < a ^ 2 * ca ^ 2 + c ^ 2 * sa ^ 2 := by positivity
  have hcs : ca * ca + sa * sa = 1 := by rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq t
  have hu : ∀ i s, 0 < Complex.normSq (u i s).1 + Complex.normSq (u i s).2 := by
    intro i s
    fin_cases i <;> fin_cases s <;> simp only [u, Complex.normSq_ofReal, Complex.normSq_one,
      Complex.normSq_zero, map_mul, hα_ns]
    · linarith
    · have : (-c ^ 2 * sa) * (-c ^ 2 * sa) + a ^ 2 * ca * (a ^ 2 * ca) = η1 := by
        dsimp only [η1]; ring
      linarith
    · norm_num
    · have : c * sa * (c * sa) + (b * ca + e * sa) * (b * ca + e * sa) = η2 := by
        dsimp only [η2]; ring
      linarith
    · norm_num
    · have : a ^ 2 * (ca * ca) + c * sa * (c * sa) = a ^ 2 * ca ^ 2 + c ^ 2 * sa ^ 2 := by ring
      linarith
  let basis := fun i s => mkBasis2 (u i s).1 (u i s).2
  refine ⟨basis, fun i s => isUnitary2_mkBasis2 (hu i s), fun hns => ?_⟩
  have hle := ns2_bellI_le_zero hns
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hp000 : born3 (canonicalState α b c d e) basis (mkW 0 0 0) (mkW 0 0 0) = c ^ 2 * sa ^ 2 := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, u, ampCanon, hstar_real, star_one, star_zero,
      Complex.normSq_ofReal, Complex.normSq_one, Complex.normSq_zero, mul_zero, zero_mul,
      add_zero, zero_add, mul_one, hcs, div_one]
    have hmul : (sa : ℂ) * (c : ℂ) = ((sa * c : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, Complex.normSq_ofReal]; ring
  have hp100 : born3 (canonicalState α b c d e) basis (mkW 1 0 0) (mkW 1 0 0) = c ^ 6 * sa ^ 2 / η1 := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u, ampCanon, hstar_real, star_one, star_zero,
      star_neg, Complex.normSq_ofReal, Complex.normSq_one, Complex.normSq_zero, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    have hden : (-c ^ 2 * sa) * (-c ^ 2 * sa) + a ^ 2 * ca * (a ^ 2 * ca) = η1 := by
      dsimp only [η1]; ring
    have htop : ((-c ^ 2 * sa : ℝ) : ℂ) * (c : ℂ) = ((-c ^ 3 * sa : ℝ) : ℂ) := by push_cast; ring
    rw [hden, htop, Complex.normSq_ofReal]; ring
  have hp010 : born3 (canonicalState α b c d e) basis (mkW 0 1 0) (mkW 0 1 0) = 0 := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u, ampCanon, hstar_real, star_one, star_zero,
      star_neg, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hzero : (ca : ℂ) * ((c * sa : ℝ) : ℂ) * (b : ℂ) +
        (sa : ℂ) * -((b * ca + e * sa : ℝ) : ℂ) * (c : ℂ) +
        (sa : ℂ) * ((c * sa : ℝ) : ℂ) * (e : ℂ) = 0 := by push_cast; ring
    rw [hzero, map_zero, zero_div]
  have hp001 : born3 (canonicalState α b c d e) basis (mkW 0 0 1) (mkW 0 0 1) = 0 := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u, ampCanon, hstar_real, star_one, star_zero,
      star_neg, star_mul', star_star, mul_zero, zero_mul, add_zero, mul_one]
    have hzero : (ca : ℂ) * -((c * sa : ℝ) : ℂ) * α + (sa : ℂ) * (α * (ca : ℂ)) * (c : ℂ) = 0 := by
      push_cast; ring
    rw [hzero, map_zero, zero_div]
  have hp101 : born3 (canonicalState α b c d e) basis (mkW 1 0 1) (mkW 0 0 0) = 0 := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, u, ampCanon, hstar_real, star_one, star_zero, star_mul',
      mul_zero, zero_mul, add_zero, mul_one]
    have hzero : ((-c ^ 2 * sa : ℝ) : ℂ) * (star α * (ca : ℂ)) * α +
        ((a ^ 2 * ca : ℝ) : ℂ) * ((c * sa : ℝ) : ℂ) * (c : ℂ) = 0 := by
      calc ((-c ^ 2 * sa : ℝ) : ℂ) * (star α * (ca : ℂ)) * α +
            ((a ^ 2 * ca : ℝ) : ℂ) * ((c * sa : ℝ) : ℂ) * (c : ℂ)
          = ((-c ^ 2 * sa : ℝ) : ℂ) * (ca : ℂ) * (star α * α) +
            ((a ^ 2 * ca : ℝ) : ℂ) * ((c * sa : ℝ) : ℂ) * (c : ℂ) := by ring
        _ = ((-c ^ 2 * sa : ℝ) : ℂ) * (ca : ℂ) * ((a ^ 2 : ℝ) : ℂ) +
            ((a ^ 2 * ca : ℝ) : ℂ) * ((c * sa : ℝ) : ℂ) * (c : ℂ) := by rw [hα_sq]
        _ = 0 := by push_cast; ring
    rw [hzero, map_zero, zero_div]
  have hp110 : born3 (canonicalState α b c d e) basis (mkW 1 1 0) (mkW 0 0 0) = F ^ 2 / (η1 * η2) := by
    rw [born3_mkBasis2_canonical α b c d e u hu]
    simp only [pickVec, ↓reduceIte, u, ampCanon, hstar_real, star_one, star_zero,
      Complex.normSq_ofReal, Complex.normSq_one, Complex.normSq_zero, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    have hnum : ((-c ^ 2 * sa : ℝ) : ℂ) * ((b * ca + e * sa : ℝ) : ℂ) * (b : ℂ) +
        ((a ^ 2 * ca : ℝ) : ℂ) * ((c * sa : ℝ) : ℂ) * (c : ℂ) +
        ((a ^ 2 * ca : ℝ) : ℂ) * ((b * ca + e * sa : ℝ) : ℂ) * (e : ℂ) = (F : ℂ) := by
      dsimp only [F]; push_cast; ring
    have hden1 : (-c ^ 2 * sa) * (-c ^ 2 * sa) + a ^ 2 * ca * (a ^ 2 * ca) = η1 := by
      dsimp only [η1]; ring
    have hden2 : c * sa * (c * sa) + (b * ca + e * sa) * (b * ca + e * sa) = η2 := by
      dsimp only [η2]; ring
    rw [hnum, hden1, hden2, Complex.normSq_ofReal, ← sq]
  unfold bellI at hle
  rw [hp000, hp100, hp010, hp001, hp110, hp101] at hle
  linarith

private lemma sma_violates {α : ℂ} {b c d e : ℝ}
    (hc : 0 < c) (hcb : c < b) (hba : b ≤ ‖α‖) (he : 0 ≤ e) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α b c d e) basis) := by
  let a : ℝ := ‖α‖
  have ha_pos : 0 < a := lt_of_lt_of_le (lt_trans hc hcb) hba
  rcases eq_or_lt_of_le he with rfl | he_pos
  · -- e = 0: take t = π / 4
    have hsa : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hca : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    refine sma_for_angle hc hcb hba le_rfl (Real.pi / 4) hsa hca ?_
    have hs2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hc2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    set η1 := c ^ 4 * Real.sin (Real.pi / 4) ^ 2 + a ^ 4 * Real.cos (Real.pi / 4) ^ 2
    set η2 := c ^ 2 * Real.sin (Real.pi / 4) ^ 2 +
      (b * Real.cos (Real.pi / 4) + 0 * Real.sin (Real.pi / 4)) ^ 2
    have hη1 : η1 = (c ^ 4 + a ^ 4) / 2 := by dsimp only [η1]; rw [hs2, hc2]; ring
    have hη2 : η2 = (c ^ 2 + b ^ 2) / 2 := by
      dsimp only [η2]; rw [zero_mul, add_zero, mul_pow, hs2, hc2]; ring
    have hη1_pos : 0 < η1 := by rw [hη1]; positivity
    have hη2_pos : 0 < η2 := by rw [hη2]; positivity
    have hF : a ^ 2 * c ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
        (a ^ 2 * 0 * Real.cos (Real.pi / 4) - b * c ^ 2 * Real.sin (Real.pi / 4)) *
          (b * Real.cos (Real.pi / 4) + 0 * Real.sin (Real.pi / 4)) =
        c ^ 2 * (a ^ 2 - b ^ 2) / 2 := by
      have : a ^ 2 * c ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
          (a ^ 2 * 0 * Real.cos (Real.pi / 4) - b * c ^ 2 * Real.sin (Real.pi / 4)) *
            (b * Real.cos (Real.pi / 4) + 0 * Real.sin (Real.pi / 4)) =
          c ^ 2 * (a ^ 2 - b ^ 2) * (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) := by ring
      rw [this, hsc]; ring
    change 0 < c ^ 2 * Real.sin (Real.pi / 4) ^ 2 - c ^ 6 * Real.sin (Real.pi / 4) ^ 2 / η1 -
      (a ^ 2 * c ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
        (a ^ 2 * 0 * Real.cos (Real.pi / 4) - b * c ^ 2 * Real.sin (Real.pi / 4)) *
          (b * Real.cos (Real.pi / 4) + 0 * Real.sin (Real.pi / 4))) ^ 2 / (η1 * η2)
    rw [hF, hs2]
    have h4pos : 0 < 4 * η1 * η2 := by positivity
    suffices hclear : 0 < (c ^ 2 * (1 / 2) - c ^ 6 * (1 / 2) / η1 -
        (c ^ 2 * (a ^ 2 - b ^ 2) / 2) ^ 2 / (η1 * η2)) * (4 * η1 * η2) by
      exact pos_of_mul_pos_left hclear h4pos.le
    have hrewrite :
        (c ^ 2 * (1 / 2) - c ^ 6 * (1 / 2) / η1 - (c ^ 2 * (a ^ 2 - b ^ 2) / 2) ^ 2 / (η1 * η2)) *
          (4 * η1 * η2) =
        c ^ 2 * (((b ^ 2 + c ^ 2) / 2) * ((a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2)) -
          c ^ 2 * (a ^ 2 - b ^ 2) ^ 2) := by
      field_simp [hη1_pos.ne', hη2_pos.ne']
      rw [hη1, hη2]; ring
    rw [hrewrite]
    have h1 : c ^ 2 < (b ^ 2 + c ^ 2) / 2 := by nlinarith
    have h2 : a ^ 2 - b ^ 2 < a ^ 2 - c ^ 2 := by nlinarith
    have h3 : a ^ 2 - b ^ 2 < a ^ 2 + c ^ 2 := by nlinarith
    have h4 : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
    have h5 : (a ^ 2 - b ^ 2) ^ 2 ≤ (a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2) := by
      have : (a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) ≤ (a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2) :=
        mul_le_mul h2.le h3.le h4 (by linarith)
      simpa [sq] using this
    have h6 : 0 < (a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2) := mul_pos (by linarith) (by linarith)
    have h7 : c ^ 2 * (a ^ 2 - b ^ 2) ^ 2 <
        ((b ^ 2 + c ^ 2) / 2) * ((a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2)) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h5 (sq_nonneg c))
        (mul_lt_mul_of_pos_right h1 h6)
    exact mul_pos (sq_pos_of_pos hc) (sub_pos.mpr h7)
  · -- e > 0: IVT on [0, π/2]
    let g : ℝ → ℝ := fun t =>
      a ^ 2 * c ^ 2 * Real.sin t * Real.cos t +
      (a ^ 2 * e * Real.cos t - b * c ^ 2 * Real.sin t) * (b * Real.cos t + e * Real.sin t)
    have hg_cont : Continuous g := by fun_prop
    have hb_pos : 0 < b := lt_trans hc hcb
    have hg0 : 0 < g 0 := by simp [g]; positivity
    have hgpi : g (Real.pi / 2) < 0 := by
      simp [g]
      have : 0 < b * c ^ 2 * e := by positivity
      linarith
    have h0le : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    have hmem : (0 : ℝ) ∈ Set.Icc (g (Real.pi / 2)) (g 0) := ⟨hgpi.le, hg0.le⟩
    obtain ⟨t, ⟨ht0, htpi⟩, hgt⟩ := intermediate_value_Icc' h0le hg_cont.continuousOn hmem
    have ht0_lt : 0 < t := by
      rcases eq_or_lt_of_le ht0 with rfl | h
      · linarith
      · exact h
    have htpi_lt : t < Real.pi / 2 := by
      rcases eq_or_lt_of_le htpi with rfl | h
      · linarith
      · exact h
    have hsa : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0_lt (by linarith [Real.pi_pos])
    have hca : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi_lt⟩
    refine sma_for_angle hc hcb hba he_pos.le t hsa hca ?_
    change 0 < c ^ 2 * Real.sin t ^ 2 -
      c ^ 6 * Real.sin t ^ 2 / (c ^ 4 * Real.sin t ^ 2 + a ^ 4 * Real.cos t ^ 2) -
      g t ^ 2 / _
    rw [hgt, zero_pow two_ne_zero, zero_div, sub_zero]
    set η1 := c ^ 4 * Real.sin t ^ 2 + a ^ 4 * Real.cos t ^ 2
    have hη1_pos : 0 < η1 := by positivity
    have hsub : η1 - c ^ 4 = (a ^ 4 - c ^ 4) * Real.cos t ^ 2 := by
      have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      dsimp only [η1]; rw [hsc]; ring
    have hdiff : c ^ 2 * Real.sin t ^ 2 - c ^ 6 * Real.sin t ^ 2 / η1 =
        c ^ 2 * Real.sin t ^ 2 * ((a ^ 4 - c ^ 4) * Real.cos t ^ 2) / η1 := by
      rw [← hsub]; field_simp [hη1_pos.ne']
    rw [hdiff]
    have hac : c < a := lt_of_lt_of_le hcb hba
    have hca2 : 0 < a ^ 2 - c ^ 2 := by
      have : a ^ 2 - c ^ 2 = (a - c) * (a + c) := by ring
      rw [this]; exact mul_pos (sub_pos.mpr hac) (add_pos ha_pos hc)
    have ha4c4 : 0 < a ^ 4 - c ^ 4 := by
      have : a ^ 4 - c ^ 4 = (a ^ 2 - c ^ 2) * (a ^ 2 + c ^ 2) := by ring
      rw [this]; positivity
    positivity

/-! Part 5: Unified Hardy-type violation for states symmetric in parties 1 and 2 -/

private def symVal (α : ℂ) (β γ δ : ℝ) (z : ℂ) : ℂ :=
  let zc := star z
  let M00 := α
  let M01 := (β : ℂ) * zc
  let M10 := (γ : ℂ) * zc
  let M11 := (γ : ℂ) + (δ : ℂ) * zc
  let b0_0 := M00 + M01 * zc
  let b0_1 := M10 + M11 * zc
  let w0 := M00 * star b0_0 + M10 * star b0_1
  let w1 := M01 * star b0_0 + M11 * star b0_1
  (-star w1) + zc * star w0

private lemma sym_hardy_of_z {α : ℂ} {β γ δ : ℝ} (z : ℂ)
    (hdet : α * ((γ : ℂ) + (δ : ℂ) * star z) - ((β : ℂ) * star z) * ((γ : ℂ) * star z) ≠ 0)
    (hval : symVal α β γ δ z ≠ 0) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α β γ γ δ) basis) := by
  let zc := star z
  let M00 : ℂ := α
  let M01 : ℂ := (β : ℂ) * zc
  let M10 : ℂ := (γ : ℂ) * zc
  let M11 : ℂ := (γ : ℂ) + (δ : ℂ) * zc
  let det : ℂ := M00 * M11 - M01 * M10
  have hdet' : det ≠ 0 := hdet
  let b0_0 : ℂ := M00 + M01 * zc
  let b0_1 : ℂ := M10 + M11 * zc
  let w0 : ℂ := M00 * star b0_0 + M10 * star b0_1
  let w1 : ℂ := M01 * star b0_0 + M11 * star b0_1
  let b1_0 : ℂ := -star w1
  let b1_1 : ℂ := star w0
  let a0_0 : ℂ := star ((M11 * b1_0 - M10 * b1_1) / det)
  let a0_1 : ℂ := star ((-M01 * b1_0 + M00 * b1_1) / det)
  have hval' : b1_0 + zc * b1_1 ≠ 0 := hval
  have hb1_ne : b1_0 ≠ 0 ∨ b1_1 ≠ 0 := by
    by_contra h; push Not at h
    apply hval'; simp [h.1, h.2]
  have hb0_ne : b0_0 ≠ 0 ∨ b0_1 ≠ 0 := by
    by_contra h; push Not at h
    have hw0 : w0 = 0 := by simp [w0, h.1, h.2]
    have hw1 : w1 = 0 := by simp [w1, h.1, h.2]
    rcases hb1_ne with hb | hb <;> simp [b1_0, b1_1, hw0, hw1] at hb
  have ha0_ne : a0_0 ≠ 0 ∨ a0_1 ≠ 0 := by
    by_contra h; push Not at h
    have h1 : M11 * b1_0 - M10 * b1_1 = 0 := by
      have h0 : (M11 * b1_0 - M10 * b1_1) / det = 0 := by
        have := congr_arg star h.1; simpa [a0_0] using this
      exact (div_eq_zero_iff.mp h0).resolve_right hdet'
    have h2 : -M01 * b1_0 + M00 * b1_1 = 0 := by
      have h0 : (-M01 * b1_0 + M00 * b1_1) / det = 0 := by
        have := congr_arg star h.2; simpa [a0_1] using this
      exact (div_eq_zero_iff.mp h0).resolve_right hdet'
    have hb10 : det * b1_0 = 0 := by
      calc det * b1_0 = M00 * (M11 * b1_0 - M10 * b1_1) + M10 * (-M01 * b1_0 + M00 * b1_1) := by
            dsimp only [det]; ring
        _ = 0 := by rw [h1, h2]; ring
    have hb11 : det * b1_1 = 0 := by
      calc det * b1_1 = M01 * (M11 * b1_0 - M10 * b1_1) + M11 * (-M01 * b1_0 + M00 * b1_1) := by
            dsimp only [det]; ring
        _ = 0 := by rw [h1, h2]; ring
    rcases hb1_ne with hb | hb
    · exact hb ((mul_eq_zero.mp hb10).resolve_left hdet')
    · exact hb ((mul_eq_zero.mp hb11).resolve_left hdet')
  have hns_pos : ∀ {x y : ℂ}, x ≠ 0 ∨ y ≠ 0 → 0 < Complex.normSq x + Complex.normSq y := by
    intro x y hxy
    rcases hxy with hx | hy
    · linarith [Complex.normSq_pos.mpr hx, Complex.normSq_nonneg y]
    · linarith [Complex.normSq_pos.mpr hy, Complex.normSq_nonneg x]
  let u : Site3 → Fin 2 → ℂ × ℂ := fun i s =>
    match i, s with
    | 0, 0 => (a0_0, a0_1)
    | 0, 1 => (b0_0, b0_1)
    | 1, 0 => (1, z)
    | 1, 1 => (b1_0, b1_1)
    | 2, 0 => (1, z)
    | 2, 1 => (b1_0, b1_1)
  have hu : ∀ i s, 0 < Complex.normSq (u i s).1 + Complex.normSq (u i s).2 := by
    intro i s
    fin_cases i <;> fin_cases s <;> dsimp only [u]
    · exact hns_pos ha0_ne
    · exact hns_pos hb0_ne
    · exact hns_pos (Or.inl one_ne_zero)
    · exact hns_pos hb1_ne
    · exact hns_pos (Or.inl one_ne_zero)
    · exact hns_pos hb1_ne
  let basis := fun i s => mkBasis2 (u i s).1 (u i s).2
  refine ⟨basis, fun i s => isUnitary2_mkBasis2 (hu i s), fun hns => ?_⟩
  have hle := ns2_bellI_le_zero hns
  have hM_eq : ∀ p0 p1 q0 q1 : ℂ,
      ampCanon α β γ γ δ p0 p1 q0 q1 1 z =
      star p0 * (M00 * star q0 + M01 * star q1) + star p1 * (M10 * star q0 + M11 * star q1) := by
    intro p0 p1 q0 q1
    simp only [ampCanon, M00, M01, M10, M11, zc, star_one]; ring
  have hM_sym : ∀ p0 p1 q0 q1 : ℂ,
      ampCanon α β γ γ δ p0 p1 1 z q0 q1 = ampCanon α β γ γ δ p0 p1 q0 q1 1 z := by
    intro p0 p1 q0 q1; unfold ampCanon; ring
  have ha0_eq1 : M00 * star a0_0 + M10 * star a0_1 = b1_0 := by
    simp only [a0_0, a0_1, star_star]
    field_simp [hdet']
    dsimp only [det]; ring
  have ha0_eq2 : M01 * star a0_0 + M11 * star a0_1 = b1_1 := by
    simp only [a0_0, a0_1, star_star]
    field_simp [hdet']
    dsimp only [det]; ring
  have hp000_pos : 0 < born3 (canonicalState α β γ γ δ) basis (mkW 0 0 0) (mkW 0 0 0) := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, u]
    have hamp : ampCanon α β γ γ δ a0_0 a0_1 1 z 1 z = b1_0 + zc * b1_1 := by
      rw [hM_eq]
      calc star a0_0 * (M00 * star 1 + M01 * star z) + star a0_1 * (M10 * star 1 + M11 * star z)
          = (M00 * star a0_0 + M10 * star a0_1) + zc * (M01 * star a0_0 + M11 * star a0_1) := by
            simp only [star_one, zc]; ring
        _ = b1_0 + zc * b1_1 := by rw [ha0_eq1, ha0_eq2]
    rw [hamp]
    exact div_pos (Complex.normSq_pos.mpr hval') (mul_pos (mul_pos (hu 0 0) (hu 1 0)) (hu 2 0))
  have hp100 : born3 (canonicalState α β γ γ δ) basis (mkW 1 0 0) (mkW 1 0 0) = 0 := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u]
    have hamp : ampCanon α β γ γ δ (-star b0_1) (star b0_0) 1 z 1 z = 0 := by
      rw [hM_eq]; simp only [star_neg, star_star, star_one, zc, b0_0, b0_1]; ring
    rw [hamp, map_zero, zero_div]
  have hp010 : born3 (canonicalState α β γ γ δ) basis (mkW 0 1 0) (mkW 0 1 0) = 0 := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u]
    have hamp : ampCanon α β γ γ δ a0_0 a0_1 (-star b1_1) (star b1_0) 1 z = 0 := by
      rw [hM_eq]
      calc star a0_0 * (M00 * star (-star b1_1) + M01 * star (star b1_0)) +
            star a0_1 * (M10 * star (-star b1_1) + M11 * star (star b1_0))
          = -b1_1 * (M00 * star a0_0 + M10 * star a0_1) +
            b1_0 * (M01 * star a0_0 + M11 * star a0_1) := by simp only [star_neg, star_star]; ring
        _ = -b1_1 * b1_0 + b1_0 * b1_1 := by rw [ha0_eq1, ha0_eq2]
        _ = 0 := by ring
    rw [hamp, map_zero, zero_div]
  have hp001 : born3 (canonicalState α β γ γ δ) basis (mkW 0 0 1) (mkW 0 0 1) = 0 := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, one_ne_zero, u]
    have hamp : ampCanon α β γ γ δ a0_0 a0_1 1 z (-star b1_1) (star b1_0) = 0 := by
      rw [hM_sym, hM_eq]
      calc star a0_0 * (M00 * star (-star b1_1) + M01 * star (star b1_0)) +
            star a0_1 * (M10 * star (-star b1_1) + M11 * star (star b1_0))
          = -b1_1 * (M00 * star a0_0 + M10 * star a0_1) +
            b1_0 * (M01 * star a0_0 + M11 * star a0_1) := by simp only [star_neg, star_star]; ring
        _ = -b1_1 * b1_0 + b1_0 * b1_1 := by rw [ha0_eq1, ha0_eq2]
        _ = 0 := by ring
    rw [hamp, map_zero, zero_div]
  have hp110 : born3 (canonicalState α β γ γ δ) basis (mkW 1 1 0) (mkW 0 0 0) = 0 := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, u]
    have hamp : ampCanon α β γ γ δ b0_0 b0_1 b1_0 b1_1 1 z = 0 := by
      rw [hM_eq]
      calc star b0_0 * (M00 * star b1_0 + M01 * star b1_1) +
            star b0_1 * (M10 * star b1_0 + M11 * star b1_1)
          = star b1_0 * w0 + star b1_1 * w1 := by dsimp only [w0, w1]; ring
        _ = 0 := by simp only [b1_0, b1_1, star_neg, star_star]; ring
    rw [hamp, map_zero, zero_div]
  have hp101 : born3 (canonicalState α β γ γ δ) basis (mkW 1 0 1) (mkW 0 0 0) = 0 := by
    rw [born3_mkBasis2_canonical α β γ γ δ u hu]
    simp only [pickVec, ↓reduceIte, u]
    have hamp : ampCanon α β γ γ δ b0_0 b0_1 1 z b1_0 b1_1 = 0 := by
      rw [hM_sym, hM_eq]
      calc star b0_0 * (M00 * star b1_0 + M01 * star b1_1) +
            star b0_1 * (M10 * star b1_0 + M11 * star b1_1)
          = star b1_0 * w0 + star b1_1 * w1 := by dsimp only [w0, w1]; ring
        _ = 0 := by simp only [b1_0, b1_1, star_neg, star_star]; ring
    rw [hamp, map_zero, zero_div]
  unfold bellI at hle
  rw [hp100, hp010, hp001, hp110, hp101] at hle
  linarith

private lemma exists_pos_nat_poly_ne_zero (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ P.eval (r : ℂ) ≠ 0 := by
  by_contra h
  push Not at h
  have hsub : ((Finset.range (P.natDegree + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ))).val ⊆
      P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot]
    have hr : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    simpa using h ((k + 1 : ℕ) : ℝ) hr
  have hcard1 : ((Finset.range (P.natDegree + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ))).card =
      P.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have : a + 1 = b + 1 := Nat.cast_injective hab
      omega
  have hcard2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hle : ((Finset.range (P.natDegree + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ))).card ≤
      P.roots.card := by
    have hnd := ((Finset.range (P.natDegree + 1)).image (fun k : ℕ => ((k + 1 : ℕ) : ℂ))).nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hsub)
  omega

private lemma sym_hardy_violates {α : ℂ} {β γ δ : ℝ}
    (hα : 0 < ‖α‖) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (_hδ : 0 ≤ δ)
    (hβα : β ≤ ‖α‖) (hγα : γ ≤ ‖α‖) (_hδα : δ ≤ ‖α‖)
    (hgd : 0 < γ ∨ 0 < δ) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α β γ γ δ) basis) := by
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα
  by_cases hex : α = -(‖α‖ : ℂ) ∧ β = ‖α‖ ∧ γ = ‖α‖ ∧ δ = 0
  · -- Exceptional GHZ-in-X-basis point: z = 2 * I
    rcases hex with ⟨hα_eq, hβ_eq, hγ_eq, hδ_eq⟩
    set a : ℝ := ‖α‖
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hstar2I : star (2 * Complex.I) = -2 * Complex.I := by
      rw [star_mul', Complex.star_def, Complex.conj_I, map_ofNat]; ring
    refine sym_hardy_of_z (2 * Complex.I) ?_ ?_
    · rw [hα_eq, hβ_eq, hγ_eq, hδ_eq, hstar2I]
      simp only [Complex.ofReal_zero]
      have hcalc : -(a : ℂ) * ((a : ℂ) + 0 * (-2 * Complex.I)) -
          (a : ℂ) * (-2 * Complex.I) * ((a : ℂ) * (-2 * Complex.I)) = 3 * (a : ℂ) ^ 2 := by
        ring_nf; rw [hI2]; ring
      rw [hcalc]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha_ne)
    · rw [hα_eq, hβ_eq, hγ_eq, hδ_eq]
      unfold symVal
      have hstar_a : star (a : ℂ) = (a : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hstar_m2I : star (-2 * Complex.I) = 2 * Complex.I := by
        rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, map_ofNat]; ring
      simp only [hstar2I, Complex.ofReal_zero, zero_mul, add_zero, star_add, star_mul', star_neg,
        hstar_a, hstar_m2I]
      have hcalc2 :
          -((a : ℂ) * (2 * Complex.I) * (-(a : ℂ) + (a : ℂ) * (-2 * Complex.I) * (-2 * Complex.I)) +
              (a : ℂ) * ((a : ℂ) * (-2 * Complex.I) + (a : ℂ) * (-2 * Complex.I))) +
          -2 * Complex.I *
            (-(a : ℂ) * (-(a : ℂ) + (a : ℂ) * (-2 * Complex.I) * (-2 * Complex.I)) +
              (a : ℂ) * (2 * Complex.I) * ((a : ℂ) * (-2 * Complex.I) + (a : ℂ) * (-2 * Complex.I))) =
          -12 * Complex.I * (a : ℂ) ^ 2 := by
        ring_nf; rw [hI3]; ring
      rw [hcalc2]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 ha_ne)
  · -- Non-exceptional case: product of det(r) and val(r) is a nonzero polynomial in real r
    let Pdet : Polynomial ℂ :=
      Polynomial.C (α * (γ : ℂ)) +
      Polynomial.C (α * (δ : ℂ)) * Polynomial.X -
      Polynomial.C ((β : ℂ) * (γ : ℂ)) * Polynomial.X ^ 2
    let c1 : ℂ := ((Complex.normSq α : ℝ) : ℂ) - α * (β : ℂ) - 2 * ((γ : ℂ) ^ 2)
    let c2 : ℂ := -3 * (γ : ℂ) * (δ : ℂ)
    let c3 : ℂ := star α * (β : ℂ) + 2 * ((γ : ℂ) ^ 2) - (β : ℂ) ^ 2 - (δ : ℂ) ^ 2
    let c4 : ℂ := (γ : ℂ) * (δ : ℂ)
    let Pval : Polynomial ℂ :=
      Polynomial.C c1 * Polynomial.X +
      Polynomial.C c2 * Polynomial.X ^ 2 +
      Polynomial.C c3 * Polynomial.X ^ 3 +
      Polynomial.C c4 * Polynomial.X ^ 4
    have hPdet_ne : Pdet ≠ 0 := by
      intro h0
      rcases hgd with hγ_pos | hδ_pos
      · have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff 0) h0
        simp only [Pdet, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
        norm_num at hcoeff
        rcases hcoeff with h1 | h2
        · exact hα_ne h1
        · exact hγ_pos.ne' h2
      · have hcoeff := congr_arg (fun p : Polynomial ℂ => p.coeff 1) h0
        simp only [Pdet, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
        norm_num at hcoeff
        rcases hcoeff with h1 | h2
        · exact hα_ne h1
        · exact hδ_pos.ne' h2
    have hPval_ne : Pval ≠ 0 := by
      intro h0
      have hc1 : c1 = 0 := by
        have h := congr_arg (fun p : Polynomial ℂ => p.coeff 1) h0
        simp [Pval] at h; exact h
      have hc3 : c3 = 0 := by
        have h := congr_arg (fun p : Polynomial ℂ => p.coeff 3) h0
        simp [Pval] at h; exact h
      have hc4 : c4 = 0 := by
        have h := congr_arg (fun p : Polynomial ℂ => p.coeff 4) h0
        simp [Pval] at h; exact h
      have hγδ : γ * δ = 0 := Complex.ofReal_injective (by simpa [c4] using hc4)
      rcases mul_eq_zero.mp hγδ with hγ0 | hδ0
      · -- γ = 0, so δ > 0
        have hδ_pos : 0 < δ := hgd.resolve_left (by linarith)
        have hre : (c1 + c3).re = 0 := by rw [hc1, hc3, add_zero, Complex.zero_re]
        have hre_calc : (c1 + c3).re = ‖α‖ ^ 2 - β ^ 2 - δ ^ 2 := by
          simp only [c1, c3, hγ0, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
            add_zero, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.normSq_eq_norm_sq, sq]
          ring
        have hc1_eq : α * (β : ℂ) = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          have : c1 = ((‖α‖ ^ 2 : ℝ) : ℂ) - α * (β : ℂ) := by
            simp [c1, hγ0, Complex.normSq_eq_norm_sq]
          rw [this] at hc1; exact (sub_eq_zero.mp hc1).symm
        have hnorm_ab : ‖α‖ * β = ‖α‖ ^ 2 := by
          have := congr_arg norm hc1_eq
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ,
            Real.norm_of_nonneg (sq_nonneg ‖α‖)] at this
          exact this
        have hβ_eq : β = ‖α‖ := by nlinarith
        rw [hre_calc, hβ_eq] at hre
        nlinarith
      · -- δ = 0, so γ > 0
        have hγ_pos : 0 < γ := hgd.resolve_right (by linarith)
        have hre : (c1 + c3).re = 0 := by rw [hc1, hc3, add_zero, Complex.zero_re]
        have hre_calc : (c1 + c3).re = ‖α‖ ^ 2 - β ^ 2 := by
          simp only [c1, c3, hδ0, Complex.ofReal_zero, zero_pow two_ne_zero, sub_zero,
            Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.normSq_eq_norm_sq, sq]
          ring
        rw [hre_calc] at hre
        have hβ_eq : β = ‖α‖ := by nlinarith
        have hc1_eq : α * (‖α‖ : ℂ) = (((‖α‖ ^ 2 - 2 * γ ^ 2 : ℝ)) : ℂ) := by
          have : c1 = (((‖α‖ ^ 2 - 2 * γ ^ 2 : ℝ)) : ℂ) - α * (‖α‖ : ℂ) := by
            simp only [c1, hβ_eq, Complex.normSq_eq_norm_sq]; push_cast; ring
          rw [this] at hc1; exact (sub_eq_zero.mp hc1).symm
        have hnorm_eq : ‖α‖ ^ 2 = |‖α‖ ^ 2 - 2 * γ ^ 2| := by
          have := congr_arg norm hc1_eq
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le, Real.norm_eq_abs] at this
          rw [← sq] at this; exact this
        have hγ_eq : γ = ‖α‖ := by
          rcases le_or_gt 0 (‖α‖ ^ 2 - 2 * γ ^ 2) with hge | hlt
          · rw [abs_of_nonneg hge] at hnorm_eq; nlinarith
          · rw [abs_of_neg hlt] at hnorm_eq; nlinarith
        have hα_eq : α = -(‖α‖ : ℂ) := by
          rw [hγ_eq] at hc1_eq
          have h1 : α * (‖α‖ : ℂ) = (-(‖α‖ : ℂ)) * (‖α‖ : ℂ) := by
            rw [hc1_eq]; push_cast; ring
          exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne') h1
        exact hex ⟨hα_eq, hβ_eq, hγ_eq, hδ0⟩
    obtain ⟨r, _, hPr⟩ := exists_pos_nat_poly_ne_zero (Pdet * Pval) (mul_ne_zero hPdet_ne hPval_ne)
    rw [Polynomial.eval_mul] at hPr
    have hPdet_r : Pdet.eval (r : ℂ) ≠ 0 := (mul_ne_zero_iff.mp hPr).1
    have hPval_r : Pval.eval (r : ℂ) ≠ 0 := (mul_ne_zero_iff.mp hPr).2
    refine sym_hardy_of_z (r : ℂ) ?_ ?_
    · have hstar_r : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have heq : α * ((γ : ℂ) + (δ : ℂ) * star (r : ℂ)) -
          (β : ℂ) * star (r : ℂ) * ((γ : ℂ) * star (r : ℂ)) = Pdet.eval (r : ℂ) := by
        simp only [Pdet, hstar_r, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
        ring
      rw [heq]; exact hPdet_r
    · have hstar_r : star (r : ℂ) = (r : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hstar_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x => by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hαsq : ((Complex.normSq α : ℝ) : ℂ) = star α * α := (star_mul_self_eq_normSq α).symm
      have heq : symVal α β γ δ (r : ℂ) = Pval.eval (r : ℂ) := by
        simp only [symVal, Pval, c1, c2, c3, c4, hstar_r, star_add, star_mul', star_star,
          hstar_real, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, hαsq]
        ring
      rw [heq]; exact hPval_r

/-! Part 6: Main theorem assembly -/

private lemma gme_canonical_not_ce_zero {α : ℂ} {b : ℝ}
    (hgme : IsGME3 (canonicalState α b 0 0 0)) : False := by
  let c : Cut3 := ⟨{0}, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
  apply hgme c
  let u : BlockWord3 c.1 → ℂ := fun w => if w ⟨0, by simp [c]⟩ = 0 then 1 else 0
  let v : BlockWord3 (Finset.univ \ c.1) → ℂ := fun w =>
    match w ⟨1, by simp [c]⟩, w ⟨2, by simp [c]⟩ with
    | 0, 0 => α
    | 1, 1 => (b : ℂ)
    | _, _ => 0
  refine ⟨u, v, fun a => ?_⟩
  have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
  rw [ha]
  generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
    simp [canonicalState, u, v, restrict3, mkW]

private lemma canonical_violates_sorted {α : ℂ} {b c d e : ℝ}
    (hα : 0 < ‖α‖) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hba : b ≤ ‖α‖) (hca : c ≤ ‖α‖) (hda : d ≤ ‖α‖) (hea : e ≤ ‖α‖)
    (hbc : c ≤ b) (hcd : d ≤ c)
    (hgme : IsGME3 (canonicalState α b c d e)) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α b c d e) basis) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · -- c = 0 => d = 0, and GME forces e > 0
    have hd0 : d = 0 := le_antisymm hcd hd
    subst hd0
    rcases eq_or_lt_of_le he with rfl | he_pos
    · exact False.elim (gme_canonical_not_ce_zero hgme)
    · exact sym_hardy_violates hα hb le_rfl he hba (by linarith) hea (Or.inr he_pos)
  · rcases eq_or_lt_of_le hbc with rfl | hcb
    · -- b = c > 0: swap party 0 and party 2 so state is symmetric in parties 1 and 2
      let σ : Equiv.Perm Site3 := Equiv.swap 0 2
      have hswap : (fun a => canonicalState α c c d e (a ∘ σ)) = canonicalState α d c c e := by
        funext a
        have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
        rw [ha]
        generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
        fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
          simp [canonicalState, mkW, σ, Equiv.swap_apply_def]
      obtain ⟨basis', hb', hnot⟩ :=
        sym_hardy_violates hα hd hc_pos.le he hda hca hea (Or.inl hc_pos)
      rw [← hswap] at hnot
      exact perm_transfer σ hb' hnot
    · -- 0 < c < b ≤ ‖α‖: Stachura-Makuta-Augusiak
      exact sma_violates hc_pos hcb hba he

private lemma canonical_violates_any {α : ℂ} {b c d e : ℝ}
    (hα : 0 < ‖α‖) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hba : b ≤ ‖α‖) (hca : c ≤ ‖α‖) (hda : d ≤ ‖α‖) (hea : e ≤ ‖α‖)
    (hgme : IsGME3 (canonicalState α b c d e)) :
    ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α b c d e) basis) := by
  have hperm : ∀ (σ : Equiv.Perm Site3) (b' c' d' : ℝ),
      (fun a => canonicalState α b c d e (a ∘ σ)) = canonicalState α b' c' d' e →
      0 ≤ b' → 0 ≤ c' → 0 ≤ d' → b' ≤ ‖α‖ → c' ≤ ‖α‖ → d' ≤ ‖α‖ → c' ≤ b' → d' ≤ c' →
      ∃ basis, IsOrthoBases basis ∧ ¬ ns2_3 (born3 (canonicalState α b c d e) basis) := by
    intro σ b' c' d' hEq hb' hc' hd' hb'a hc'a hd'a hbc' hcd'
    have hgme' : IsGME3 (canonicalState α b' c' d' e) := hEq ▸ perm_preserves_gme σ hgme
    obtain ⟨basis', hb'o, hnot⟩ :=
      canonical_violates_sorted hα hb' hc' hd' he hb'a hc'a hd'a hea hbc' hcd' hgme'
    rw [← hEq] at hnot
    exact perm_transfer σ hb'o hnot
  let σ01 : Equiv.Perm Site3 := Equiv.swap 0 1
  let σ02 : Equiv.Perm Site3 := Equiv.swap 0 2
  let σ12 : Equiv.Perm Site3 := Equiv.swap 1 2
  let σc1 : Equiv.Perm Site3 := σ01 * σ12
  let σc2 : Equiv.Perm Site3 := σ12 * σ01
  have hswap01 : (fun a => canonicalState α b c d e (a ∘ σ01)) = canonicalState α c b d e := by
    funext a; have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
    rw [ha]; generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      simp [canonicalState, mkW, σ01, Equiv.swap_apply_def]
  have hswap02 : (fun a => canonicalState α b c d e (a ∘ σ02)) = canonicalState α d c b e := by
    funext a; have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
    rw [ha]; generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      simp [canonicalState, mkW, σ02, Equiv.swap_apply_def]
  have hswap12 : (fun a => canonicalState α b c d e (a ∘ σ12)) = canonicalState α b d c e := by
    funext a; have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
    rw [ha]; generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      simp [canonicalState, mkW, σ12, Equiv.swap_apply_def]
  have hcyc1 : (fun a => canonicalState α b c d e (a ∘ σc1)) = canonicalState α d b c e := by
    funext a; have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
    rw [ha]; generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      simp [canonicalState, mkW, σc1, σ01, σ12, Equiv.swap_apply_def]
  have hcyc2 : (fun a => canonicalState α b c d e (a ∘ σc2)) = canonicalState α c d b e := by
    funext a; have ha : a = mkW (a 0) (a 1) (a 2) := by funext i; fin_cases i <;> rfl
    rw [ha]; generalize a 0 = x0; generalize a 1 = x1; generalize a 2 = x2
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;>
      simp [canonicalState, mkW, σc2, σ01, σ12, Equiv.swap_apply_def]
  by_cases h1 : c ≤ b
  · by_cases h2 : d ≤ c
    · exact canonical_violates_sorted hα hb hc hd he hba hca hda hea h1 h2 hgme
    · push Not at h2
      by_cases h3 : d ≤ b
      · exact hperm σ12 b d c hswap12 hb hd hc hba hda hca h3 h2.le
      · push Not at h3
        exact hperm σc1 d b c hcyc1 hd hb hc hda hba hca h3.le h1
  · push Not at h1
    by_cases h2 : d ≤ b
    · exact hperm σ01 c b d hswap01 hc hb hd hca hba hda h1.le h2
    · push Not at h2
      by_cases h3 : d ≤ c
      · exact hperm σc2 c d b hcyc2 hc hd hb hca hda hba h3 h2.le
      · push Not at h3
        exact hperm σ02 d c b hswap02 hd hc hb hda hca hba h3.le h1.le

theorem wishpool_solution : wishpool_target_prop := by
  intro ψ hnorm hgme
  obtain ⟨U, α, b, c, d, e, hU, hα, hb, hc, hd, he, hba, hca, hda, hea, hcanon⟩ :=
    generalized_schmidt_3qubit ψ hnorm
  have hgme' : IsGME3 (canonicalState α b c d e) := hcanon ▸ lu_preserves_gme hU hgme
  obtain ⟨basis', hb', hnot⟩ :=
    canonical_violates_any hα hb hc hd he hba hca hda hea hgme'
  obtain ⟨hb, hborn⟩ := lu_transfer_bases hU hb'
  refine ⟨fun i x a j => ∑ k : Fin 2, U i k j * basis' i x a k, hb, ?_⟩
  change ¬ ns2_3 (born3 ψ (fun i x a j => ∑ k : Fin 2, U i k j * basis' i x a k))
  rw [hborn, hcanon]
  exact hnot
