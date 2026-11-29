import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R11.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R11.H2.R1.H3.R2
-- Credit: @k-sandhu

open scoped Classical

lemma collinear_of_anchor {z p a b t : ℂ} (hpz : p ≠ z)
    (ha : ((p - z) * starRingEnd ℂ (a - z)).im = 0)
    (hb : ((p - z) * starRingEnd ℂ (b - z)).im = 0)
    (ht : ((p - z) * starRingEnd ℂ (t - z)).im = 0) :
    ((b - a) * starRingEnd ℂ (t - a)).im = 0 := by
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    at ha hb ht ⊢
  have h1 : (p.re - z.re) * (b.im - a.im) = (p.im - z.im) * (b.re - a.re) := by
    linear_combination ha - hb
  have h2 : (p.re - z.re) * (t.im - a.im) = (p.im - z.im) * (t.re - a.re) := by
    linear_combination ha - ht
  have hne : p.re - z.re ≠ 0 ∨ p.im - z.im ≠ 0 := by
    by_contra h
    have hre : p.re - z.re = 0 := by
      by_contra hr
      exact h (Or.inl hr)
    have him : p.im - z.im = 0 := by
      by_contra hi
      exact h (Or.inr hi)
    exact hpz (Complex.ext (by linarith) (by linarith))
  rcases hne with hdx | hdy
  · apply mul_left_cancel₀ hdx
    linear_combination -(b.re - a.re) * h2 + (t.re - a.re) * h1
  · apply mul_left_cancel₀ hdy
    linear_combination (t.im - a.im) * h1 - (b.im - a.im) * h2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H1 := by
  intro c hc
  let δ : ℝ := c ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let N : ℕ := Nat.ceil (2 / c) + 1
  refine ⟨δ, hδ, N, ?_⟩
  intro Z Q W D hZN hWZ h5 hQ hcWD hWdeg
  have hnoncol : ∀ F ∈ Q, ∀ z ∈ F, ∀ p ∈ F, p ≠ z → ∀ q ∈ Z, q ∉ F →
      ((p - z) * starRingEnd ℂ (q - z)).im ≠ 0 := by
    intro F hF z hz p hp hpz q hqZ hqF hzero
    rcases hQ F hF with ⟨hFZ, hFcard, hFcol⟩
    have hsub : insert q F ⊆ Z := Finset.insert_subset hqZ hFZ
    have hcard5 : (insert q F).card = 5 := by
      rw [Finset.card_insert_of_notMem hqF, hFcard]
    apply h5 (insert q F) hsub hcard5
    have hanch : ∀ u ∈ insert q F, ((p - z) * starRingEnd ℂ (u - z)).im = 0 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huF
      · exact hzero
      · exact hFcol z hz p hp u huF
    intro a ha b hb t ht
    exact collinear_of_anchor hpz (hanch a ha) (hanch b hb) (hanch t ht)
  have huniq : ∀ F ∈ Q, ∀ G ∈ Q, ∀ z ∈ F, z ∈ G → ∀ p ∈ F, p ∈ G → p ≠ z → F = G := by
    intro F hF G hG z hzF hzG p hpF hpG hpz
    by_contra hne
    have hnotSub : ¬ G ⊆ F := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [(hQ F hF).2.1, (hQ G hG).2.1])).symm
    obtain ⟨q, hqG, hqF⟩ := Finset.not_subset.mp hnotSub
    have hqZ : q ∈ Z := (hQ G hG).1 hqG
    have hzero : ((p - z) * starRingEnd ℂ (q - z)).im = 0 := (hQ G hG).2.2 z hzG p hpG q hqG
    exact hnoncol F hF z hzF p hpF hpz q hqZ hqF hzero
  let P : ℂ → ℂ → ℂ → Prop := fun p q z =>
    ((p - z) * starRingEnd ℂ (q - z)).im ≠ 0 ∧
    (∃ F ∈ Q, p ∈ F ∧ z ∈ F) ∧ (∃ G ∈ Q, q ∈ G ∧ z ∈ G)
  let Valid : ℂ → Finset (ℂ × ℂ) := fun z => (Z ×ˢ Z).filter (fun pq => P pq.1 pq.2 z)
  have hValid_card : ∀ z ∈ W, 9 * (D * (D - 1)) ≤ (Valid z).card := by
    intro z hzW
    let Qz : Finset (Finset ℂ) := Q.filter (fun F => z ∈ F)
    have hD_le : D ≤ Qz.card := hWdeg z hzW
    let Pair : Finset ℂ × Finset ℂ → Finset (ℂ × ℂ) :=
      fun FG => (FG.1.erase z) ×ˢ (FG.2.erase z)
    have hsub : Qz.offDiag.biUnion Pair ⊆ Valid z := by
      intro pq hpq
      rcases Finset.mem_biUnion.mp hpq with ⟨⟨F, G⟩, hFG, hpqP⟩
      rcases Finset.mem_offDiag.mp hFG with ⟨hFQz, hGQz, hFGne⟩
      rcases Finset.mem_filter.mp hFQz with ⟨hFQ, hzF⟩
      rcases Finset.mem_filter.mp hGQz with ⟨hGQ, hzG⟩
      rcases Finset.mem_product.mp hpqP with ⟨hpF', hqG'⟩
      rcases Finset.mem_erase.mp hpF' with ⟨hpz, hpF⟩
      rcases Finset.mem_erase.mp hqG' with ⟨hqz, hqG⟩
      have hpZ : pq.1 ∈ Z := (hQ F hFQ).1 hpF
      have hqZ : pq.2 ∈ Z := (hQ G hGQ).1 hqG
      have hqnotF : pq.2 ∉ F := fun hqF =>
        hFGne (huniq F hFQ G hGQ z hzF hzG pq.2 hqF hqG hqz)
      have hnc : ((pq.1 - z) * starRingEnd ℂ (pq.2 - z)).im ≠ 0 :=
        hnoncol F hFQ z hzF pq.1 hpF hpz pq.2 hqZ hqnotF
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpZ, hqZ⟩,
        hnc, ⟨F, hFQ, hpF, hzF⟩, ⟨G, hGQ, hqG, hzG⟩⟩
    have hdisj : Set.PairwiseDisjoint (Qz.offDiag : Set (Finset ℂ × Finset ℂ)) Pair := by
      intro ⟨F₁, G₁⟩ h₁ ⟨F₂, G₂⟩ h₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hpq₁ hpq₂
      rcases Finset.mem_offDiag.mp h₁ with ⟨hF₁Qz, hG₁Qz, _⟩
      rcases Finset.mem_offDiag.mp h₂ with ⟨hF₂Qz, hG₂Qz, _⟩
      rcases Finset.mem_filter.mp hF₁Qz with ⟨hF₁Q, hzF₁⟩
      rcases Finset.mem_filter.mp hG₁Qz with ⟨hG₁Q, hzG₁⟩
      rcases Finset.mem_filter.mp hF₂Qz with ⟨hF₂Q, hzF₂⟩
      rcases Finset.mem_filter.mp hG₂Qz with ⟨hG₂Q, hzG₂⟩
      rcases Finset.mem_product.mp hpq₁ with ⟨hp₁, hq₁⟩
      rcases Finset.mem_product.mp hpq₂ with ⟨hp₂, hq₂⟩
      rcases Finset.mem_erase.mp hp₁ with ⟨hpz, hpF₁⟩
      rcases Finset.mem_erase.mp hq₁ with ⟨hqz, hqG₁⟩
      rcases Finset.mem_erase.mp hp₂ with ⟨_, hpF₂⟩
      rcases Finset.mem_erase.mp hq₂ with ⟨_, hqG₂⟩
      have hF : F₁ = F₂ := huniq F₁ hF₁Q F₂ hF₂Q z hzF₁ hzF₂ pq.1 hpF₁ hpF₂ hpz
      have hG : G₁ = G₂ := huniq G₁ hG₁Q G₂ hG₂Q z hzG₁ hzG₂ pq.2 hqG₁ hqG₂ hqz
      exact hne (Prod.ext hF hG)
    have hPair_card : ∀ FG ∈ Qz.offDiag, (Pair FG).card = 9 := by
      intro ⟨F, G⟩ hFG
      rcases Finset.mem_offDiag.mp hFG with ⟨hFQz, hGQz, _⟩
      rcases Finset.mem_filter.mp hFQz with ⟨hFQ, hzF⟩
      rcases Finset.mem_filter.mp hGQz with ⟨hGQ, hzG⟩
      dsimp only [Pair]
      rw [Finset.card_product, Finset.card_erase_of_mem hzF, Finset.card_erase_of_mem hzG,
        (hQ F hFQ).2.1, (hQ G hGQ).2.1]
    have hoff_eq : Qz.offDiag.card = Qz.card * (Qz.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hmul_le : D * (D - 1) ≤ Qz.card * (Qz.card - 1) :=
      Nat.mul_le_mul hD_le (Nat.sub_le_sub_right hD_le 1)
    calc 9 * (D * (D - 1))
        ≤ 9 * (Qz.card * (Qz.card - 1)) := Nat.mul_le_mul_left 9 hmul_le
      _ = Qz.offDiag.card * 9 := by rw [hoff_eq, mul_comm]
      _ = ∑ _FG ∈ Qz.offDiag, 9 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ FG ∈ Qz.offDiag, (Pair FG).card :=
          Finset.sum_congr rfl (fun FG hFG => (hPair_card FG hFG).symm)
      _ = (Qz.offDiag.biUnion Pair).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Valid z).card := Finset.card_le_card hsub
  have hZpos : 0 < Z.card := by
    have : 1 ≤ N := Nat.succ_pos _
    omega
  have hZposR : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hZpos
  have hcZ2 : 2 ≤ c * (Z.card : ℝ) := by
    have h1 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / c) : ℝ) ≤ (Z.card : ℝ) := by
      have : Nat.ceil (2 / c) ≤ Z.card := le_trans (Nat.le_succ _) hZN
      exact_mod_cast this
    linarith [(div_le_iff₀ hc).mp (h1.trans h2)]
  have hcZ_le_D : c * (Z.card : ℝ) ≤ (D : ℝ) := by
    have hWZ_card : (W.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_le_card hWZ
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have h1 : (Z.card : ℝ) * (c * (Z.card : ℝ)) ≤ (Z.card : ℝ) * (D : ℝ) := by nlinarith
    exact le_of_mul_le_mul_left h1 hZposR
  have hD2 : 2 ≤ D := by
    have hD2R : (2 : ℝ) ≤ (D : ℝ) := le_trans hcZ2 hcZ_le_D
    exact_mod_cast hD2R
  have hsum_lb : δ * (Z.card : ℝ) ^ 3 ≤ ∑ z ∈ W, ((Valid z).card : ℝ) := by
    have hterm : ∀ z ∈ W, (9 / 2 : ℝ) * (D : ℝ) ^ 2 ≤ ((Valid z).card : ℝ) := by
      intro z hzW
      have h1 : (9 * (D * (D - 1)) : ℕ) ≤ (Valid z).card := hValid_card z hzW
      have h1R : (9 : ℝ) * ((D : ℝ) * ((D - 1 : ℕ) : ℝ)) ≤ ((Valid z).card : ℝ) := by
        exact_mod_cast h1
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one] at h1R
      have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      nlinarith
    have hsum1 : (W.card : ℝ) * ((9 / 2 : ℝ) * (D : ℝ) ^ 2) ≤ ∑ z ∈ W, ((Valid z).card : ℝ) := by
      calc (W.card : ℝ) * ((9 / 2 : ℝ) * (D : ℝ) ^ 2)
          = ∑ _z ∈ W, (9 / 2 : ℝ) * (D : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ W, ((Valid z).card : ℝ) := Finset.sum_le_sum hterm
    have hWnn : (0 : ℝ) ≤ (W.card : ℝ) := by positivity
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := by positivity
    have hstep : δ * (Z.card : ℝ) ^ 3 ≤ (W.card : ℝ) * ((9 / 2 : ℝ) * (D : ℝ) ^ 2) := by
      dsimp only [δ]
      have h1 : c ^ 2 * (Z.card : ℝ) ^ 3 ≤ (W.card : ℝ) * (D : ℝ) ^ 2 := by
        calc c ^ 2 * (Z.card : ℝ) ^ 3
            = (c * (Z.card : ℝ) ^ 2) * (c * (Z.card : ℝ)) := by ring
          _ ≤ ((W.card : ℝ) * (D : ℝ)) * (D : ℝ) :=
              mul_le_mul hcWD hcZ_le_D (by positivity) (by positivity)
          _ = (W.card : ℝ) * (D : ℝ) ^ 2 := by ring
      nlinarith
    exact hstep.trans hsum1
  let S_of : ℂ × ℂ → Finset ℂ := fun pq => W.filter (fun z => P pq.1 pq.2 z)
  have hswap : ∑ z ∈ W, (Valid z).card = ∑ pq ∈ Z ×ˢ Z, (S_of pq).card := by
    calc ∑ z ∈ W, (Valid z).card
        = ∑ z ∈ W, ∑ pq ∈ Z ×ˢ Z, if P pq.1 pq.2 z then 1 else 0 :=
            Finset.sum_congr rfl (fun z _ => Finset.card_filter _ _)
      _ = ∑ pq ∈ Z ×ˢ Z, ∑ z ∈ W, if P pq.1 pq.2 z then 1 else 0 := Finset.sum_comm
      _ = ∑ pq ∈ Z ×ˢ Z, (S_of pq).card :=
            Finset.sum_congr rfl (fun pq _ => (Finset.card_filter _ _).symm)
  have hsum_S : δ * (Z.card : ℝ) ^ 3 ≤ ∑ pq ∈ Z ×ˢ Z, ((S_of pq).card : ℝ) := by
    have hswapR : ∑ z ∈ W, ((Valid z).card : ℝ) = ∑ pq ∈ Z ×ˢ Z, ((S_of pq).card : ℝ) := by
      exact_mod_cast hswap
    rwa [← hswapR]
  have hex : ∃ pq ∈ Z ×ˢ Z, δ * (Z.card : ℝ) ≤ ((S_of pq).card : ℝ) := by
    by_contra h
    have hall : ∀ pq ∈ Z ×ˢ Z, ((S_of pq).card : ℝ) < δ * (Z.card : ℝ) := fun pq hpq =>
      lt_of_not_ge (fun hge => h ⟨pq, hpq, hge⟩)
    have hneZZ : (Z ×ˢ Z).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hZpos
      exact ⟨(z₀, z₀), Finset.mem_product.mpr ⟨hz₀, hz₀⟩⟩
    have hlt : ∑ pq ∈ Z ×ˢ Z, ((S_of pq).card : ℝ) < δ * (Z.card : ℝ) ^ 3 := by
      calc ∑ pq ∈ Z ×ˢ Z, ((S_of pq).card : ℝ)
          < ∑ _pq ∈ Z ×ˢ Z, δ * (Z.card : ℝ) := Finset.sum_lt_sum_of_nonempty hneZZ hall
        _ = ((Z ×ˢ Z).card : ℝ) * (δ * (Z.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = δ * (Z.card : ℝ) ^ 3 := by
            rw [Finset.card_product]
            push_cast
            ring
    linarith
  obtain ⟨⟨p, q⟩, hpq, hScard⟩ := hex
  rcases Finset.mem_product.mp hpq with ⟨hpZ, hqZ⟩
  exact ⟨p, hpZ, q, hqZ, S_of (p, q), Finset.filter_subset _ _, hScard,
    fun z hz => (Finset.mem_filter.mp hz).2⟩
