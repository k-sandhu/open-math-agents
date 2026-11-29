import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R8.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R8.H2.R1
-- Credit: @k-sandhu

namespace OMAR1H1R8H1Aux

open EuclideanGeometry
open scoped Classical

lemma card_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma vertical_le_four {U : Finset ℝ²} (hnc : NonCollinearFor 5 (U : Set ℝ²)) (c : ℝ) :
    (U.filter (fun q => q 0 = c)).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (U.filter (fun q => q 0 = c)).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
  apply hnc (A : Set ℝ²) (fun x hx => (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hx))).1)
    A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hAcard)
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have ha0 : a 0 = c := (Finset.mem_filter.mp (hAsub ha)).2
  rw [collinear_iff_of_mem (p₀ := a) (Finset.mem_coe.mpr ha)]
  refine ⟨EuclideanSpace.single 1 (1 : ℝ), fun p hp => ⟨p 1 - a 1, ?_⟩⟩
  have hp0 : p 0 = c := (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hp))).2
  ext i
  fin_cases i
  · simp [hp0, ha0]
  · simp

noncomputable def lft (U : Finset ℝ²) (x : ℝ) : ℕ := (U.filter (fun q => q 0 < x)).card

lemma lft_mono (U : Finset ℝ²) : Monotone (lft U) := by
  intro x y hxy
  unfold lft
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, lt_of_lt_of_le hq.2 hxy⟩

lemma lft_le (U : Finset ℝ²) (x : ℝ) : lft U x ≤ U.card := Finset.card_filter_le _ _

lemma lft_strict {U : Finset ℝ²} {p q : ℝ²} (hp : p ∈ U) (h : p 0 < q 0) :
    lft U (p 0) < lft U (q 0) := by
  unfold lft
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, fun hp' => lt_irrefl _ (Finset.mem_filter.mp hp').2⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩

lemma bucket_card {U : Finset ℝ²} (hnc : NonCollinearFor 5 (U : Set ℝ²)) {B : ℕ} (hB : 0 < B)
    (k : ℕ) : (U.filter (fun q => lft U (q 0) / B = k)).card ≤ 4 * B := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (s := U.filter (fun q => lft U (q 0) / B = k))
    (t := Finset.Ico (B * k) (B * k + B)) (f := fun q => lft U (q 0)) ?_ 4 ?_
  · simpa using h
  · intro q hq
    have hk := (Finset.mem_filter.mp hq).2
    have h1 := Nat.div_add_mod (lft U (q 0)) B
    have h2 := Nat.mod_lt (lft U (q 0)) hB
    rw [hk] at h1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro r _
    by_cases hne : ((U.filter (fun q => lft U (q 0) / B = k)).filter
        (fun q => lft U (q 0) = r)).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      calc _ ≤ (U.filter (fun q => q 0 = q₀ 0)).card := by
            apply Finset.card_le_card
            intro q hq
            simp only [Finset.mem_filter] at hq hq₀ ⊢
            refine ⟨hq.1.1, ?_⟩
            rcases lt_trichotomy (q 0) (q₀ 0) with h | h | h
            · have := lft_strict hq.1.1 h
              omega
            · exact h
            · have := lft_strict hq₀.1.1 h
              omega
        _ ≤ 4 := vertical_le_four hnc _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

lemma rank_inj {Kset : Finset ℕ} {x y : ℕ} (hx : x ∈ Kset) (hy : y ∈ Kset)
    (heq : (Kset.filter (fun z => z < x)).card = (Kset.filter (fun z => z < y)).card) : x = y := by
  have hstrict : ∀ a ∈ Kset, ∀ b ∈ Kset, a < b →
      (Kset.filter (fun z => z < a)).card < (Kset.filter (fun z => z < b)).card := by
    intro a ha b _ hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩,
        fun h' => lt_irrefl _ (Finset.mem_filter.mp h').2⟩
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab⟩
  rcases lt_trichotomy x y with h | h | h
  · exact absurd heq (hstrict x hx y hy h).ne
  · exact h
  · exact absurd heq (hstrict y hy x hx h).ne'

lemma rank_surj (Kset : Finset ℕ) (h : Kset.card = 4) (j : ℕ) (hj : j < 4) :
    ∃ k ∈ Kset, (Kset.filter (fun x => x < k)).card = j := by
  have hlt : ∀ k ∈ Kset, (Kset.filter (fun x => x < k)).card < 4 := by
    intro k hk
    rw [← h]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨k, hk, fun hk' => lt_irrefl _ (Finset.mem_filter.mp hk').2⟩
  have hsurj := Finset.surjOn_of_injOn_of_card_le (s := Kset) (t := Finset.range 4)
    (fun k => (Kset.filter (fun x => x < k)).card)
    (fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt k (Finset.mem_coe.mp hk))))
    (fun k hk k' hk' heq => rank_inj (Finset.mem_coe.mp hk) (Finset.mem_coe.mp hk') heq)
    (by rw [Finset.card_range, h])
  obtain ⟨k, hk, hkj⟩ := hsurj (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
  exact ⟨k, Finset.mem_coe.mp hk, hkj⟩

end OMAR1H1R8H1Aux

open EuclideanGeometry OMAR1H1R8H1Aux
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1.H1
  intro δ hδ
  obtain ⟨D, hD_def⟩ : ∃ D : ℕ, D = ⌈8 / δ⌉₊ := ⟨_, rfl⟩
  have hDδ : 8 / δ ≤ (D : ℝ) := by rw [hD_def]; exact Nat.le_ceil _
  have hD1 : 1 ≤ D := by
    have h8 : (0 : ℝ) < 8 / δ := by positivity
    have : (0 : ℝ) < D := lt_of_lt_of_le h8 hDδ
    exact_mod_cast this
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 * D := ⟨_, rfl⟩
  refine ⟨δ / (8 * 2 ^ M), by positivity, 2 * D, ?_⟩
  intro S T C hSN hTS hnc hC hdense
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = S.card := ⟨_, rfl⟩
  rw [← hn] at hSN hdense ⊢
  obtain ⟨B, hB_def⟩ : ∃ B : ℕ, B = n / D := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hBpos : 0 < B := by omega
  have hbk : ∀ p ∈ S, lft S (p 0) / B < M := by
    intro p _
    have h1 : lft S (p 0) / B ≤ n / B :=
      Nat.div_le_div_right (by rw [hn]; exact lft_le S (p 0))
    have h2 : n / B < M := by
      rw [Nat.div_lt_iff_lt_mul hBpos]
      have hda := Nat.div_add_mod n D
      have hml := Nat.mod_lt n (show 0 < D by omega)
      rw [← hB_def] at hda
      have hDB : D ≤ D * B := Nat.le_mul_of_pos_right D hBpos
      rw [hM_def, mul_assoc]
      omega
    omega
  set img : AffineSubspace ℝ ℝ² → Finset ℕ :=
    fun L => (S.filter (fun p => p ∈ L)).image (fun p => lft S (p 0) / B) with himg_def
  set Good := C.filter (fun L => (img L).card = 4) with hGood_def
  set Bad := C.filter (fun L => ¬ (img L).card = 4) with hBad_def
  set P := S.offDiag.filter (fun pq => lft S (pq.1 0) / B = lft S (pq.2 0) / B) with hP_def
  have hP : P.card ≤ 4 * B * n := by
    have h := Finset.card_le_mul_card_image_of_maps_to (s := P) (t := S) (f := Prod.fst)
      (fun pq hpq => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1).1) (4 * B) ?_
    · rw [hn]; exact h
    intro p _
    calc (P.filter (fun pq => pq.1 = p)).card
        ≤ (S.filter (fun q => lft S (q 0) / B = lft S (p 0) / B)).card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq hpq
            obtain ⟨hpqP, hfst⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hpq)
            obtain ⟨hoff, hbkt⟩ := Finset.mem_filter.mp hpqP
            obtain ⟨-, h2, -⟩ := Finset.mem_offDiag.mp hoff
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2, ?_⟩)
            rw [← hbkt, hfst]
          · intro pq hpq pq' hpq' heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq)).2
            have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq')).2
            exact Prod.ext (h1.trans h1'.symm) heq
      _ ≤ 4 * B := bucket_card hnc hBpos _
  have hexpair : ∀ L ∈ Bad, ∃ pq : ℝ² × ℝ², pq ∈ P ∧ pq.1 ∈ L ∧ pq.2 ∈ L := by
    intro L hL
    obtain ⟨hLC, hL4⟩ := Finset.mem_filter.mp hL
    have hcard4 := card_on_line (hC L hLC).1
    have hninj : ¬ Set.InjOn (fun p : ℝ² => lft S (p 0) / B)
        ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
      intro hinj
      apply hL4
      show ((S.filter (fun p => p ∈ L)).image (fun p => lft S (p 0) / B)).card = 4
      rw [Finset.card_image_of_injOn hinj, hcard4]
    simp only [Set.InjOn, not_forall] at hninj
    obtain ⟨p, hp, q, hq, hpq, hne⟩ := hninj
    obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpS, hqS, hne⟩, hpq⟩, hpL, hqL⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : AffineSubspace ℝ ℝ² → ℝ² × ℝ²,
      ∀ L ∈ Bad, pr L ∈ P ∧ (pr L).1 ∈ L ∧ (pr L).2 ∈ L :=
    ⟨fun L => Classical.epsilon (fun pq : ℝ² × ℝ² => pq ∈ P ∧ pq.1 ∈ L ∧ pq.2 ∈ L),
      fun L hL => Classical.epsilon_spec (hexpair L hL)⟩
  have hBad : Bad.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn pr
    · intro L hL
      exact Finset.mem_coe.mpr (hpr L (Finset.mem_coe.mp hL)).1
    · intro L hL L' hL' heq
      have hL1 := Finset.mem_coe.mp hL
      have hL2 := Finset.mem_coe.mp hL'
      obtain ⟨hPL, h1L, h2L⟩ := hpr L hL1
      obtain ⟨_, h1L', h2L'⟩ := hpr L' hL2
      have hne : (pr L).1 ≠ (pr L).2 :=
        (Finset.mem_offDiag.mp (Finset.mem_filter.mp hPL).1).2.2
      have hLl := (hC L (Finset.mem_filter.mp hL1).1).1
      have hLl' := (hC L' (Finset.mem_filter.mp hL2).1).1
      rw [heq] at h1L h2L hne
      calc L = line[ℝ, (pr L').1, (pr L').2] := (line_eq hLl h1L h2L hne).symm
        _ = L' := line_eq hLl' h1L' h2L' hne
  have hsplit : Good.card + Bad.card = C.card :=
    Finset.card_filter_add_card_filter_not _
  have hBle : (B : ℝ) ≤ δ * n / 8 := by
    have h1 : (B : ℝ) ≤ (n : ℝ) / D := by rw [hB_def]; exact Nat.cast_div_le
    have h2 : (n : ℝ) / D ≤ (n : ℝ) / (8 / δ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hDδ
    have h3 : (n : ℝ) / (8 / δ) = δ * n / 8 := by
      rw [div_div_eq_mul_div]
      ring
    linarith
  have hGood : δ * (n : ℝ) ^ 2 / 2 ≤ Good.card := by
    have hs : (Good.card : ℝ) + Bad.card = C.card := by exact_mod_cast hsplit
    have hb1 : (Bad.card : ℝ) ≤ 4 * B * n := by exact_mod_cast hBad.trans hP
    have hb2 : (4 * B * n : ℝ) ≤ 4 * (δ * n / 8) * n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hBle hn0
      nlinarith
    nlinarith
  have ht_ne : ((Finset.range M).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hmaps : ∀ L ∈ Good, img L ∈ (Finset.range M).powerset := by
    intro L _
    rw [Finset.mem_powerset]
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hbk p (Finset.mem_filter.mp hp).1)
  have hb : ((Finset.range M).powerset).card • (δ / (2 * 2 ^ M) * (n : ℝ) ^ 2) ≤
      (Good.card : ℝ) := by
    rw [Finset.card_powerset, Finset.card_range, nsmul_eq_mul]
    have h2M : (0 : ℝ) < 2 ^ M := by positivity
    have : ((2 ^ M : ℕ) : ℝ) * (δ / (2 * 2 ^ M) * (n : ℝ) ^ 2) = δ * (n : ℝ) ^ 2 / 2 := by
      push_cast
      field_simp
    rw [this]
    exact hGood
  obtain ⟨Kset, _, hKfib⟩ :=
    Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps ht_ne hb
  set Fib := Good.filter (fun L => img L = Kset) with hFib_def
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hFib_pos : 0 < Fib.card := by
    have hpos : (0 : ℝ) < δ / (2 * 2 ^ M) * (n : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < Fib.card := lt_of_lt_of_le hpos hKfib
    exact Nat.cast_pos.mp this
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hFib_pos
  have hKset4 : Kset.card = 4 := by
    obtain ⟨hL₀G, hL₀K⟩ := Finset.mem_filter.mp hL₀
    rw [← hL₀K]
    exact (Finset.mem_filter.mp hL₀G).2
  let idx : Fin 4 → ℕ := fun i => (rank_surj Kset hKset4 i.val i.isLt).choose
  have hidx : ∀ i : Fin 4, idx i ∈ Kset ∧ (Kset.filter (fun z => z < idx i)).card = i.val :=
    fun i => (rank_surj Kset hKset4 i.val i.isLt).choose_spec
  have hidx_mono : ∀ i j : Fin 4, i < j → idx i < idx j := by
    intro i j hij
    by_contra hle
    have hsub : Kset.filter (fun z => z < idx j) ⊆ Kset.filter (fun z => z < idx i) := by
      intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_of_lt_of_le hz.2 (not_lt.mp hle)⟩
    have hcard := Finset.card_le_card hsub
    rw [(hidx i).2, (hidx j).2] at hcard
    exact not_lt_of_ge hcard hij
  let Fib_at : Fin 4 → Finset (AffineSubspace ℝ ℝ²) :=
    fun i => Fib.filter (fun L => ∃ p ∈ T, p ∈ L ∧ lft S (p 0) / B = idx i)
  have hFib_cov : Fib ⊆ (Finset.univ : Finset (Fin 4)).biUnion Fib_at := by
    intro L hL
    have hLG : L ∈ Good := (Finset.mem_filter.mp hL).1
    have hLC : L ∈ C := (Finset.mem_filter.mp hLG).1
    obtain ⟨p, hpT, hpL⟩ := (hC L hLC).2
    have hpS : p ∈ S := hTS hpT
    have hmemK : lft S (p 0) / B ∈ Kset := by
      rw [← (Finset.mem_filter.mp hL).2]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpS, hpL⟩)
    have hrk_lt : (Kset.filter (fun z => z < lft S (p 0) / B)).card < 4 := by
      rw [← hKset4]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨_, hmemK, fun h' => lt_irrefl _ (Finset.mem_filter.mp h').2⟩
    let i : Fin 4 := ⟨(Kset.filter (fun z => z < lft S (p 0) / B)).card, hrk_lt⟩
    have heq : lft S (p 0) / B = idx i :=
      rank_inj hmemK (hidx i).1 ((hidx i).2).symm
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hL, p, hpT, hpL, heq⟩⟩
  obtain ⟨k, _, hkmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun i => (Fib_at i).card)
      ⟨0, Finset.mem_univ 0⟩
  let Bset := Fib_at k
  have hFib_le4 : Fib.card ≤ 4 * Bset.card := by
    calc Fib.card
        ≤ ((Finset.univ : Finset (Fin 4)).biUnion Fib_at).card := Finset.card_le_card hFib_cov
      _ ≤ ∑ i : Fin 4, (Fib_at i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 4, Bset.card := Finset.sum_le_sum fun i hi => hkmax i hi
      _ = 4 * Bset.card := by simp [Finset.sum_const]
  have hBset_card : δ / (8 * 2 ^ M) * (n : ℝ) ^ 2 ≤ (Bset.card : ℝ) := by
    have h1 : (Fib.card : ℝ) ≤ 4 * (Bset.card : ℝ) := by
      have h : (Fib.card : ℝ) ≤ ((4 * Bset.card : ℕ) : ℝ) := Nat.cast_le.mpr hFib_le4
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    have h4eq : 4 * (δ / (8 * 2 ^ M) * (n : ℝ) ^ 2) = δ / (2 * 2 ^ M) * (n : ℝ) ^ 2 := by
      ring
    linarith
  let A : Fin 4 → Finset ℝ² := fun i =>
    if i = k then T.filter (fun p => lft S (p 0) / B = idx i)
    else S.filter (fun p => lft S (p 0) / B = idx i)
  refine ⟨A, k, Bset, ?_, ?_, ?_, ?_, hBset_card, ?_⟩
  · intro i
    dsimp only [A]
    split_ifs
    · exact (Finset.filter_subset _ T).trans hTS
    · exact Finset.filter_subset _ S
  · simp only [A, ↓reduceIte]
    exact Finset.filter_subset _ T
  · intro i j hij p hp q hq
    have hpi : lft S (p 0) / B = idx i := by
      dsimp only [A] at hp
      split_ifs at hp <;> exact (Finset.mem_filter.mp hp).2
    have hqj : lft S (q 0) / B = idx j := by
      dsimp only [A] at hq
      split_ifs at hq <;> exact (Finset.mem_filter.mp hq).2
    have hlt := hidx_mono i j hij
    by_contra hle
    have hm : lft S (q 0) / B ≤ lft S (p 0) / B :=
      Nat.div_le_div_right (lft_mono S (not_lt.mp hle))
    omega
  · exact (Finset.filter_subset _ Fib).trans
      ((Finset.filter_subset _ Good).trans (Finset.filter_subset _ C))
  · intro L hL i
    by_cases hik : i = k
    · subst hik
      obtain ⟨_, p, hpT, hpL, hpb⟩ := Finset.mem_filter.mp hL
      refine ⟨p, ?_, hpL⟩
      simp only [A, ↓reduceIte, Finset.mem_filter]
      exact ⟨hpT, hpb⟩
    · have hLFib : L ∈ Fib := (Finset.mem_filter.mp hL).1
      have hmem : idx i ∈ img L := by
        rw [(Finset.mem_filter.mp hLFib).2]
        exact (hidx i).1
      obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hmem
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      refine ⟨p, ?_, hpL⟩
      simp only [A, if_neg hik, Finset.mem_filter]
      exact ⟨hpS, hpb⟩
