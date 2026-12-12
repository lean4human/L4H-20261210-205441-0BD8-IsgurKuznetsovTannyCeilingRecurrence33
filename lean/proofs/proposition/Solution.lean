import Target

private def terms : List IsgurCeilingTerm := [(0, [1, 2]), (4, [1, 2]), (2, [6, 7]), (6, [6, 7])]

private def initial : List ℤ := [1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6]

private def ceiling (n : ℤ) : ℤ := (3 * n + 7) / 8

private theorem ceiling_eq (n : ℤ) : ceiling n = ⌈(3 : ℚ) * n / 8⌉ := by
  symm
  apply Int.ceil_eq_iff.mpr
  have hlo : 8 * (ceiling n - 1) < 3 * n := by unfold ceiling; omega
  have hhi : 3 * n ≤ 8 * ceiling n := by unfold ceiling; omega
  have hlo' : (8 : ℚ) * ((ceiling n : ℚ) - 1) < 3 * (n : ℚ) := by exact_mod_cast hlo
  have hhi' : 3 * (n : ℚ) ≤ 8 * (ceiling n : ℚ) := by exact_mod_cast hhi
  constructor <;> linarith

private theorem outer_two (n shift : ℤ) (a b : ℕ) :
    isgurCeilingOuterIndex ceiling n (shift, [a, b]) =
      n - shift - (ceiling (n - (a : ℤ)) + ceiling (n - (b : ℤ))) := by
  change n - shift - (([a, b] : List ℕ).map
      (fun lag => ceiling (n - (lag : ℤ)))).sum = _
  simp

private theorem ceiling_recurrence (n : ℤ) : ceiling n = isgurCeilingRhs terms 0 ceiling n := by
  have lower : 0 ≤ n % 16 := Int.emod_nonneg _ (by decide)
  have upper : n % 16 < 16 := Int.emod_lt_of_pos _ (by decide)
  have residues (d : ℤ) (hd : d = n % 16) : n = 16 * (n / 16) + d := by omega
  simp only [isgurCeilingRhs, terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, outer_two]
  generalize h : n % 16 = d at lower upper
  have hn := residues d h.symm
  interval_cases d <;> simp only [ceiling] <;> omega

private theorem legal_calls {n : ℤ} (hn : 16 < n) : isgurCeilingLegalAt terms ceiling n := by
  intro term hterm
  simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hterm
  rcases hterm with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · intro lag hlag
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlag
      rcases hlag with rfl | rfl <;> omega
    · simp only [outer_two, sub_zero, ceiling]
      by_cases hsmall : n < 20
      · interval_cases n <;> decide
      · omega

private theorem follows_initial : isgurCeilingFollows terms 0 initial ceiling := by
  constructor
  · intro n hpos hle
    change n ≤ 16 at hle
    interval_cases n <;> decide
  · exact ⟨fun n hn => legal_calls hn, fun n _ => ceiling_recurrence n⟩

private theorem follows_unique {terms : List IsgurCeilingTerm} {offset : ℤ} {initial : List ℤ}
    {R S : ℤ → ℤ} (hR : isgurCeilingFollows terms offset initial R)
    (hS : isgurCeilingFollows terms offset initial S) (n : ℤ) (hn : 0 < n) : R n = S n := by
  suffices all : ∀ m : ℕ, 0 < (m : ℤ) → R m = S m by
    simpa only [Int.toNat_of_nonneg (le_of_lt hn)] using
      (all n.toNat (by simpa only [Int.toNat_of_nonneg (le_of_lt hn)] using hn))
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hseed : (m : ℤ) ≤ initial.length
    · rw [hR.1 m hm hseed, hS.1 m hm hseed]
    have hnext := lt_of_not_ge hseed
    have previous (j : ℤ) (hj : 0 < j ∧ j < m) : R j = S j := by
      have hcast := Int.toNat_of_nonneg (le_of_lt hj.1)
      have hlt : j.toNat < m := by omega
      simpa only [hcast] using (ih j.toNat hlt (by omega))
    rw [hR.2.2 m hnext, hS.2.2 m hnext, isgurCeilingRhs, isgurCeilingRhs]
    congr 2
    apply List.map_congr_left
    intro term hterm
    obtain ⟨inner, outer⟩ := hR.2.1 m hnext term hterm
    have hagree : isgurCeilingOuterIndex R m term = isgurCeilingOuterIndex S m term := by
      have hlags : (term.2.flatMap fun lag : ℕ => [Int.ofNat lag]) =
          term.2.map Int.ofNat := by
        induction term.2 with
        | nil => rfl
        | cons a l ih =>
          change Int.ofNat a :: (l.flatMap fun lag : ℕ => [Int.ofNat lag]) =
            Int.ofNat a :: l.map Int.ofNat
          rw [ih]
      change (m : ℤ) - term.1 - ((term.2.flatMap fun lag : ℕ => [Int.ofNat lag]).map
          (fun lag => R ((m : ℤ) - lag))).sum =
        (m : ℤ) - term.1 - ((term.2.flatMap fun lag : ℕ => [Int.ofNat lag]).map
          (fun lag => S ((m : ℤ) - lag))).sum
      simp only [hlags, List.map_map]
      congr 2
      apply List.map_congr_left
      intro lag hlag
      exact previous _ (inner lag hlag)
    rw [← hagree]
    exact previous _ outer

private theorem three_eighths_generation :
    isgurCeilingGenerates terms 0 initial (fun n : ℤ => ⌈(3 : ℚ) * n / 8⌉) := by
  have hceil : (fun n : ℤ => ⌈(3 : ℚ) * n / 8⌉) = ceiling := funext fun n =>
    (ceiling_eq n).symm
  rw [hceil]
  exact ⟨follows_initial, fun S hS n hn => follows_unique hS follows_initial n hn⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro conjecture
  have h : (3 : ℕ) = 1 :=
    conjecture 3 8 (by decide) (by decide) (by decide) terms 0 initial (by decide)
      (by decide) (by decide) three_eighths_generation
  omega
