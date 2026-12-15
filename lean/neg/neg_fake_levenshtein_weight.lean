import P70LevenshteinBounds

/-! Negative control 6: falsely claims an invalid tighter Levenshtein peak bound B=6 exceeds the
    exact Gram certificate at N=9 (5 * 1,556,930 = 7,784,650 > 7,293,540).
    MUST FAIL compilation (rc = 1). -/

open P70

theorem neg_fake_levenshtein_weight_impossible :
    (6 - 1) * levDenTree 5 8 weightsN9 < levNumTree 5 9 8 weightsN9 := by
  decide
