import Http1RfcLinesServer5

/-! # How many octets a request head the scanner reads can have

The decoder keeps a head that straddles segments in a buffer of `HEAD`
octets, and its rows keep positions as `u32`. `decoder.rs` takes `HEAD` at
least `max_method + max_target + max_header + 19` (`fits`). This file shows
that is enough: with the server's bounds (`srvLB`), octets no prefix of which
settles the head are at most `maxMethod + maxTarget + maxHeader + 14` long
(`unsettled_le`), so the head the reference ends, and every line it keeps, is
within `maxMethod + maxTarget + maxHeader + 15` octets (`settled_le`). -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1BridgeLinesFacts

set_option autoImplicit false

/-- Once the start-line is in, it and the empty line before it take at most
`maxMethod + maxTarget + 14` octets with their CRLF. -/
def SecOk (lim : Limits) (q : Bytes) : Prop :=
  ∃ ls t, split q = some (ls, t) ∧
    (started (srvLB lim) ls = true → sec (srvLB lim) ls ≤ lim.maxMethod + lim.maxTarget + 14)

theorem secOk_nil (lim : Limits) : SecOk lim [] :=
  ⟨[], [], split_nil, fun h => by rw [started_srv, skipped_nil] at h; cases h⟩

theorem off_all_empty : ∀ (ls : List Bytes), (∀ l ∈ ls, l = []) →
    off ls ls.length = 2 * ls.length
  | [], _ => by simp [off]
  | l :: ls, h => by
    have hl := h l (by simp)
    subst hl
    have ih := off_all_empty ls (fun x hx => h x (by simp [hx]))
    unfold off at ih ⊢
    rw [List.take_of_length_le (Nat.le_refl _)] at ih
    rw [List.take_of_length_le (Nat.le_refl _)]
    simp only [List.map_cons, List.sum_cons, List.length_nil, List.length_cons] at ih ⊢
    omega

theorem secOk_snoc (lim : Limits) (q : Bytes) (x : Byte) (h : SecOk lim q)
    (hv : verdictAt (srvLB lim) (q ++ [x]) = none) : SecOk lim (q ++ [x]) := by
  obtain ⟨ls, t, hsp, hs⟩ := h
  by_cases hx : x = bLF
  · subst hx
    by_cases hc : t.getLast? = some bCR
    · rw [verdictAt_crlf _ q ls t hsp hc] at hv
      have hsp' : split (q ++ [bLF]) = some (ls ++ [t.dropLast], []) := by
        rw [split_snoc, hsp, splitStep_crlf _ _ hc]
      refine ⟨_, _, hsp', fun hs2 => ?_⟩
      cases hst : started (srvLB lim) ls with
      | true =>
        rw [sec_snoc _ ls _ hst]
        exact hs hst
      | false =>
        have hl : ¬ (t.dropLast = [] ∧ ls.length < (srvLB lim).empties) := by
          rintro ⟨h1, h2⟩
          rw [h1, (skip_snoc _ ls hst h2).2] at hs2
          cases hs2
        obtain ⟨hsk, -, -⟩ := start_snoc _ ls _ hst hl
        obtain ⟨-, -, hle, hall⟩ := not_started_shape _ ls hst
        -- the start-line was judged by its words when it ended
        unfold closeVerdict at hv
        rw [hst, hs2] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, srv_words,
          Option.map_eq_none_iff] at hv
        have hlen : t.dropLast.length < lim.maxMethod + lim.maxTarget + 11 := by
          apply Nat.lt_of_not_le
          intro hge
          exact flaw_long (srvLB lim) t.dropLast (by simpa using hge) hv
        rw [sec_srv, hsk, off_snoc_length, off_all_empty ls hall]
        simp only [srv_empties] at hle
        omega
    · rw [verdictAt_bare _ q ls t hsp hc] at hv
      cases hv
  · exact ⟨ls, t ++ [x], by rw [split_snoc, hsp, splitStep_other _ _ _ hx], hs⟩

theorem secOk_take (lim : Limits) (w : Bytes) : ∀ n, n ≤ w.length → NoDec (srvLB lim) w n →
    SecOk lim (w.take n)
  | 0, _, _ => by simpa using secOk_nil lim
  | n + 1, hn, hd => by
    have ih := secOk_take lim w n (by omega) (fun k h1 h2 => hd k h1 (by omega))
    rw [take_succ_eq w n (by omega)]
    exact secOk_snoc lim _ _ ih (by
      have := hd (n + 1) (by omega) (Nat.le_refl _)
      rwa [take_succ_eq w n (by omega)] at this)

theorem open_length (t : Bytes) : t.length ≤ (open_ t).length + 1 := by
  unfold open_
  split <;> simp <;> omega

/-- Octets no prefix of which settles a request head are at most
`maxMethod + maxTarget + maxHeader + 14` long. -/
theorem unsettled_le (lim : Limits) (w : Bytes) (n : Nat) (hn : n ≤ w.length)
    (hd : NoDec (srvLB lim) w n) :
    n ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 14 := by
  obtain ⟨ls, t, hsp, -, hst⟩ := st_take lim w n hn hd
  obtain ⟨ls', t', hsp', hsec⟩ := secOk_take lim w n hn hd
  rw [hsp] at hsp'
  simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
  obtain ⟨rfl, rfl⟩ := hsp'
  have hlen : (w.take n).length = n := by simp; omega
  have hq := split_length _ ls t hsp
  rw [hlen] at hq
  cases hs : started (srvLB lim) ls with
  | true =>
    have h1 := (hst hs).1
    have h2 := hsec hs
    rw [size_srv lim ls t hs] at h1
    have h3 := sec_le lim ls
    omega
  | false =>
    obtain ⟨-, -, hle, hall⟩ := not_started_shape _ ls hs
    have hf := flaw_open_none lim hsp hs (fun hne => by
      have h0 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with e | e
        · subst e; simp at hne
        · exact e
      exact hd n h0 (Nat.le_refl _))
    have hl : (open_ t).length < lim.maxMethod + lim.maxTarget + 11 := by
      apply Nat.lt_of_not_le
      intro hge
      exact flaw_long (srvLB lim) (open_ t) (by simpa using hge) hf
    have ho := open_length t
    have h2 := off_all_empty ls hall
    simp only [srv_empties] at hle
    omega

/-- Where the reference settles a request head: within
`maxMethod + maxTarget + maxHeader + 15` octets. -/
theorem settled_le (lim : Limits) (w : Bytes) :
    settledAt (srvLB lim) w ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 := by
  unfold settledAt
  cases hf : first (srvLB lim) w with
  | none =>
    have := unsettled_le lim w w.length (Nat.le_refl _) ((first_none_iff _ w).mp hf)
    simp only
    omega
  | some kv =>
    obtain ⟨k, v⟩ := kv
    obtain ⟨h1, h2, -, h4⟩ := (first_some_iff _ w k v).mp hf
    have := unsettled_le lim w (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
    simp only
    omega

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.unsettled_le
#print axioms Http1Rfc.Lines.settled_le
