import Http1TrailerOver
import Http1TrailerVerdict

/-! # Where the lines of a trailer section settle it, read as `trailerRun`

The lines scanner settles a trailer section as the reference of the lines
(`ref` with the trailer bounds `trLB`) says: it ends (`done`), an LF comes with
no CR before it (`bareLF`, `bareLFOver`), or the section or a line passes its
limit (`tooLarge`); or nothing is settled yet (`more`). This file reads each in
terms of the chunked-body reference `trailerRun`: the prefixes before the
section's empty line (`Open`), whether the octets are over the limits (`tlq`),
and where the scanner stopped (`Halt`). -/

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerStop

set_option autoImplicit false

variable {server : Bool} {mt ml : Nat} (b : BodyLimits)

/-! ## Helpers -/

open Http1Spec.Ref.HeadFacts Http1Spec.Ref.ChunkedFacts Http1Rfc.TrailerRef

/-- A scanner after a CR: the CR is before its position. -/
theorem abs_cr (B : LB) (q : Bytes) (s : MS) (h : Abs B q s) :
    (s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos := by
  obtain ⟨ls, t, hs, hp, hl, hph, -⟩ := h
  have hlen := split_length q ls t hs
  have hmem : (s.phase = .cr ∨ s.phase = .bare) → bCR ∈ t ∧ s.firstCr = (beforeCr t).length := by
    intro hc
    unfold PhaseOk at hph
    rcases hc with hc | hc <;> rw [hc] at hph <;> simp only at hph
    · exact ⟨List.mem_of_getLast? hph.1, hph.2.1⟩
    · exact ⟨hph.2.1, hph.2.2.1⟩
  intro hc
  obtain ⟨hm, hf⟩ := hmem hc
  have hlt : (beforeCr t).length < t.length := by
    have := beforeCr_at t hm
    exact (List.getElem?_eq_some_iff.mp this).1
  omega

theorem noDec_mono (B : LB) {W : Bytes} {n m : Nat} (h : NoDec B W n) (hm : m ≤ n) : NoDec B W m :=
  fun k h1 h2 => h k h1 (by omega)

/-- Octets that settle nothing: when they end a line, it is not empty and
within the line limit. -/
theorem endOk_of_noDec {q : Bytes} (h : NoDec (trLB server mt ml) q q.length) :
    Http1TrailerOver.EndOk (trLB server mt ml) q := by
  intro ls' l hsp
  have hlen := split_length q _ _ hsp
  rw [List.length_append, List.length_singleton, off_snoc_length] at hlen
  have hv := Http1TrailerVerdict.last_none _ h (by simp at hlen; omega)
  unfold verdictAt at hv
  rw [hsp] at hv
  simp only at hv
  rw [ite_t (by simp)] at hv
  have hg : (ls' ++ [l]).getLast! = l := by simp [List.getLast!_eq_getLast?_getD]
  simp only [List.dropLast_concat, hg] at hv
  have := Http1TrailerOver.closeVerdict_none hv
  exact ⟨this.1, this.2.1⟩

/-- Octets that settle nothing: lines none of which is empty or over the line
limit. -/
theorem lines_of_noDec {q : Bytes} (h : NoDec (trLB server mt ml) q q.length) :
    ∃ ls t, split q = some (ls, t) ∧ (∀ l ∈ ls, l ≠ []) ∧
      Http1Rfc.Lines.overLines ml false ls = false := by
  obtain ⟨ls, t, hs⟩ := Http1TrailerVerdict.tr_split_some _ q h
  obtain ⟨h1, h2⟩ := Http1TrailerOver.lines_ok q (noDec_mono _ h (by omega)) (endOk_of_noDec h) ls t hs
  exact ⟨ls, t, hs, h1, h2⟩

theorem noDec_take_len (B : LB) {W : Bytes} {j K : Nat} (h : NoDec B W K) (hj : j ≤ K) :
    NoDec B (W.take j) (W.take j).length :=
  (noDec_take B W j _ (by simp)).mpr (noDec_mono B h (by simp; omega))

/-- Prefixes none of which settles the section are before its empty line. -/
theorem open_of_noDec {W : Bytes} {K : Nat} (h : NoDec (trLB server mt ml) W K) : Open W K := by
  intro j hj
  obtain ⟨ls, t, hs, hne, -⟩ := lines_of_noDec (noDec_take_len _ h hj)
  exact ⟨ls, t, hs, hne⟩

/-- `Open` one octet further. -/
theorem open_succ {W : Bytes} {K : Nat} (h : Open W K) {ls : List Bytes} {t : Bytes}
    (hs : split (W.take (K + 1)) = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) : Open W (K + 1) := by
  intro j hj
  by_cases hjK : j ≤ K
  · exact h j hjK
  · have : j = K + 1 := by omega
    subst this
    exact ⟨ls, t, hs, hne⟩

/-- Octets that settle nothing, whose unfinished line is within the line limit:
not over the limits. -/
theorem tlq_false (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml)
    {q : Bytes} (h : NoDec (trLB server mt ml) q q.length) {ls : List Bytes} {t : Bytes}
    (hs : split q = some (ls, t))
    (hl : Http1Rfc.Lines.lineOverS ml (ls.any Http1Rfc.Lines.proper1) t = false) :
    tlq b q = false := by
  obtain ⟨ls1, t1, hs1, hne, hov⟩ := lines_of_noDec h
  rw [hs] at hs1
  simp only [Option.some.injEq, Prod.mk.injEq] at hs1
  obtain ⟨rfl, rfl⟩ := hs1
  rw [Http1TrailerOver.tlq_split b hs hne, hbt, hbl, hov, hl]
  have hsz : q.length - (if t = [bCR] then 1 else 0) ≤ mt := by
    rcases Nat.eq_zero_or_pos q.length with h0 | h0
    · omega
    · exact Http1TrailerOver.size_le hs (Http1TrailerVerdict.last_none _ h h0)
  simp only [Bool.or_false, decide_eq_false_iff_not]
  omega

/-- `tlq` on octets that end with an LF with no CR before it. -/
theorem tlq_bare {q : Bytes} {ls : List Bytes} {t : Bytes}
    (hs : split q = some (ls, t)) (hne : ∀ l ∈ ls, l ≠ []) (hcr : t.getLast? ≠ some bCR) :
    tlq b (q ++ [bLF]) = (decide (q.length + 1 > b.maxTrailer) ||
      Http1Rfc.Lines.overLines b.maxFieldLine false ls ||
      Http1Rfc.Lines.lineOverS b.maxFieldLine (ls.any Http1Rfc.Lines.proper1) t) := by
  obtain ⟨hq, ht, hL⟩ := sect_lines hs hne
  have hsh := split_shape q ls t hs
  have hg : GoodLines ls := fun l hl => ⟨hne l hl, hsh.2.2 l hl⟩
  have e : q ++ [bLF] = joinLines ls ++ (t ++ bLF :: []) := by rw [hq]; simp
  have hpart : partOf (q ++ [bLF]) = q ++ [bLF] := by
    rw [e]; exact part_bare hL ht hcr
  unfold tlq
  rw [hpart]
  unfold tooLarge
  rw [e, Http1Rfc.Lines.fieldLineTooLongB_lines _ ls _ hg]
  obtain ⟨f, hf⟩ := Http1Rfc.Lines.fuel_pos ls (t ++ [bLF]) hg
  rw [hf, Http1Rfc.Lines.go_bare _ _ _ _ ht hcr, ← e]
  simp [Bool.or_assoc]

/-- The shortest settled prefix: unsettled octets and one more. -/
theorem settled (B : LB) {W : Bytes} {k : Nat} {v : Out} (h : first B W = some (k, v)) :
    ∃ q x, W.take k = q ++ [x] ∧ W.take (k - 1) = q ∧ q.length + 1 = k ∧ k ≤ W.length ∧
      NoDec B W (k - 1) ∧ NoDec B q q.length ∧ verdictAt B (q ++ [x]) = some v := by
  obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ W k v).mp h
  have hk : k - 1 + 1 = k := by omega
  have ht := Http1Rfc.Lines.take_succ_eq W (k - 1) (by omega)
  rw [hk] at ht
  have hN : NoDec B W (k - 1) := fun i hi1 hi2 => h4 i hi1 (by omega)
  refine ⟨W.take (k - 1), _, ht, rfl, by simp; omega, h2, hN, noDec_take_len B hN le_rfl, ?_⟩
  rw [← ht]; exact h3

/-- A trailer section settled by one octet after unsettled octets `q`: over
the limit on an octet that is no LF, its end after a CR alone on its line, a
line over a limit at its CRLF, or an LF with no CR before it. -/
theorem tr_settle {q : Bytes} {x : Http1Spec.Byte} {v : Out}
    (hN : NoDec (trLB server mt ml) q q.length)
    (hv : verdictAt (trLB server mt ml) (q ++ [x]) = some v) :
    ∃ ls t, split q = some (ls, t) ∧
      ((x ≠ bLF ∧ v = .tooLarge) ∨
        (x = bLF ∧ t = [bCR] ∧ v = .done (q.length + 1)) ∨
        (x = bLF ∧ t.getLast? = some bCR ∧ t.dropLast ≠ [] ∧ v = .tooLarge) ∨
        (x = bLF ∧ t.getLast? ≠ some bCR ∧ v = bareVerdict (trLB server mt ml) ls t)) := by
  obtain ⟨ls, t, hs⟩ := Http1TrailerVerdict.tr_split_some _ q hN
  refine ⟨ls, t, hs, ?_⟩
  by_cases hx : x = bLF
  · subst hx
    by_cases hc : t.getLast? = some bCR
    · rw [verdictAt_crlf _ q ls t hs hc] at hv
      unfold closeVerdict at hv
      rw [tr_started] at hv
      simp only [↓reduceIte] at hv
      by_cases he : t.dropLast.isEmpty = true
      · rw [ite_t he] at hv
        have ht : t = [bCR] := by
          obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp hc
          simp only [List.dropLast_concat, List.isEmpty_iff] at he
          subst he; rfl
        subst ht
        have hlen := split_length q ls _ hs
        have hsz := Http1TrailerOver.size_le hs
          (Http1TrailerVerdict.last_none _ hN (by simp at hlen; omega))
        simp only [↓reduceIte] at hsz
        right; left
        refine ⟨rfl, rfl, ?_⟩
        simp only [tr_whole, tr_countsEnd, tr_sec, tr_maxSection, Bool.not_false,
          Bool.true_and, Option.some.injEq] at hv
        rw [ite_f (by simp; omega)] at hv
        exact hv.symm
      · rw [ite_f he] at hv
        right; right; left
        refine ⟨rfl, hc, by simpa using he, ?_⟩
        split at hv
        · exact (Option.some.inj hv).symm
        · split at hv
          · exact (Option.some.inj hv).symm
          · cases hv
    · rw [verdictAt_bare _ q ls t hs hc] at hv
      right; right; right
      exact ⟨rfl, hc, (Option.some.inj hv).symm⟩
  · rw [verdictAt_other _ q x ls t hs hx] at hv
    unfold openVerdict at hv
    rw [tr_started] at hv
    simp only [Bool.true_or, ↓reduceIte] at hv
    left
    refine ⟨hx, ?_⟩
    split at hv
    · exact (Option.some.inj hv).symm
    · cases hv

theorem bareVerdict_tr (ls : List Bytes) (t : Bytes) :
    bareVerdict (trLB server mt ml) ls t =
      if server && (decide (off ls ls.length + t.length + 1 > mt) ||
        Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls t) then .bareLFOver else .bareLF := by
  unfold bareVerdict
  rw [tr_started, tr_sec]
  cases server <;> simp

theorem bareVerdict_ne (ls : List Bytes) (t : Bytes) :
    bareVerdict (trLB server mt ml) ls t ≠ .more ∧ bareVerdict (trLB server mt ml) ls t ≠ .tooLarge ∧
      ∀ n, bareVerdict (trLB server mt ml) ls t ≠ .done n ∧
        bareVerdict (trLB server mt ml) ls t ≠ .doneOver n := by
  rw [bareVerdict_tr]
  split <;> simp

theorem placed_len (ls : List Bytes) : (placed (trLB server mt ml) ls).2.length = ls.length := by
  have := congrArg List.length (Http1Rfc.Lines.placed_fields (trLB server mt ml) ls)
  rw [List.length_map, tr_fieldLines] at this
  exact this

/-- The lines kept at an LF with no CR before it: those before it. -/
theorem linesAt_bare (B : LB) {q : Bytes} {ls : List Bytes} {t : Bytes} (v : Out)
    (hs : split q = some (ls, t)) (hc : t.getLast? ≠ some bCR) :
    linesAt B (q ++ [bLF]) v = placed B ls := by
  unfold linesAt
  rw [split_snoc, hs, splitStep_bare _ _ hc]
  simp [hs]

/-- What `ref` finds when nothing settles a section. -/
theorem ref_none_out (B : LB) {W : Bytes} (h : first B W = none) :
    (ref B W).out = endVerdict B W := by
  rw [Http1Rfc.Lines.ref_none h]

theorem ref_some_out (B : LB) {W : Bytes} {k : Nat} {v : Out} (h : first B W = some (k, v)) :
    (ref B W).out = v := by
  rw [Http1Rfc.Lines.ref_some h]


/-- Nothing settled: the octets are within the limits and before the empty
line. -/
theorem stop_more (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml) (W : Bytes)
    (h : (ref (trLB server mt ml) W).out = .more) :
    tlq b W = false ∧ Open W W.length := by
  cases hf : first (trLB server mt ml) W with
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some_out _ hf] at h
    subst h
    obtain ⟨q, x, -, -, -, -, -, hN, hv⟩ := settled _ hf
    obtain ⟨ls, t, -, hc⟩ := tr_settle hN hv
    rcases hc with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩
    · cases e
    · cases e
    · cases e
    · exact absurd e.symm (bareVerdict_ne ls t).1
  | none =>
    rw [ref_none_out _ hf] at h
    have hN := (first_none_iff _ W).mp hf
    obtain ⟨ls, t, hs⟩ := Http1TrailerVerdict.tr_split_some _ W hN
    unfold endVerdict at h
    rw [hs] at h
    simp only [tr_started, Bool.true_and] at h
    have hl : Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls t = false := by
      cases e : Http1BridgeLinesFacts.lineOver (trLB server mt ml) ls t
      · rfl
      · rw [e] at h; cases h
    rw [tr_lineOver] at hl
    exact ⟨tlq_false b hbt hbl hN hs hl, open_of_noDec hN⟩

/-- The section ends after `n` octets: its lines `ls`, none empty, then the
empty line; one octet before, the lines and the CR of the empty line, before
the empty line and within the limits. -/
theorem stop_done (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml) (W : Bytes) (n : Nat)
    (h : (ref (trLB server mt ml) W).out = .done n) :
    2 ≤ n ∧ n ≤ W.length ∧ ∃ ls, split (W.take n) = some (ls ++ [[]], []) ∧
      (∀ l ∈ ls, l ≠ []) ∧ (ref (trLB server mt ml) W).fields = (placed (trLB server mt ml) ls).2 ∧
      W.take (n - 1) = joinLines ls ++ [bCR] ∧ Open W (n - 1) ∧ tlq b (W.take (n - 1)) = false := by
  cases hf : first (trLB server mt ml) W with
  | none =>
    rw [ref_none_out _ hf] at h
    rcases Http1Rfc.Lines.endVerdict_cases (trLB server mt ml) W with e | e <;> rw [e] at h <;>
      cases h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    have hR := Http1Rfc.Lines.ref_some hf
    rw [ref_some_out _ hf] at h
    subst h
    obtain ⟨q, x, hk, hk1, hql, hkw, hNW, hN, hv⟩ := settled _ hf
    obtain ⟨ls, t, hs, hc⟩ := tr_settle hN hv
    rcases hc with ⟨-, e⟩ | ⟨rfl, rfl, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩
    · cases e
    · have hn : n = k := by
        have := (Out.done.inj e); omega
      subst hn
      have hlen := split_length q ls _ hs
      have hsp : split (W.take n) = some (ls ++ [[]], []) := by
        rw [hk, split_snoc, hs, splitStep_crlf _ _ (by rfl)]
        rfl
      obtain ⟨ls1, t1, hs1, hne, -⟩ := lines_of_noDec hN
      rw [hs] at hs1
      simp only [Option.some.injEq, Prod.mk.injEq] at hs1
      obtain ⟨rfl, rfl⟩ := hs1
      refine ⟨by simp at hlen; omega, hkw, ls, hsp, hne, ?_, ?_, ?_, ?_⟩
      · rw [hR]
        simp only
        rw [Http1Rfc.Lines.linesAt_done _ hsp (tr_started _) (Or.inl ⟨_, rfl⟩)]
      · rw [hk1, (split_shape q ls _ hs).1]
      · exact open_of_noDec hNW
      · rw [hk1]
        exact tlq_false b hbt hbl hN hs (by simp [Http1Rfc.Lines.lineOverS, clean])
    · cases e
    · exact absurd e.symm ((bareVerdict_ne ls t).2.2 n).1

/-- A trailer section never ends past its limit: the octets before its last
LF are past it already. -/
theorem no_doneOver (W : Bytes) (n : Nat) : (ref (trLB server mt ml) W).out ≠ .doneOver n := by
  intro h
  cases hf : first (trLB server mt ml) W with
  | none =>
    rw [ref_none_out _ hf] at h
    rcases Http1Rfc.Lines.endVerdict_cases (trLB server mt ml) W with e | e <;> rw [e] at h <;>
      cases h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some_out _ hf] at h
    subst h
    obtain ⟨q, x, -, -, -, -, -, hN, hv⟩ := settled _ hf
    obtain ⟨ls, t, -, hc⟩ := tr_settle hN hv
    rcases hc with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, e⟩
    · cases e
    · cases e
    · cases e
    · exact (bareVerdict_ne ls t).2.2 n |>.2 e.symm

/-- An LF with no CR before it, where the scanner stopped: the LF is the octet
at `s.pos`; nothing before it settles the section; the octets with the LF are
over the limits exactly when a server's scanner says so; a client's never
does.

`hfound` is what the scan gives with `Halt` (`StopAt`): the rows the scanner
kept are the reference's. `Halt` alone allows a scanner in the bare-CR phase
at an LF that ends a line, short of the bare LF the reference stopped at. -/
theorem stop_bare (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml) (W : Bytes) (s : MS)
    (h : (ref (trLB server mt ml) W).out = .bareLF ∨ (ref (trLB server mt ml) W).out = .bareLFOver)
    (hhalt : Halt (trLB server mt ml) W ((ref (trLB server mt ml) W).out, s))
    (hst : s.started = true) (hpos : s.pos ≤ W.length)
    (hfound : foundOf (trLB server mt ml) ((ref (trLB server mt ml) W).out, s) =
      refRows (trLB server mt ml) W) :
    W[s.pos]? = some bLF ∧ Open W s.pos ∧ NoDec (trLB server mt ml) W s.pos ∧
      Http1TrailerOver.EndOk (trLB server mt ml) (W.take s.pos) ∧
      (∃ ls t, split (W.take s.pos) = some (ls, t) ∧ t.getLast? ≠ some bCR) ∧
      ((s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos) ∧
      (server = true → ((ref (trLB server mt ml) W).out = .bareLFOver ↔
        tlq b (W.take (s.pos + 1)) = true)) ∧
      (server = false → (ref (trLB server mt ml) W).out = .bareLF) := by
  have hH := hhalt.2 hst (Or.inr h)
  dsimp only at hH
  obtain ⟨hinv, -, hlfcl, -⟩ := hH
  obtain ⟨hlf, hncr⟩ := hlfcl h
  have habs := hinv.2.1
  obtain ⟨-, -, hpend, -, -, -, -⟩ := hinv
  obtain ⟨ls', t', hsp', -, -, hph', -, -, -, -, -, hrows', -⟩ := id habs
  have hqlen : (W.take s.pos).length = s.pos := by simp; omega
  have hlt : s.pos < W.length := (List.getElem?_eq_some_iff.mp hlf).1
  have htk := take_succ_of W s.pos bLF hlf
  obtain ⟨k, v, hf⟩ : ∃ k v, first (trLB server mt ml) W = some (k, v) := by
    cases hf : first (trLB server mt ml) W with
    | none =>
      rw [ref_none_out _ hf] at h
      rcases Http1Rfc.Lines.endVerdict_cases (trLB server mt ml) W with e | e <;> rw [e] at h <;>
        simp at h
    | some kv => exact ⟨kv.1, kv.2, rfl⟩
  have hout := ref_some_out _ hf
  have hvb : v = .bareLF ∨ v = .bareLFOver := by rw [← hout]; exact h
  -- nothing up to the scanner's position settles the section
  have hN : NoDec (trLB server mt ml) W s.pos := by
    rcases hpend with h1 | ⟨h2, -⟩ | ⟨-, -, h3⟩
    · rw [hqlen] at h1; exact (noDec_take _ W s.pos s.pos le_rfl).mp h1
    · rw [hst] at h2; cases h2
    · have := first_take _ W s.pos _ _ h3
      rw [hf] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      rcases hvb with e | e <;> rw [e] at this <;> cases this.2
  obtain ⟨q, x, hk, hk1, hql, hkw, -, hNq, hv⟩ := settled _ hf
  obtain ⟨lsr, tr, hsr, hc⟩ := tr_settle hNq hv
  obtain ⟨rfl, hcr, rfl⟩ : x = bLF ∧ tr.getLast? ≠ some bCR ∧ v = bareVerdict (trLB server mt ml) lsr tr := by
    rcases hc with ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | hb
    · rcases hvb with e' | e' <;> rw [e'] at e <;> cases e
    · rcases hvb with e' | e' <;> rw [e'] at e <;> cases e
    · rcases hvb with e' | e' <;> rw [e'] at e <;> cases e
    · exact hb
  have hpk : s.pos + 1 ≤ k := by
    by_contra hlt'
    have := hN k (by omega) (by omega)
    rw [hk, hv] at this
    cases this
  -- the unfinished line at the scanner's position has no last CR
  have hc' : t'.getLast? ≠ some bCR := by
    intro hc'
    have hmem : bCR ∈ t' := List.mem_of_getLast? hc'
    unfold PhaseOk at hph'
    cases hphase : s.phase <;> rw [hphase] at hph' hncr
    · have := List.all_eq_true.mp hph'.1 bCR hmem
      rw [fieldByte_cr] at this; cases this
    · exact hph'.1 hmem
    · exact hncr rfl
    · have hs1 : split (W.take (s.pos + 1)) = some (ls' ++ [t'.dropLast], []) := by
        rw [htk, split_snoc, hsp', splitStep_crlf _ _ hc']
      by_cases hke : k = s.pos + 1
      · subst hke
        rw [show s.pos + 1 - 1 = s.pos by omega] at hk1
        rw [← hk1, hsp'] at hsr
        simp only [Option.some.injEq, Prod.mk.injEq] at hsr
        rw [hsr.2] at hc'
        exact hcr hc'
      · have hq : q = W.take (s.pos + 1) ++ (W.take (k - 1)).drop (s.pos + 1) := by
          rw [← hk1]; exact take_prefix_eq W (by omega)
        have hsr' := hsr
        rw [hq] at hsr'
        have hpre := Http1Rfc.Lines.split_prefix_lines hs1 hsr'
        have hl1 := hpre.length_le
        have hfr := congrArg (fun r => r.2.2.length) hfound
        simp only [foundOf, refRows, List.length_map] at hfr
        rw [Http1Rfc.Lines.ref_some hf] at hfr
        simp only at hfr
        rw [hk, linesAt_bare _ _ hsr hcr, placed_len, hrows', List.length_map,
          placed_len] at hfr
        simp at hl1
        omega
  -- so the LF at the scanner's position settles the section
  have hv' : verdictAt (trLB server mt ml) (W.take (s.pos + 1)) =
      some (bareVerdict (trLB server mt ml) ls' t') := by
    rw [htk]; exact verdictAt_bare _ _ ls' t' hsp' hc'
  have hf' := first_of_noDec _ W s.pos _ hN hlt hv'
  rw [hf] at hf'
  simp only [Option.some.injEq, Prod.mk.injEq] at hf'
  obtain ⟨-, hvv⟩ := hf'
  rw [hout, hvv]
  have hNq' := noDec_take_len _ hN (le_refl s.pos)
  obtain ⟨ls1, t1, hs1, hne, hov⟩ := lines_of_noDec hNq'
  rw [hsp'] at hs1
  simp only [Option.some.injEq, Prod.mk.injEq] at hs1
  obtain ⟨rfl, rfl⟩ := hs1
  refine ⟨hlf, open_of_noDec hN, hN, endOk_of_noDec hNq', ⟨ls', t', hsp', hc'⟩,
    abs_cr _ _ _ habs, fun hsv => ?_, fun hsv => ?_⟩
  · subst hsv
    have hlen := split_length _ _ _ hsp'
    rw [hqlen] at hlen
    rw [htk, tlq_bare b hsp' hne hc', hqlen, hbt, hbl, hov, bareVerdict_tr, tr_lineOver,
      ← hlen]
    generalize Http1Rfc.Lines.lineOverS ml (ls'.any Http1Rfc.Lines.proper1) t' = L
    generalize decide (s.pos + 1 > mt) = D
    cases L <;> cases D <;> simp
  · subst hsv
    rw [bareVerdict_tr]
    simp

/-- The section or a line past its limit, where the scanner stopped: up to
`K` octets, the scanner's `s.pos` or, right after a CR that the next octet
shows is bare, one more, the prefixes are before the empty line, and the `K`
octets are over the limits. -/
theorem stop_tooLarge (hbt : b.maxTrailer = mt) (hbl : b.maxFieldLine = ml) (W : Bytes) (s : MS)
    (_h : (ref (trLB server mt ml) W).out = .tooLarge)
    (hhalt : Halt (trLB server mt ml) W (.tooLarge, s))
    (hst : s.started = true) (hpos : s.pos ≤ W.length) :
    ∃ K, (K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧ (W.take s.pos).getLast? = some bCR ∧
        s.sect + mt + 1 ≤ s.pos ∧ ∃ x, W[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR)) ∧
      K ≤ W.length ∧ Open W K ∧ tlq b (W.take K) = true ∧
      NoDec (trLB server mt ml) W (s.pos - 1) ∧
      Http1TrailerOver.EndOk (trLB server mt ml) (W.take s.pos) ∧
      ((s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos) := by
  have hH := hhalt.2 hst (Or.inl rfl)
  dsimp only at hH
  obtain ⟨hinv, hbcl, -, htl⟩ := hH
  have htl := htl rfl
  have habs := hinv.2.1
  obtain ⟨-, -, hpend, -, -, -, hlast⟩ := hinv
  obtain ⟨ls', t', hsp', -, hl', hph', -, -, hsect, hprop, -, -, -⟩ := id habs
  rw [tr_sec] at hsect
  have hqlen : (W.take s.pos).length = s.pos := by simp; omega
  -- nothing before the scanner's last octet settles the section
  have hN1 : NoDec (trLB server mt ml) W (s.pos - 1) := by
    rcases hpend with h1 | ⟨h2, -⟩ | ⟨-, -, h3⟩
    · rw [hqlen] at h1
      exact noDec_mono _ ((noDec_take _ W s.pos s.pos le_rfl).mp h1) (by omega)
    · rw [hst] at h2; cases h2
    · obtain ⟨-, -, -, h4⟩ := (first_some_iff _ _ _ _).mp h3
      intro i hi1 hi2
      have := h4 i hi1 (by rw [hqlen]; omega)
      rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  -- and its last octet settles nothing, or passes the section's limit
  have hvpos : verdictAt (trLB server mt ml) (W.take s.pos) = none ∨
      verdictAt (trLB server mt ml) (W.take s.pos) = some .tooLarge := by
    rcases hpend with h1 | ⟨h2, -⟩ | ⟨-, -, h3⟩
    · rcases Nat.eq_zero_or_pos s.pos with h0 | h0
      · left
        rw [h0, List.take_zero]
        rfl
      · left
        have := h1 (W.take s.pos).length (by omega) le_rfl
        rwa [List.take_length] at this
    · rw [hst] at h2; cases h2
    · right
      obtain ⟨-, -, h3', -⟩ := (first_some_iff _ _ _ _).mp h3
      rwa [List.take_length] at h3'
  have hE : Http1TrailerOver.EndOk (trLB server mt ml) (W.take s.pos) := by
    intro ls'' l hs''
    have hl0 : l ≠ [] := by
      rintro rfl
      have hv : verdictAt (trLB server mt ml) (W.take s.pos) =
          closeVerdict (trLB server mt ml) ls'' [] (W.take s.pos).length := by
        unfold verdictAt
        rw [hs'']
        simp [List.getLast!_eq_getLast?_getD]
      rw [hv] at hvpos
      unfold closeVerdict at hvpos
      rw [tr_started] at hvpos
      simp at hvpos
      split at hvpos <;> cases hvpos
    exact ⟨hl0, hlast ls'' l hs'' (tr_started _) hl0⟩
  have hNq : NoDec (trLB server mt ml) (W.take s.pos) ((W.take s.pos).length - 1) := by
    rw [hqlen]; exact (noDec_take _ W s.pos _ (by omega)).mpr hN1
  obtain ⟨hne, hov⟩ := Http1TrailerOver.lines_ok _ hNq hE ls' t' hsp'
  have hOpen1 : Open W (s.pos - 1) := open_of_noDec hN1
  have hOpen : Open W s.pos := by
    rcases Nat.eq_zero_or_pos s.pos with h0 | h0
    · rw [h0] at hOpen1 ⊢; exact hOpen1
    · have e : s.pos - 1 + 1 = s.pos := by omega
      have := open_succ hOpen1 (by rw [e]; exact hsp') hne
      rwa [e] at this
  have hcrc := abs_cr _ _ _ habs
  have hlen := split_length _ _ _ hsp'
  rw [hqlen] at hlen hl'
  have htlq := Http1TrailerOver.tlq_split b hsp' hne
  rw [hbt, hbl, hov, hqlen] at htlq
  by_cases hT : tlq b (W.take s.pos) = true
  · exact ⟨s.pos, Or.inl rfl, hpos, hOpen, hT, hN1, hE, hcrc⟩
  rcases htl with ⟨hsec, hlone⟩ | hlo
  · rw [hsect, tr_maxSection] at hsec
    rw [tr_countsEnd, tr_maxSection, hsect] at hlone
    -- within the limits at `s.pos`, which passes the section's limit: a CR
    -- alone on its line, at the limit
    have hT' : decide ((s.pos - if t' = [bCR] then 1 else 0) > mt) = false := by
      cases e : decide ((s.pos - if t' = [bCR] then 1 else 0) > mt)
      · rfl
      · rw [htlq, e] at hT; simp at hT
    have htc : t' = [bCR] := by
      by_contra hn
      rw [ite_f hn] at hT'
      simp at hT'; omega
    rw [ite_t htc] at hT'
    have hpm : s.pos = mt + 1 := by simp at hT'; omega
    subst htc
    have hlast' : (W.take s.pos).getLast? = some bCR := by
      rw [(split_shape _ _ _ hsp').1]; simp
    unfold PhaseOk at hph'
    have hph4 : s.phase = .plain ∨ s.phase = .control ∨ s.phase = .cr ∨ s.phase = .bare := by
      cases s.phase <;> simp
    rcases hph4 with hphase | hphase | hphase | hphase <;> rw [hphase] at hph'
    · have := List.all_eq_true.mp hph'.1 bCR (by simp)
      rw [fieldByte_cr] at this; cases this
    · exact absurd (by simp) hph'.1
    · exact absurd ⟨rfl, hphase, by simp at hl'; omega, by rw [hph'.2.2.2]; simp, by omega⟩ hlone
    · rcases hbcl hphase hlast' with hlt | ⟨x, hx, hxl, hxc⟩
      · have : s.firstCr = 0 := by rw [hph'.2.2.1]; rfl
        simp at hl'; omega
      · have hlt : s.pos < W.length := (List.getElem?_eq_some_iff.mp hx).1
        have htk := take_succ_of W s.pos x hx
        have hs1 : split (W.take (s.pos + 1)) = some (ls', [bCR] ++ [x]) := by
          rw [htk, split_snoc, hsp', splitStep_other _ _ _ hxl]
        have hn1 : ¬ ([bCR] ++ [x] = [bCR]) := by simp
        refine ⟨s.pos + 1, Or.inr ⟨rfl, hphase, hlast', by rw [hsect]; omega, x, hx, hxl, hxc⟩,
          hlt, open_succ hOpen hs1 hne, ?_, hN1, hE, hcrc⟩
        rw [Http1TrailerOver.tlq_split b hs1 hne, ite_f hn1, hbt]
        have : (W.take (s.pos + 1)).length = s.pos + 1 := by simp; omega
        rw [this]
        simp; omega
  · rw [lineOver_open _ W s ls' t' hsp' hpos hl' hph' hprop (by omega),
      tr_lineOver] at hlo
    rw [htlq, hlo] at hT
    simp at hT

/-- A scanner ready after octets `q`: a CR it is after is before its position. -/
theorem ready_cr (B : LB) (q : Bytes) (s : MS) (h : Ready B q s) :
    (s.phase = .cr ∨ s.phase = .bare) → s.line + s.firstCr < s.pos := by
  exact abs_cr B q s h.1

end Http1TrailerStop

#print axioms Http1TrailerStop.stop_more
#print axioms Http1TrailerStop.stop_done
#print axioms Http1TrailerStop.no_doneOver
#print axioms Http1TrailerStop.stop_bare
#print axioms Http1TrailerStop.stop_tooLarge
#print axioms Http1TrailerStop.ready_cr
