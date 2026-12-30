import Http1BridgeLinesStep.Advance

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Bridge (sb)
open Http1ChunkLine (specByte specBytes)
open CodecInputProofs (cnt)
open Http1ChunkLine (if_t if_f)

namespace Http1BridgeLines

set_option autoImplicit false

/-! ## The judge at the window's end -/

/-- The window reaches the field section's start. -/
theorem window_ge (B : LB) (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) :
    s.sect ≤ window B w s ∧ window B w s ≤ w.length := by
  obtain ⟨hlen, hpos, hlp, hsl, -⟩ := hwf
  unfold window
  dsimp only
  constructor
  · apply Nat.le_min.mpr
    refine ⟨?_, by omega⟩
    split <;> split <;> omega
  · exact Nat.min_le_right _ _

/-- The start-line search from a `WF` state, up to a place between where it
stopped and the octets' end, keeps `WF` and stops at or before that place. -/
theorem words_wf (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (hst : s.started = false)
    (upto : Nat) (h1 : s.wordsAt ≤ upto) (h2 : upto ≤ w.length) :
    WI w s.line (Http1BridgeLinesModel.words w upto s) ∧
      (Http1BridgeLinesModel.words w upto s).wordsAt ≤ upto := by
  obtain ⟨-, -, -, -, -, -, -, hsp2, hns, -⟩ := hwf
  obtain ⟨a, -, c, d⟩ := hns hst
  have := words_inv w upto h2 s.line s ⟨a, hsp2, c, fun h => d (by omega)⟩
  exact ⟨this.1, by have := this.2.2; omega⟩

/-- `Scanner::judge`, with the window's end at or past the field section's
start, inside the octets. -/
theorem judge_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (e : Usize) (he : s.sect ≤ e.val) :
    ∃ f st', http1.lines.Scanner.judge st bytes bd e = ok (f, st') ∧
      outOf f = (judge (lbOf startLine bd) (sb bytes) s e.val).1 ∧
      Rel st' rows (judge (lbOf startLine bd) (sb bytes) s e.val).2 := by
  have hrel0 := hrel
  have hwf0 := hwf
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.judge judge
  have hcond : (decide (¬st.started = true) && bd.words) =
      (!s.started && (lbOf startLine bd).words) := by
    rw [hstd]; simp [lbOf]
  rw [hcond]
  by_cases hc : (!s.started && (lbOf startLine bd).words) = true
  · rw [if_t hc, if_t hc]
    have hst : s.started = false := by simp at hc; exact hc.1
    obtain ⟨n, hn, hnv⟩ := start_length_spec st rows s hrel0 hlp
      (fun h => by have := (hcr h).1; omega)
    rw [hn, bind_ok]
    simp only [lift, bind_ok]
    have hsl2 : startLength s ≤ s.pos - s.line := by
      unfold startLength; split <;> omega
    have hup : (core.num.Usize.wrapping_add st.line n).val = s.line + startLength s := by
      rw [wadd _ _ (by rw [hline, hnv]; omega), hline, hnv]
    generalize core.num.Usize.wrapping_add st.line n = U at hup ⊢
    obtain ⟨st1, hw1, hrel1⟩ := words_spec rows bytes U (by rw [hup]; omega) st s hrel0
    rw [hw1, bind_ok]
    rw [hup] at hrel1
    obtain ⟨hWI, hwa1⟩ := words_wf (sb bytes) L.val s hwf0 hst (s.line + startLength s)
      (hns hst).2.1 (by rw [sb_length]; omega)
    obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape (sb bytes) (s.line + startLength s) s
    generalize Http1BridgeLinesModel.words (sb bytes) (s.line + startLength s) s = s1
      at hrel1 hWI hwa1 hsh ⊢
    subst hsh
    obtain ⟨c, hc1, hcv⟩ := cr_at_spec st1 rows _ hrel1 (by
      intro h
      dsimp only at h ⊢
      rcases h with h | h
      · have := (hcr h).1; omega
      · have := hbr h; omega)
    rw [hc1, bind_ok]
    obtain ⟨-, -, hf1, hf2⟩ := hWI
    have hline1 := hrel1.2.1
    obtain ⟨o, ho, hov⟩ := start_flaw_spec st1 rows bd startLine bytes _ hrel1 st1.line U c
      (crAt { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 }) hcv
      (by rw [hline1, hup]; dsimp only; omega) (by rw [hup]; omega) hlen
      (by
        intro h
        obtain ⟨a, b, -⟩ := hf1 h
        rw [hline1, hup]; dsimp only at a b hwa1 ⊢; omega)
      (by
        intro h
        obtain ⟨a, b, -⟩ := hf2 h
        rw [hup]; dsimp only at a b hwa1 ⊢; omega)
    rw [hline1, hup] at hov
    rw [ho, bind_ok]
    dsimp only at hov ⊢
    rw [← hov]
    rcases o with _ | f
    · exact ⟨_, _, rfl, rfl, hrel1⟩
    · exact ⟨_, _, rfl, rfl, hrel1⟩
  · rw [if_f hc, if_f hc]
    have hsec := section_over_spec st rows bd startLine s hrel0 e he hsl (fun h => by have := hcr h; omega)
    by_cases hs : s.started = true
    · rw [if_t (hstd ▸ hs : st.started = true), if_f (by simp [hs] : ¬ (!s.started) = true)]
      rw [hsec, bind_ok]
      by_cases ho : sectionOver (lbOf startLine bd) s e.val = true
      · rw [if_t ho, if_t ho]; exact ⟨_, _, rfl, rfl, hrel0⟩
      · rw [if_f ho, if_f ho]
        obtain ⟨n, hn, hnv⟩ := length_spec st rows s hrel0 hlp
        rw [hn, bind_ok, Http1Bridge.at_eq, bind_ok, line_over_spec st bd startLine s hprop,
          bind_ok]
        have hoct : (Http1Bridge.at16 bytes.val st.line.val).val = octet (sb bytes) s.line := by
          rw [← hline, octet_at]
        rw [hnv, hoct]
        by_cases hl : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s
            (Http1BridgeLinesModel.length s) (octet (sb bytes) s.line) = true
        · rw [if_t hl, if_t hl]; exact ⟨_, _, rfl, rfl, hrel0⟩
        · rw [if_f hl, if_f hl]; exact ⟨_, _, rfl, rfl, hrel0⟩
    · rw [if_f (hstd ▸ hs : ¬ st.started = true), if_t (by simpa using hs : (!s.started) = true)]
      rw [hsec, bind_ok]
      by_cases ho : sectionOver (lbOf startLine bd) s e.val = true
      · rw [if_t ho, if_t ho]; exact ⟨_, _, rfl, rfl, hrel0⟩
      · rw [if_f ho, if_f ho]; exact ⟨_, _, rfl, rfl, hrel0⟩

/-- The model's judge keeps `WF` when the scan goes on. -/
theorem judge_wf (B : LB) (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) (e : Nat) :
    WF w L (judge B w s e).2 := by
  have hwf0 := hwf
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  unfold judge
  by_cases hc : (!s.started && B.words) = true
  · rw [if_t hc]
    dsimp only
    have hst : s.started = false := by simp at hc; exact hc.1
    have hsl2 : startLength s ≤ s.pos - s.line := by
      unfold startLength; split <;> omega
    obtain ⟨hWI, hwa1⟩ := words_wf w L s hwf0 hst (s.line + startLength s) (hns hst).2.1
      (by omega)
    obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape w (s.line + startLength s) s
    rw [hsh] at hWI hwa1 ⊢
    obtain ⟨a, b, c, d⟩ := hWI
    refine ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, b, ?_, hrl⟩
    intro _
    refine ⟨a, ?_, c, fun h => d (by omega)⟩
    dsimp only at hwa1 ⊢
    have : startLength { s with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 } =
        startLength s := rfl
    rw [this]; exact hwa1
  · rw [if_f hc]
    split <;> (try split) <;> (try split) <;> exact hwf0

private theorem judge_ne_bareLF (B : LB) (w : Bytes) (s : MS) (e : Nat) :
    (judge B w s e).1 ≠ .bareLF := by
  unfold judge
  split
  · dsimp only
    split <;> simp
  · split
    · split <;> simp
    · split
      · simp
      · split <;> simp

/-! ## The loop -/

theorem lines_loop_stop {L : Usize} (st : http1.lines.Scanner) (bytes : Slice U8)
    (rows : Array http1.lines.Row L) (bd : http1.lines.Bounds) (f : http1.lines.Found) :
    http1.lines.Scanner.lines_loop st bytes rows bd f false = ok (st, rows, f) := by
  rw [http1.lines.Scanner.lines_loop]
  simp

/-- The loop of `Scanner::lines` computes the model's `loop` with any fuel above
`mu`: it ends, and the model never runs out. -/
theorem loop_spec {L : Usize} (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) :
    ∀ (n : Nat) (st : http1.lines.Scanner) (rows : Array http1.lines.Row L) (s : MS),
      Rel st rows s → WF (sb bytes) L.val s → mu (sb bytes) s < n →
      ∃ st' rows' f, http1.lines.Scanner.lines_loop st bytes rows bd .More true =
          ok (st', rows', f) ∧
        outOf f = (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 ∧
        Rel st' rows' (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2 ∧
        ((Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 = .more →
          WF (sb bytes) L.val
            (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2) ∧
        ((Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).1 = .bareLF →
          WF (sb bytes) L.val
            (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2 ∧
          (Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s).2.pos <
            (sb bytes).length) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro st rows s hrel hwf hmu
    rw [http1.lines.Scanner.lines_loop]
    simp only [↓reduceIte]
    obtain ⟨E, hE, hEv⟩ := window_spec st rows bd startLine bytes s hrel hwf
    rw [hE, bind_ok, settled_spec st E s hrel.1, bind_ok]
    obtain ⟨hws, hwl⟩ := window_ge (lbOf startLine bd) (sb bytes) L.val s hwf
    rw [← hEv] at hws hwl
    rw [sb_length] at hwl
    simp only [Http1BridgeLinesModel.loop]
    rw [← hEv]
    by_cases hge : s.pos ≥ E.val
    · simp only [hge, decide_true, ↓reduceIte]
      obtain ⟨f, st', hj, h1, h2⟩ := judge_spec st rows bd startLine bytes s hrel hwf E hws
      simp only [hj, bind_ok, uncurry_apply_pair, lines_loop_stop]
      have := judge_wf (lbOf startLine bd) (sb bytes) L.val s hwf E.val
      exact ⟨_, _, _, rfl, h1, h2, fun _ => this,
        fun h => absurd h (judge_ne_bareLF _ _ _ _)⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨f, st', rows', ha, h1, h2⟩ := advance_spec st rows bd startLine bytes s hrel hwf E
        hwl (by omega)
      obtain ⟨hw1, hw2⟩ := advance_wf (lbOf startLine bd) (sb bytes) L.val s hwf E.val
        (by rw [sb_length]; exact hwl) (by omega)
      simp only [ha, bind_ok, uncurry_apply_pair]
      generalize advance (lbOf startLine bd) (sb bytes) L.val s E.val = A at h1 h2 hw1 hw2 ⊢
      obtain ⟨o, s'⟩ := A
      dsimp only at h1 h2 hw1 hw2 ⊢
      subst h1
      cases f with
      | More =>
        obtain ⟨hw, hm⟩ := hw1 rfl
        simp only [outOf]
        exact ih st' rows' s' h2 hw (by omega)
      | End k =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | EndOver k =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | BareLf =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun _ => hw2 rfl⟩
      | Start g =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | TooLarge =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩
      | BareLfOver =>
        simp only [outOf, lines_loop_stop]
        exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp at h, fun h => by simp at h⟩

/-- `Scanner::lines`, with fuel above `mu`. -/
theorem lines_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) (n : Nat) (hn : mu (sb bytes) s < n) :
    ∃ f st' rows', http1.lines.Scanner.lines st bytes rows bd = ok (f, st', rows') ∧
      outOf f = (linesF (lbOf startLine bd) (sb bytes) L.val n s).1 ∧
      Rel st' rows' (linesF (lbOf startLine bd) (sb bytes) L.val n s).2 ∧
      ((linesF (lbOf startLine bd) (sb bytes) L.val n s).1 = .more →
        WF (sb bytes) L.val (linesF (lbOf startLine bd) (sb bytes) L.val n s).2) := by
  unfold http1.lines.Scanner.lines linesF
  obtain ⟨st1, rows1, f, hl, h1, h2, hw1, hw2⟩ :=
    loop_spec bd startLine bytes n st rows s hrel hwf hn
  simp only [hl, bind_ok, uncurry_apply_pair]
  generalize Http1BridgeLinesModel.loop (lbOf startLine bd) (sb bytes) L.val n s = A
    at h1 h2 hw1 hw2 ⊢
  obtain ⟨o, s1⟩ := A
  dsimp only at h1 h2 hw1 hw2 ⊢
  subst h1
  cases f with
  | More => exact ⟨_, _, _, rfl, rfl, h2, hw1⟩
  | End k => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | EndOver k => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | Start g => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | TooLarge => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | BareLfOver => exact ⟨_, _, _, rfl, rfl, h2, fun h => by simp [outOf] at h⟩
  | BareLf =>
    obtain ⟨hw, hinside⟩ := hw2 rfl
    rw [sb_length] at hinside
    have hw0 := hw
    have hrel1 := h2
    simp only [outOf]
    obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
      hstart, hcount, hrows⟩ := h2
    obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hw
    rw [sb_length] at hlen hpos
    simp only [lift, bind_ok]
    have hE : (core.num.Usize.wrapping_add st1.at 1#usize).val = s1.pos + 1 := by
      rw [wadd _ _ (by rw [hat]; simp; omega), hat]; simp
    generalize core.num.Usize.wrapping_add st1.at 1#usize = E at hE ⊢
    rw [← hE]
    have hcond : (decide (¬st1.started = true) && bd.words) =
        (!s1.started && (lbOf startLine bd).words) := by
      rw [hstd]; simp [lbOf]
    rw [hcond]
    by_cases hc : (!s1.started && (lbOf startLine bd).words) = true
    · rw [if_t hc, if_t hc]
      have hst : s1.started = false := by simp at hc; exact hc.1
      have hsl2 : startLength s1 ≤ s1.pos - s1.line := by
        unfold startLength; split <;> omega
      obtain ⟨st2, hw2', hrel2⟩ := words_spec rows1 bytes st1.at (by rw [hat]; omega) st1 s1 hrel1
      rw [hw2', bind_ok]
      rw [hat] at hrel2
      obtain ⟨hWI, hwa2⟩ := words_wf (sb bytes) L.val s1 hw0 hst s1.pos
        (by have := (hns hst).2.1; omega) (by rw [sb_length]; omega)
      obtain ⟨wa, sp, f1, f2, hsh⟩ := words_shape (sb bytes) s1.pos s1
      generalize Http1BridgeLinesModel.words (sb bytes) s1.pos s1 = s2 at hrel2 hWI hwa2 hsh ⊢
      subst hsh
      obtain ⟨c, hc1, hcv⟩ := cr_at_spec st2 rows1 _ hrel2 (by
        intro h
        dsimp only at h ⊢
        rcases h with h | h
        · have := (hcr h).1; omega
        · have := hbr h; omega)
      rw [hc1, bind_ok]
      obtain ⟨-, -, hf1, hf2⟩ := hWI
      have hline2 := hrel2.2.1
      have hat2 := hrel2.1
      obtain ⟨o, ho, hov⟩ := start_flaw_spec st2 rows1 bd startLine bytes _ hrel2 st2.line st2.at c
        (crAt { s1 with wordsAt := wa, spaces := sp, firstSp := f1, secondSp := f2 }) hcv
        (by rw [hline2, hat2]; dsimp only; omega) (by rw [hat2]; dsimp only; omega) hlen
        (by
          intro h
          obtain ⟨a, b, -⟩ := hf1 h
          rw [hline2, hat2]; dsimp only at a b hwa2 ⊢; omega)
        (by
          intro h
          obtain ⟨a, b, -⟩ := hf2 h
          rw [hat2]; dsimp only at a b hwa2 ⊢; omega)
      rw [ho, bind_ok]
      rw [hline2, hat2] at hov
      dsimp only at hov ⊢
      rw [← hov]
      rcases o with _ | f
      · have hs2 : st2.started = false := by
          have := hrel2.2.2.2.2.2.2.2.1
          dsimp only at this; rw [this, hst]
        simp only [Option.map_none, hs2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, _, _, rfl, rfl, hrel2, fun h => by simp at h⟩
      · exact ⟨_, _, _, rfl, rfl, hrel2, fun h => by simp at h⟩
    · rw [if_f hc, if_f hc]
      have hcond2 : (st1.started && decide (¬bd.lf_first = true)) =
          (s1.started && !(lbOf startLine bd).lfFirst) := by
        rw [hstd]; simp [lbOf]
      rw [hcond2]
      by_cases hc2 : (s1.started && !(lbOf startLine bd).lfFirst) = true
      · rw [if_t hc2, if_t hc2]
        rw [section_over_spec st1 rows1 bd startLine s1 hrel1 E (by rw [hE]; omega) hsl (by omega),
          bind_ok]
        by_cases ho : sectionOver (lbOf startLine bd) s1 E.val = true
        · rw [if_t ho, if_t ho]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
        · rw [if_f ho, if_f ho]
          obtain ⟨m, hm, hmv⟩ := length_spec st1 rows1 s1 hrel1 hlp
          rw [hm, bind_ok, Http1Bridge.at_eq, bind_ok, line_over_spec st1 bd startLine s1 hprop,
            bind_ok]
          have hoct : (Http1Bridge.at16 bytes.val st1.line.val).val = octet (sb bytes) s1.line := by
            rw [← hline, octet_at]
          rw [hmv, hoct]
          by_cases hl : Http1BridgeLinesModel.lineOver (lbOf startLine bd) s1
              (Http1BridgeLinesModel.length s1) (octet (sb bytes) s1.line) = true
          · rw [if_t hl, if_t hl]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
          · rw [if_f hl, if_f hl]; exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩
      · rw [if_f hc2, if_f hc2]
        exact ⟨_, _, _, rfl, rfl, hrel1, fun h => by simp at h⟩

/-! ## The scan -/

/-- The fuel the model is run with is more than `mu` of any `WF` state. -/
theorem mu_lt_fuel (w : Bytes) (L : Nat) (s : MS) (hwf : WF w L s) : mu w s < fuel w := by
  have := hwf.2.1
  unfold mu fuel
  split <;> omega

theorem with_phase (st : http1.lines.Scanner) (p : http1.lines.Phase) (h : st.phase = p) :
    { st with phase := p } = st := by
  subst h; rfl

/-- `Scanner::scan`: the translation returns `ok` with the model's `scan`, run
with `fuel`, on the spec octets of the slice. The model's loop never runs out
of that fuel (`mu_lt_fuel`, `loop_spec`), so the translated loop ends with the
model's result. When the scan goes on, its state is `WF` again. -/
theorem scan_spec {L : Usize} (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (bd : http1.lines.Bounds) (startLine : Bool) (bytes : Slice U8) (s : MS)
    (hrel : Rel st rows s) (hwf : WF (sb bytes) L.val s) :
    ∃ f st' rows', http1.lines.Scanner.scan st bytes rows bd = ok (f, st', rows') ∧
      outOf f = (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).1 ∧
      Rel st' rows' (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).2 ∧
      ((scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).1 = .more →
        WF (sb bytes) L.val (scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s).2) := by
  have hwf0 := hwf
  have hmu := mu_lt_fuel (sb bytes) L.val s hwf
  obtain ⟨hat, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
    hstart, hcount, hrows⟩ := hrel
  obtain ⟨hlen, hpos, hlp, hsl, hcr, hbr, hpc, hsp2, hns, hrl⟩ := hwf
  rw [sb_length] at hlen hpos
  unfold http1.lines.Scanner.scan scan
  revert hph
  cases hp : st.phase <;> intro hph <;> simp only [bind_ok, uncurry_apply_pair]
  all_goals
    have hrelP : Rel st rows s :=
      ⟨hat, hline, by rw [hp]; exact hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp,
        hfsp, hssp, hstart, hcount, hrows⟩
    rw [with_phase st _ hp]
    obtain ⟨q, hq, hqv⟩ := quiet_spec _ rows bd startLine s hrelP
    rw [hq, bind_ok]
  · -- Plain
    have hph' : s.phase = .plain := by rw [← hph]; rfl
    have hqv' : (Slice.len bytes ≤ q) ↔ (sb bytes).length ≤ quiet (lbOf startLine bd) s := by
      rw [UScalar.le_equiv, slice_len, hqv, sb_length]
      have := len_le bytes
      omega
    by_cases hQ : (sb bytes).length ≤ quiet (lbOf startLine bd) s
    · have hc : (true && decide (Slice.len bytes ≤ q)) = true := by simp [hqv'.mpr hQ]
      rw [if_t hc, if_t (And.intro hph' hQ)]
      have hsw : (st.started || decide (¬bd.words = true)) =
          (s.started || !(lbOf startLine bd).words) := by
        rw [hstd]; simp [lbOf]
      rw [hsw]
      obtain ⟨r, hr, hrv⟩ : ∃ r : Usize,
          (if (s.started || !(lbOf startLine bd).words) = true then
            http1.class.scan http1.class.FieldByte.Insts.Fictionet_codecAsciiClass bytes st.at
          else http1.class.scan http1.class.WordByte.Insts.Fictionet_codecAsciiClass bytes st.at) =
            ok r ∧
          r.val = (if (s.started || !(lbOf startLine bd).words) = true then
            lead Http1Bridge.fieldByte ((sb bytes).drop s.pos)
          else lead Http1Bridge.wordByte ((sb bytes).drop s.pos)) := by
        by_cases hsw' : (s.started || !(lbOf startLine bd).words) = true
        · obtain ⟨n, hn, hnv⟩ := Http1Bridge.scan_spec
            http1.class.FieldByte.Insts.Fictionet_codecAsciiClass _ Http1Bridge.FieldByte_has bytes
            st.at
          refine ⟨n, by rw [if_t hsw', hn], ?_⟩
          rw [if_t hsw', hnv, hat, sb, ← Http1ChunkLine.specBytes_drop, lead_specBytes]
        · obtain ⟨n, hn, hnv⟩ := Http1Bridge.scan_spec
            http1.class.WordByte.Insts.Fictionet_codecAsciiClass _ Http1Bridge.WordByte_has bytes
            st.at
          refine ⟨n, by rw [if_f hsw', hn], ?_⟩
          rw [if_f hsw', hnv, hat, sb, ← Http1ChunkLine.specBytes_drop, lead_specBytes]
      rw [hr, bind_ok]
      simp only [lift, bind_ok]
      rw [← hrv]
      have hrle : r.val ≤ (sb bytes).length - s.pos := by
        rw [hrv]
        split
        · have := lead_le Http1Bridge.fieldByte ((sb bytes).drop s.pos); simpa using this
        · have := lead_le Http1Bridge.wordByte ((sb bytes).drop s.pos); simpa using this
      rw [sb_length] at hrle
      have hi2 : (core.num.Usize.wrapping_add st.at r).val = s.pos + r.val := by
        rw [wadd _ _ (by rw [hat]; omega), hat]
      generalize core.num.Usize.wrapping_add st.at r = A at hi2 ⊢
      have hrelA :
          Rel { st with «at» := A, phase := .Plain } rows { s with pos := s.pos + r.val } :=
        ⟨hi2, hline, hph, hdirty, hbare, hfcr, hemp, hstd, hsect, hprop, hwa', hsp, hfsp, hssp,
          hstart, hcount, hrows⟩
      have hwfA := wf_move (sb bytes) L.val s hwf0 (by rw [hph']; decide) (s.pos + r.val) (by omega)
        (by rw [sb_length]; omega)
      by_cases hge : s.pos + r.val ≥ (sb bytes).length
      · have hge' : A ≥ Slice.len bytes := by
          rw [ge_iff_le, UScalar.le_equiv, slice_len, hi2]; rw [sb_length] at hge; exact hge
        rw [if_t hge', if_t hge]
        exact ⟨_, _, _, rfl, rfl, hrelA, fun _ => hwfA⟩
      · have hge' : ¬ A ≥ Slice.len bytes := by
          rw [ge_iff_le, UScalar.le_equiv, slice_len, hi2]; rw [sb_length] at hge; exact hge
        rw [if_f hge', if_f hge]
        exact lines_spec _ rows bd startLine bytes _ hrelA hwfA _
          (mu_lt_fuel (sb bytes) L.val _ hwfA |>.trans_le (le_refl _))
    · have hc : ¬ (true && decide (Slice.len bytes ≤ q)) = true := by
        simpa [hqv'] using hQ
      rw [if_f hc, if_f (fun h => hQ h.2)]
      obtain ⟨f, st', rows', hl, h1, h2, h3⟩ := lines_spec _ rows bd startLine bytes s hrelP hwf0 _
        hmu
      exact ⟨f, st', rows', hl, h1, h2, h3⟩
  all_goals
    have hnp : ¬ (s.phase = .plain ∧ (sb bytes).length ≤ quiet (lbOf startLine bd) s) := by
      rw [← hph]; simp [phOf]
    rw [if_f hnp]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, st', rows', hl, h1, h2, h3⟩ :=
      lines_spec _ rows bd startLine bytes s hrelP hwf0 _ hmu
    exact ⟨f, st', rows', hl, h1, h2, h3⟩

end Http1BridgeLines

#print axioms Http1BridgeLines.sat_val
#print axioms Http1BridgeLines.octet_sb
#print axioms Http1BridgeLines.row_spec
#print axioms Http1BridgeLines.set_row_spec
#print axioms Http1BridgeLines.taken_spec
#print axioms Http1BridgeLines.started_spec
#print axioms Http1BridgeLines.settled_spec
#print axioms Http1BridgeLines.may_end_spec
#print axioms Http1BridgeLines.length_spec
#print axioms Http1BridgeLines.line_over_spec
#print axioms Http1BridgeLines.section_over_spec
#print axioms Http1BridgeLines.start_length_spec
#print axioms Http1BridgeLines.cr_at_spec
#print axioms Http1BridgeLines.quiet_spec
#print axioms Http1BridgeLines.window_spec
#print axioms Http1BridgeLines.stop_spec
#print axioms Http1BridgeLines.words_loop_spec
#print axioms Http1BridgeLines.words_spec
#print axioms Http1BridgeLines.words_shape
#print axioms Http1BridgeLines.start_flaw_spec
#print axioms Http1BridgeLines.words_inv
#print axioms Http1BridgeLines.close_spec
#print axioms Http1BridgeLines.advance_spec
#print axioms Http1BridgeLines.close_wf
#print axioms Http1BridgeLines.stop_wf
#print axioms Http1BridgeLines.advance_wf
#print axioms Http1BridgeLines.judge_spec
#print axioms Http1BridgeLines.judge_wf
#print axioms Http1BridgeLines.loop_spec
#print axioms Http1BridgeLines.lines_spec
#print axioms Http1BridgeLines.mu_lt_fuel
#print axioms Http1BridgeLines.scan_spec
