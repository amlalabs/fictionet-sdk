import Http1BridgeLinesRefWords

/-! # The lines of a section: a line ends

`close` of `Http1BridgeLinesModel`, at the CRLF that ends a line, against
`closeVerdict` and `linesAt` of the reference (`close_ref`). Imports no
translation. -/

namespace Http1BridgeLinesModel

open Http1Spec Http1Spec.Ref Http1BridgeLinesFacts
open Http1Bridge (fieldByte)

set_option autoImplicit false

/-! ## What the reference finds, as the scanner writes it -/

/-- Where a settled scan left the scanner. At the end of the section: at the
start of a line with nothing read of it. Short of it, once the start-line is
read (or for a section without one): the octets looked at as `Inv0` says;
after a CR that turned out bare, the octet after that CR either looked at or
the next, neither LF nor CR; at an LF with no CR before it, that LF; and the
section over its limit there (not by a CR alone on its line, which a section
that does not count its closing CRLF does not count yet), or the unfinished
line over the line limit. -/
def Halt (B : LB) (w : Bytes) (r : Out × MS) : Prop :=
  (∀ n, (r.1 = .done n ∨ r.1 = .doneOver n) →
    r.2.line = r.2.pos ∧ r.2.phase = .plain ∧ r.2.dirty = false ∧ r.2.bare = false) ∧
  (r.2.started = true → (r.1 = .tooLarge ∨ r.1 = .bareLF ∨ r.1 = .bareLFOver) →
    Inv0 B w r.2 ∧
    (r.2.phase = .bare → (w.take r.2.pos).getLast? = some bCR →
      r.2.line + r.2.firstCr + 1 < r.2.pos ∨
        ∃ x, w[r.2.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR) ∧
    ((r.1 = .bareLF ∨ r.1 = .bareLFOver) → w[r.2.pos]? = some bLF ∧ r.2.phase ≠ .cr) ∧
    (r.1 = .tooLarge → (r.2.sect + B.maxSection + 1 ≤ r.2.pos ∧
        ¬ (B.countsEnd = false ∧ r.2.phase = .cr ∧ r.2.line + 1 = r.2.pos ∧ r.2.bare = false ∧
          r.2.sect + B.maxSection + 1 = r.2.pos)) ∨
      Http1BridgeLinesModel.lineOver B r.2 (length r.2) (octet w r.2.line) = true))

/-- A settled scan: not `more`, the reference's verdict, start-line and
field lines, the end of the section where it ends, and where the scanner is
(`Halt`). -/
def Final (B : LB) (w : Bytes) (r : Out × MS) : Prop :=
  r.1 ≠ .more ∧ foundOf B r = refRows B w ∧
    (∀ n, (r.1 = .done n ∨ r.1 = .doneOver n) → r.2.pos = n) ∧ Halt B w r

theorem refRows_of_first (B : LB) (w : Bytes) (k : Nat) (v : Out) (h : first B w = some (k, v)) :
    refRows B w = (v, (linesAt B (w.take k) v).1.map (fun p => rowM p.1 p.2),
      (linesAt B (w.take k) v).2.map (fun p => rowM p.1 p.2)) := by
  unfold refRows ref
  rw [h]

theorem refRows_of_none (B : LB) (w : Bytes) (h : first B w = none) :
    refRows B w = (endVerdict B w, (linesAt B w (endVerdict B w)).1.map (fun p => rowM p.1 p.2),
      (linesAt B w (endVerdict B w)).2.map (fun p => rowM p.1 p.2)) := by
  unfold refRows ref
  rw [h]

theorem found_eq (B : LB) (ls : List Bytes) (v : Out) (s : MS) (h : LsOk B ls s) :
    foundOf B (v, s) = (v, (placed B ls).1.map (fun p => rowM p.1 p.2),
      (placed B ls).2.map (fun p => rowM p.1 p.2)) := by
  obtain ⟨_, hst, _, _, hstart, hrows⟩ := h
  unfold foundOf
  simp only [Prod.mk.injEq, true_and]
  refine ⟨?_, hrows⟩
  rw [hst, hstart]
  unfold placed
  cases B.startLine <;> cases started B ls <;> rfl

theorem placed_not_started (B : LB) (ls : List Bytes) (h : started B ls = false) :
    placed B ls = (none, []) := by
  obtain ⟨hb, hs, _, _⟩ := not_started_shape B ls h
  unfold placed fieldLines
  simp [hb, hs, h]

theorem mem_zipIdx_lt {α : Type} (l : List α) (x : α × Nat) (h : x ∈ l.zipIdx) :
    x.2 < l.length := by
  have := List.mem_zipIdx h
  omega

/-- A field line more. -/
theorem placed_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    placed B (ls ++ [l]) = ((placed B ls).1, (placed B ls).2 ++ [(off ls ls.length, l)]) := by
  have hsk := skipped_snoc_of_started B ls l h
  have hst := started_snoc B ls l h
  have hfl := fieldLines_snoc B ls l h
  have hbase : (if B.startLine then skipped B ls + 1 else 0) + (fieldLines B ls).length =
      ls.length := by
    unfold fieldLines
    unfold started at h
    cases hb : B.startLine
    · simp
    · simp [hb] at h ⊢; omega
  unfold placed
  rw [hsk, hst, h, hfl]
  simp only [Prod.mk.injEq]
  constructor
  · cases hb : B.startLine
    · rfl
    · have hlt : skipped B ls < ls.length := by
        unfold started at h; simp [hb] at h; omega
      simp only [Bool.and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      refine ⟨off_snoc ls l _ (by omega), ?_⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · rw [List.zipIdx_append, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro x hx
      have := mem_zipIdx_lt _ x hx
      rw [off_snoc ls l _ (by omega)]
    · simp only [List.zipIdx_singleton, Nat.zero_add, List.map_cons, List.map_nil,
        List.cons.injEq, Prod.mk.injEq, and_true]
      rw [show (fieldLines B ls).length + (if B.startLine then skipped B ls + 1 else 0) =
        ls.length by omega]
      exact off_snoc ls l _ (le_refl _)

/-! ## Octets -/

theorem fieldByte_cr : fieldByte bCR = false := by decide
theorem fieldByte_lf : fieldByte bLF = false := by decide

theorem ws_octet (x : Http1Spec.Byte) :
    (x.toNat != 32 && x.toNat != 9) = !isWsp x := by
  revert x; decide

theorem octet_some (w : Bytes) (i : Nat) (x : Http1Spec.Byte) (h : w[i]? = some x) :
    octet w i = x.toNat := by
  simp [octet, h]

theorem beforeCr_cr (l : Bytes) (h : bCR ∉ l) : beforeCr (l ++ [bCR]) = l := by
  unfold beforeCr
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ≠ bCR := fun he => h (he ▸ List.mem_cons_self ..)
    have hl : bCR ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih hl]

theorem beforeCr_append (l u : Bytes) (h : bCR ∈ l) : beforeCr (l ++ u) = beforeCr l := by
  unfold beforeCr
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x = bCR
    · simp [hx]
    · have hl : bCR ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      simp [hx, ih hl]

theorem beforeCr_of_not_mem (l : Bytes) (h : bCR ∉ l) : beforeCr l = l := by
  unfold beforeCr
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : x ≠ bCR := fun he => h (he ▸ List.mem_cons_self ..)
    have hl : bCR ∉ l := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hx, ih hl]

theorem beforeCr_not_mem (l : Bytes) : bCR ∉ beforeCr l := by
  intro hm
  have := mem_takeWhile_imp' hm
  simp at this

theorem beforeCr_prefix (l : Bytes) : beforeCr l <+: l := List.takeWhile_prefix _

/-- The first CR of a line that holds one is where its part before a CR ends. -/
theorem beforeCr_at (l : Bytes) (h : bCR ∈ l) : l[(beforeCr l).length]? = some bCR := by
  unfold beforeCr
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hx : x = bCR
    · simp [hx]
    · have hl : bCR ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      have hx' : (x != bCR) = true := by simpa using hx
      simp only [List.takeWhile_cons, hx', ↓reduceIte, List.length_cons,
        List.getElem?_cons_succ]
      exact ih hl

theorem crOk_line (l : Bytes) (line : Nat) (bare : Bool) (fc : Nat)
    (hb : bare = l.contains bCR) (hf : bare = true → fc = (beforeCr l).length) :
    CrOk l line (if bare then some (line + fc) else none) := by
  cases hbb : bare
  · simp only [Bool.false_eq_true, ↓reduceIte, CrOk]
    rw [hbb] at hb
    simpa using hb.symm
  · simp only [↓reduceIte, CrOk]
    rw [hbb] at hb
    have hm : bCR ∈ l := by simpa using hb.symm
    have hfc := hf hbb
    refine ⟨by omega, ?_, fun _ => ?_⟩
    · rw [show line + fc - line = (beforeCr l).length by omega]
      have : l.take (beforeCr l).length = beforeCr l := by
        unfold beforeCr; exact take_length_takeWhile' _ _
      rw [this]
      exact beforeCr_not_mem l
    · rw [show line + fc - line = (beforeCr l).length by omega]
      exact beforeCr_at l hm

/-! ## The line that ends -/

/-- Where the line that ends is, and what the scanner kept of it and of the
lines before it. -/
structure CloseCtx (B : LB) (w : Bytes) (L : Nat) (s : MS) (lf : Nat) (ls : List Bytes)
    (l : Bytes) : Prop where
  hshape : Shape B
  hcap : B.maxSection < 3 * L
  hlfw : lf + 1 ≤ w.length
  hsplit : split (w.take lf) = some (ls, l ++ [bCR])
  hlfLF : w[lf]? = some bLF
  hline : s.line + l.length + 1 = lf
  hdirty : s.dirty = !(beforeCr (l ++ [bCR])).all fieldByte
  hbare : s.bare = l.contains bCR
  hfirstCr : s.bare = true → s.firstCr = (beforeCr l).length
  hls : LsOk B ls s
  hwords : started B ls = false → B.words = true → WS w s.line s ∧ s.wordsAt ≤ lf - 1
  hspaces : s.spaces ≤ 2
  hi5 : s.started = false → B.words = false → s.wordsAt = s.line
  hrows : 3 * s.rows.length + s.sect ≤ s.line
  hopen : Open B (w.take lf) s
  hwin : s.started = true → l ≠ [] → lf + 1 ≤ s.sect + B.maxSection + 1

theorem CloseCtx.shape_take {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) :
    w.take lf = joinLines ls ++ (l ++ [bCR]) ∧ (joinLines ls).length = s.line := by
  have hs := split_shape _ _ _ h.hsplit
  have hlen : (w.take lf).length = lf := by simp; have := h.hlfw; omega
  refine ⟨hs.1, ?_⟩
  have := congrArg List.length hs.1
  simp only [List.length_append, List.length_singleton] at this
  have := h.hline
  omega

theorem CloseCtx.at_line {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) (i : Nat) (hi : i < l.length) :
    w[s.line + i]? = l[i]? := by
  obtain ⟨ht, hj⟩ := h.shape_take
  have hlt : s.line + i < lf := by have := h.hline; omega
  have : (w.take lf)[s.line + i]? = w[s.line + i]? := by
    rw [List.getElem?_take, ite_t hlt]
  rw [← this, ht, List.getElem?_append_right (by omega), hj, Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem CloseCtx.range_line {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat}
    {ls : List Bytes} {l : Bytes} (h : CloseCtx B w L s lf ls l) :
    range w s.line (lf - 1) = l := by
  obtain ⟨ht, hj⟩ := h.shape_take
  have hl := h.hline
  unfold range
  have : w.take (lf - 1) = (w.take lf).take (lf - 1) := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [this, ht, List.take_append, List.take_of_length_le (by omega), hj,
    show lf - 1 - s.line = l.length by omega, List.take_left' rfl, List.drop_left' hj]

theorem CloseCtx.row_eq {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) :
    (⟨s.line % 4294967296, (lf - 1) % 4294967296, !s.dirty && !s.bare, s.bare⟩ : MRow) =
      rowM s.line l := by
  have hl := h.hline
  unfold rowM
  rw [show s.line + l.length = lf - 1 by omega, h.hdirty, h.hbare]
  by_cases hc : bCR ∈ l
  · have : l.all fieldByte = false := by
      rw [List.all_eq_false]
      exact ⟨bCR, hc, by rw [fieldByte_cr]; decide⟩
    simp [this, hc]
  · rw [beforeCr_cr l hc]
    simp [hc]

theorem CloseCtx.over_eq {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat}
    {ls : List Bytes} {l : Bytes} (h : CloseCtx B w L s lf ls l) (hne : l ≠ []) :
    Http1BridgeLinesModel.lineOver B s (if s.bare then s.firstCr else lf - 1 - s.line)
      (octet w s.line) = Http1BridgeLinesFacts.lineOver B ls l := by
  have hl := h.hline
  unfold Http1BridgeLinesModel.lineOver Http1BridgeLinesFacts.lineOver
  have hlen : (if s.bare then s.firstCr else lf - 1 - s.line) = clean l := by
    unfold clean
    by_cases hb : s.bare = true
    · rw [ite_t hb, h.hfirstCr hb]; rfl
    · rw [ite_f hb]
      have hc : bCR ∉ l := by
        have := h.hbare; rw [this] at hb; simpa using hb
      rw [show l.takeWhile (· != bCR) = beforeCr l from rfl, beforeCr_of_not_mem l hc]
      omega
  rw [hlen, h.hls.2.2.2.1]
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx := h.at_line 0 (by simp)
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hx
  rw [octet_some w _ x hx, ws_octet]
  simp [startsWs]

/-! ## The prefix that ends with the line's LF -/

theorem CloseCtx.take_len {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) : (w.take lf).length = lf := by
  have := h.hlfw; simp; omega

theorem CloseCtx.takeP {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) : w.take (lf + 1) = w.take lf ++ [bLF] :=
  take_succ_of w lf bLF h.hlfLF

theorem CloseCtx.splitP {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) : split (w.take (lf + 1)) = some (ls ++ [l], []) := by
  rw [h.takeP, split_snoc, h.hsplit, splitStep_crlf _ _ (by simp)]
  simp

theorem CloseCtx.verdictP {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) :
    verdictAt B (w.take (lf + 1)) = closeVerdict B ls l (lf + 1) := by
  rw [h.takeP, verdictAt_crlf B _ ls (l ++ [bCR]) h.hsplit (by simp), h.take_len]
  simp

theorem CloseCtx.firstP {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) (hn : NoDec B (w.take lf) (w.take lf).length) :
    first B (w.take (lf + 1)) = (closeVerdict B ls l (lf + 1)).map (fun v => (lf + 1, v)) := by
  rw [h.takeP, first_snoc_none B _ bLF ((first_none_iff B _).mpr hn), ← h.takeP, h.verdictP,
    h.take_len]

theorem CloseCtx.linesP {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) (v : Out) :
    linesAt B (w.take (lf + 1)) v =
      (match v with
        | .start _ => (none, [])
        | .done _ | .doneOver _ => if started B ls then placed B ls else placed B (ls ++ [l])
        | _ => if started B ls && Http1BridgeLinesFacts.lineOver B ls l then placed B ls
          else placed B (ls ++ [l])) := by
  unfold linesAt
  rw [h.splitP]
  cases v <;> simp <;> split <;> simp_all

theorem first_w (B : LB) (w : Bytes) (n k : Nat) (v : Out) (h : first B (w.take n) = some (k, v)) :
    first B w = some (k, v) :=
  first_take B w n k v h

/-- The scanner after the line ends, on the octets up to its LF. -/
theorem abs_after (B : LB) (w : Bytes) (lf : Nat) (ls' : List Bytes) (s' : MS)
    (hsP : split (w.take (lf + 1)) = some (ls', [])) (hlen : (w.take (lf + 1)).length = lf + 1)
    (hpos : s'.pos = lf + 1) (hline : s'.line = lf + 1) (hph : s'.phase = .plain)
    (hd : s'.dirty = false) (hb : s'.bare = false) (hls : LsOk B ls' s')
    (hw : started B ls' = false → B.words = true →
      s'.wordsAt = lf + 1 ∧ s'.spaces = 0) :
    Abs B (w.take (lf + 1)) s' := by
  rw [abs_iff]
  refine ⟨ls', [], hsP, by rw [hpos, hlen], by rw [hline, hlen]; rfl, ?_, hls, ?_⟩
  · unfold PhaseOk; rw [hph]; exact ⟨rfl, hd, hb⟩
  · intro hst hwd
    obtain ⟨h1, h2⟩ := hw hst hwd
    have hsl : startLength s' = 0 := by unfold startLength; rw [hph, hpos, hline]; simp
    simp only [hline, h1, h2, hsl]
    simp [range, sps]

theorem off_beyond (ls : List Bytes) (i : Nat) (h : ls.length ≤ i) : off ls i = off ls ls.length := by
  unfold off; rw [List.take_of_length_le h, List.take_of_length_le (le_refl _)]

/-- The start-line's row stays when a field line ends. -/
theorem startRow_snoc (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = true) :
    (if B.startLine && started B (ls ++ [l]) then
      rowM (off (ls ++ [l]) (skipped B (ls ++ [l]))) ((ls ++ [l]).getD (skipped B (ls ++ [l])) [])
      else MRow.empty) =
    (if B.startLine && started B ls then
      rowM (off ls (skipped B ls)) (ls.getD (skipped B ls) []) else MRow.empty) := by
  have hp := placed_snoc B ls l h
  unfold placed at hp
  simp only [Prod.mk.injEq] at hp
  have h1 := hp.1
  cases hb : B.startLine
  · rfl
  · simp only [hb, Bool.true_and] at h1 ⊢
    rw [started_snoc B ls l h, h] at h1 ⊢
    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    rw [h1.1, h1.2]

theorem lsOk_snoc (B : LB) (ls : List Bytes) (l : Bytes) (s s' : MS) (h : started B ls = true)
    (hls : LsOk B ls s) (he : s'.empties = s.empties) (hst : s'.started = s.started)
    (hsec : s'.sect = s.sect) (hpr : s'.proper = (s.proper || (!l.contains bCR && !startsWs l)))
    (hstart : s'.start = s.start) (hrows : s'.rows = s.rows ++ [rowM (off ls ls.length) l]) :
    LsOk B (ls ++ [l]) s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hls
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he, h1, skipped_snoc_of_started B ls l h]
  · rw [hst, h2, started_snoc B ls l h, h]
  · rw [hsec, h3, sec_snoc B ls l h]
  · rw [hpr, h4, proper_snoc B ls l h]
  · rw [hstart, h5, startRow_snoc B ls l h]
  · rw [hrows, h6, placed_snoc B ls l h]
    simp

theorem CloseCtx.off_ls {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) : off ls ls.length = s.line := by
  have := split_length _ _ _ h.hsplit
  rw [h.take_len] at this
  have := h.hline
  simp at *; omega

theorem CloseCtx.off_P {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) :
    off (ls ++ [l]) (ls ++ [l]).length = lf + 1 := by
  have := split_length _ _ _ h.splitP
  have hl : (w.take (lf + 1)).length = lf + 1 := by have := h.hlfw; simp; omega
  rw [hl] at this
  simp at this ⊢; omega

theorem CloseCtx.noDec_of_started {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat}
    {ls : List Bytes} {l : Bytes} (h : CloseCtx B w L s lf ls l) (hs : s.started = true) :
    NoDec B (w.take lf) (w.take lf).length := by
  rcases h.hopen with hn | ⟨h1, _⟩
  · exact hn
  · rw [hs] at h1; cases h1

/-- Pending after the line, when the verdict at its LF is what `v` says. -/
theorem CloseCtx.pending {B : LB} {w : Bytes} {L : Nat} {s : MS} {lf : Nat} {ls : List Bytes}
    {l : Bytes} (h : CloseCtx B w L s lf ls l) (s' : MS)
    (hn : NoDec B (w.take lf) (w.take lf).length)
    (hv : closeVerdict B ls l (lf + 1) = none ∨
      (closeVerdict B ls l (lf + 1) = some .tooLarge ∧ (s'.started = true ∨ B.whole = true) ∧
        s'.sect + B.maxSection + 1 ≤ lf + 1)) :
    Pending B (w.take (lf + 1)) s' := by
  have hf := h.firstP hn
  have hl : (w.take (lf + 1)).length = lf + 1 := by have := h.hlfw; simp; omega
  rcases hv with hv | ⟨hv, h1, h2⟩
  · rw [hv] at hf
    left; rw [hl]; have := noDec_of_first B _ hf; rwa [hl] at this
  · rw [hv] at hf
    right; right
    exact ⟨h1, by rw [hl]; exact h2, by rw [hf, hl]; rfl⟩

theorem proper_not_started (B : LB) (ls : List Bytes) (h : started B ls = false) :
    proper B ls = false := by
  obtain ⟨hb, hs, _, _⟩ := not_started_shape B ls h
  unfold proper fieldLines
  simp [hb, hs]

theorem sec_not_started (B : LB) (ls : List Bytes) (h : started B ls = false) :
    sec B ls = off ls ls.length := by
  obtain ⟨hb, hs, _, _⟩ := not_started_shape B ls h
  unfold sec fieldStart
  rw [hs, hb]
  split
  · rfl
  · exact off_beyond ls _ (by omega)

/-- The scanner after a field line. -/
def fieldState (s : MS) (lf : Nat) (pr : Bool) (r : MRow) : MS :=
  { s with pos := lf + 1, line := lf + 1, phase := .plain, dirty := false, bare := false,
           proper := pr, rows := s.rows ++ [r] }

theorem ite_proper (x : MS) (c : Bool) :
    (if c = true then { x with proper := true } else x) = { x with proper := x.proper || c } := by
  cases c <;> simp

/-- The start-line ends: its row, and where the field section starts. -/
theorem start_lines (B : LB) (ls : List Bytes) (l : Bytes) (h : started B ls = false)
    (hl : ¬ (l = [] ∧ ls.length < B.empties)) :
    started B (ls ++ [l]) = true ∧ skipped B (ls ++ [l]) = ls.length ∧ proper B (ls ++ [l]) = false ∧
      (placed B (ls ++ [l])).2 = [] ∧
      (if B.startLine && started B (ls ++ [l]) then
        rowM (off (ls ++ [l]) (skipped B (ls ++ [l]))) ((ls ++ [l]).getD (skipped B (ls ++ [l])) [])
        else MRow.empty) = rowM (off ls ls.length) l ∧
      sec B (ls ++ [l]) = (if B.whole then off ls ls.length else off (ls ++ [l]) (ls ++ [l]).length) := by
  obtain ⟨hsk, hst, hfl⟩ := start_snoc B ls l h hl
  obtain ⟨hb, _, _, _⟩ := not_started_shape B ls h
  refine ⟨hst, hsk, ?_, ?_, ?_, ?_⟩
  · unfold proper; rw [hfl]; rfl
  · unfold placed; rw [hfl]; rfl
  · rw [hb, hst, hsk]
    simp [off_snoc ls l _ (le_refl _)]
  · unfold sec fieldStart
    rw [hb, hsk]
    cases hw : B.whole
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      simp
    · simp [off_snoc ls l _ (le_refl _)]

/-! ## What `words` leaves as it was -/

section
variable (w : Bytes) (u : Nat) (x : MS)
@[simp] theorem words_pos : (words w u x).pos = x.pos := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_line : (words w u x).line = x.line := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_phase : (words w u x).phase = x.phase := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_dirty : (words w u x).dirty = x.dirty := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_bare : (words w u x).bare = x.bare := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_firstCr : (words w u x).firstCr = x.firstCr := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_empties : (words w u x).empties = x.empties := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_started : (words w u x).started = x.started := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_sect : (words w u x).sect = x.sect := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_proper : (words w u x).proper = x.proper := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_start : (words w u x).start = x.start := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
@[simp] theorem words_rows : (words w u x).rows = x.rows := by
  obtain ⟨_, _, _, _, h⟩ := words_fields w u x; rw [h]
end

theorem words_spaces_le (w : Bytes) (u : Nat) : ∀ x : MS, x.spaces ≤ 2 → (words w u x).spaces ≤ 2 := by
  intro x
  generalize hn : u - x.wordsAt = n
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro hx
    rw [words]
    by_cases hc : x.spaces < 2 ∧ x.wordsAt < u
    · rw [ite_t hc]
      simp only []
      split
      · exact ih _ (by dsimp only; omega) _ rfl (by dsimp only; omega)
      · exact hx
    · rw [ite_f hc]; exact hx

theorem linesAt_start_of_some (B : LB) (p : Bytes) (f : Flaw) (x : List Bytes × Bytes)
    (h : split p = some x) : linesAt B p (.start f) = (none, []) := by
  unfold linesAt; rw [h]

/-- `close`: the line ends. It settles the section as the reference does, or
the scan goes on after the line's LF. -/
theorem close_ref (B : LB) (w : Bytes) (L : Nat) (s : MS) (lf : Nat) (ls : List Bytes) (l : Bytes)
    (h : CloseCtx B w L s lf ls l) (hv : Inv0 B w s)
    (hbv : s.phase = .bare → (w.take s.pos).getLast? = some bCR → s.line + s.firstCr + 1 < s.pos)
    (hlen : length s = if s.bare = true then s.firstCr else lf - 1 - s.line) :
    ((close B w L s lf).1 = .more ∧ Inv B w (close B w L s lf).2 ∧
        (close B w L s lf).2.pos = lf + 1 ∧ (close B w L s lf).2.phase = .plain) ∨
      (Final B w (close B w L s lf) ∧ (close B w L s lf).1 ≠ .bareLF ∧
        ((close B w L s lf).2.pos = s.pos ∨ (close B w L s lf).2.pos = lf + 1)) := by
  have hrow := h.row_eq
  have hline := h.hline
  have hemp : (lf - 1 == s.line) = decide (l = []) := by
    by_cases hl : l = []
    · subst hl; simp at hline ⊢; omega
    · have : l.length ≠ 0 := by simpa using hl
      simp [hl]; omega
  have hls := h.hls
  obtain ⟨hE, hST, hSEC, hPR, hSTART, hROWS⟩ := hls
  have hlenP : (w.take (lf + 1)).length = lf + 1 := by have := h.hlfw; simp; omega
  have hlfw := h.hlfw
  have hoffP := h.off_P
  have hoffls := h.off_ls
  have hP := h.hshape.1
  unfold close
  simp only [hrow, hemp]
  by_cases hA : s.started = true ∧ l ≠ [] ∧ Http1BridgeLinesFacts.lineOver B ls l = true
  · -- a field line over its limit
    obtain ⟨hs, hne, hov⟩ := hA
    have hc : (s.started && !decide (l = []) &&
        Http1BridgeLinesModel.lineOver B s (if s.bare = true then s.firstCr else lf - 1 - s.line)
          (octet w s.line)) = true := by
      rw [h.over_eq hne]; simp [hs, hne, hov]
    rw [ite_t hc]
    right
    have hf := h.firstP (h.noDec_of_started hs)
    have hcv : closeVerdict B ls l (lf + 1) = some .tooLarge := by
      unfold closeVerdict; rw [← hST, hs]; simp [hne, hov]
    rw [hcv] at hf
    refine ⟨⟨by simp, ?_, by simp, fun n hn => by simp at hn, fun _ _ =>
      ⟨hv, fun hb hlc => Or.inl (hbv hb hlc), fun ho => by simp at ho, fun _ => Or.inr ?_⟩⟩,
      by simp, Or.inl rfl⟩
    · rw [refRows_of_first B w _ _ (first_w B w _ _ _ (by simpa using hf)), found_eq B ls _ s h.hls,
        h.linesP]
      simp [← hST, hs, hov]
    · rw [hlen]
      simp only [Bool.and_eq_true] at hc
      exact hc.2
  · have hc : ¬ (s.started && !decide (l = []) &&
        Http1BridgeLinesModel.lineOver B s (if s.bare = true then s.firstCr else lf - 1 - s.line)
          (octet w s.line)) = true := by
      intro hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      exact hA ⟨hc.1.1, hc.1.2, by rw [← h.over_eq hc.1.2]; exact hc.2⟩
    rw [ite_f hc]
    by_cases hs : s.started = true
    · -- after the start-line
      have hns : ¬ (!s.started) = true := by simp [hs]
      rw [ite_f hns]
      have hn := h.noDec_of_started hs
      have hstl : started B ls = true := by rw [← hST]; exact hs
      by_cases hl : l = []
      · -- the empty line: the section ends
        subst hl
        simp only [decide_true, ↓reduceIte]
        right
        have hf := h.firstP hn
        have hline' : s.line = lf - 1 := by simp at hline; omega
        have hcv : closeVerdict B ls [] (lf + 1) =
            some (if !B.whole && decide ((if B.countsEnd then lf + 1 else lf + 1 - 2) - sec B ls >
              B.maxSection) then .doneOver (lf + 1) else .done (lf + 1)) := by
          unfold closeVerdict; rw [hstl]; simp
        rw [hcv] at hf
        have hres : ∀ (v : Out) (s0 : MS), (v = .done (lf + 1) ∨ v = .doneOver (lf + 1)) →
            s0.pos = lf + 1 → LsOk B ls s0 →
            s0.line = s0.pos ∧ s0.phase = .plain ∧ s0.dirty = false ∧ s0.bare = false →
            closeVerdict B ls [] (lf + 1) = some v →
            Final B w (v, s0) ∧ v ≠ .bareLF ∧ (s0.pos = s.pos ∨ s0.pos = lf + 1) := by
          intro v s0 hv hp hl0 hst0 hcv'
          have hf' := h.firstP hn
          rw [hcv'] at hf'
          refine ⟨⟨by rcases hv with rfl | rfl <;> simp, ?_, ?_, fun _ _ => hst0,
            fun _ ho => absurd ho (by rcases hv with rfl | rfl <;> simp)⟩,
            by rcases hv with rfl | rfl <;> simp, Or.inr hp⟩
          · rw [refRows_of_first B w _ _ (first_w B w _ _ _ (by simpa using hf')),
              found_eq B ls _ s0 hl0, h.linesP]
            rcases hv with rfl | rfl <;> simp [hstl]
          · intro n hn'
            show s0.pos = n
            rw [hp]
            rcases hv with rfl | rfl <;> simp at hn' <;> omega
        have hl0 : ∀ s0 : MS, s0.empties = s.empties → s0.started = s.started →
            s0.sect = s.sect → s0.proper = s.proper → s0.start = s.start → s0.rows = s.rows →
            LsOk B ls s0 := by
          intro s0 h1 h2 h3 h4 h5 h6
          exact ⟨by rw [h1, hE], by rw [h2, hST], by rw [h3, hSEC], by rw [h4, hPR],
            by rw [h5, hSTART], by rw [h6, hROWS]⟩
        by_cases hw : B.whole = true
        · rw [ite_t hw]
          exact hres _ _ (Or.inl rfl) rfl (hl0 _ rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl⟩
            (by rw [hcv]; simp [hw])
        · rw [ite_f hw]
          have hwf : B.whole = false := by simpa using hw
          have hsz : (if B.countsEnd = true then lf + 1 else s.line) - s.sect =
              (if B.countsEnd then lf + 1 else lf + 1 - 2) - sec B ls := by
            rw [hSEC, hline']; split <;> omega
          rw [hsz]
          by_cases hov : (if B.countsEnd then lf + 1 else lf + 1 - 2) - sec B ls > B.maxSection
          · rw [ite_t hov]
            have hb : (!B.whole && decide ((if B.countsEnd then lf + 1 else lf + 1 - 2) - sec B ls >
                B.maxSection)) = true := by
              simpa [hwf] using hov
            exact hres _ _ (Or.inr rfl) rfl (hl0 _ rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl⟩
              (by rw [hcv, ite_t hb])
          · rw [ite_f hov]
            have hb : ¬ (!B.whole && decide ((if B.countsEnd then lf + 1 else lf + 1 - 2) - sec B ls >
                B.maxSection)) = true := by
              simpa [hwf] using hov
            exact hres _ _ (Or.inl rfl) rfl (hl0 _ rfl rfl rfl rfl rfl rfl) ⟨rfl, rfl, rfl, rfl⟩
              (by rw [hcv, ite_f hb])
      · -- a field line
        have hl' : ¬ decide (l = []) = true := by simpa using hl
        rw [ite_f hl']
        have hov : Http1BridgeLinesFacts.lineOver B ls l = false := by
          cases hh : Http1BridgeLinesFacts.lineOver B ls l
          · rfl
          · exact absurd ⟨hs, hl, hh⟩ hA
        have hlen1 : 1 ≤ l.length := by
          cases l with
          | nil => exact absurd rfl hl
          | cons _ _ => simp
        have hwin := h.hwin hs hl
        have hrowsc := h.hrows
        have hcap := h.hcap
        have hpc : (!s.bare && octet w s.line != 32 && octet w s.line != 9) =
            (!l.contains bCR && !startsWs l) := by
          obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hl
          have hx := h.at_line 0 (by simp)
          simp only [Nat.add_zero, List.getElem?_cons_zero] at hx
          rw [octet_some w _ x hx, Bool.and_assoc, ws_octet, h.hbare]
          simp [startsWs]
        have hncap : ¬ s.rows.length ≥ L := by
          intro hc'
          omega
        have key : ∀ pr : Bool, pr = (s.proper || (!l.contains bCR && !startsWs l)) →
            Inv B w (fieldState s lf pr (rowM s.line l)) := by
          intro pr hpr
          unfold fieldState
          refine ⟨⟨by simp; omega, ?_, ?_, h.hspaces, fun h' => by simp [hs] at h', ?_,
            lastOk_of B _ ls l h.splitP (fun _ _ => hov)⟩, fun h' => by simp at h'⟩
          · apply abs_after B w lf (ls ++ [l]) _ h.splitP hlenP rfl rfl rfl rfl rfl
            · exact lsOk_snoc B ls l s _ hstl h.hls rfl rfl rfl hpr rfl (by rw [hoffls])
            · intro hst'; rw [started_snoc B ls l hstl] at hst'; cases hst'
          · apply h.pending _ hn
            by_cases hz : size B (ls ++ [l]) [] > B.maxSection
            · right
              refine ⟨by unfold closeVerdict; simp [hstl, hl, hov, hz], Or.inl hs, ?_⟩
              show s.sect + B.maxSection + 1 ≤ lf + 1
              unfold size at hz
              rw [hoffP, sec_snoc B ls l hstl, ← hSEC] at hz
              simp at hz; omega
            · left
              unfold closeVerdict; simp [hstl, hl, hov, hz]
          · show 3 * (s.rows ++ [rowM s.line l]).length + s.sect ≤ lf + 1
            simp only [List.length_append, List.length_singleton]
            omega
        by_cases hcnd : (!s.bare && octet w s.line != 32 && octet w s.line != 9) = true
        · have hX : (!l.contains bCR && !startsWs l) = true := by rw [← hpc]; exact hcnd
          simp only [hcnd, hncap, ↓reduceIte]
          left
          refine ⟨by simp, ?_, by simp, by simp⟩
          exact key true (by rw [hX]; simp)
        · have hX : (!l.contains bCR && !startsWs l) = false := by rw [← hpc]; simpa using hcnd
          simp only [hcnd, hncap, ↓reduceIte, Bool.false_eq_true]
          left
          refine ⟨by simp, ?_, by simp, by simp⟩
          exact key s.proper (by rw [hX]; simp)
    · -- the start-line, or an empty line before it
      have hs' : s.started = false := by simpa using hs
      have hns : (!s.started) = true := by simp [hs']
      rw [ite_t hns]
      have hstl : started B ls = false := by rw [← hST]; exact hs'
      obtain ⟨hsl, hskls, hlemp, hallemp⟩ := not_started_shape B ls hstl
      have hrows0 : s.rows = [] := by rw [hROWS, placed_not_started B ls hstl]; rfl
      have hprop0 : s.proper = false := by rw [hPR]; exact proper_not_started B ls hstl
      have hsect0 : s.sect = s.line := by rw [hSEC, sec_not_started B ls hstl, hoffls]
      have htakeP : w.take (lf + 1) = w.take lf ++ [bLF] := h.takeP
      by_cases hk : l = [] ∧ s.empties < B.empties
      · -- an empty line ignored
        have hk' : (decide (l = []) && decide (s.empties < B.empties)) = true := by simp [hk]
        rw [ite_t hk']
        left
        obtain ⟨rfl, hlt⟩ := hk
        have hlt' : ls.length < B.empties := by rw [hE, hskls] at hlt; exact hlt
        obtain ⟨hsk1, hst1⟩ := skip_snoc B ls hstl hlt'
        refine ⟨rfl, ⟨⟨by simp; omega, ?_, ?_, h.hspaces, fun _ _ => rfl, ?_,
          lastOk_of B _ ls [] h.splitP (fun _ h' => absurd rfl h')⟩,
          fun h' => by simp at h'⟩, rfl, rfl⟩
        · apply abs_after B w lf (ls ++ [[]]) _ h.splitP hlenP rfl rfl rfl rfl rfl
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · show s.empties + 1 = _
              rw [hsk1, hE, hskls]
            · show s.started = _
              rw [hst1, hs']
            · show lf + 1 = _
              rw [sec_not_started B _ hst1, hoffP]
            · show s.proper = _
              rw [proper_not_started B _ hst1, hprop0]
            · show s.start = _
              rw [hSTART, hst1, hstl]
              simp
            · show s.rows = _
              rw [placed_not_started B _ hst1, hrows0]; rfl
          · intro _ hwd
            obtain ⟨⟨hl1, hsp1, _, _⟩, hwa⟩ := h.hwords hstl hwd
            simp only [List.length_nil] at hline
            have hwl : s.wordsAt = s.line := by omega
            refine ⟨rfl, ?_⟩
            show s.spaces = 0
            rw [hsp1, hwl]
            simp [range, sps]
        · rcases h.hopen with hn | ⟨h1, h2, k, f, hf⟩
          · apply h.pending _ hn
            left
            unfold closeVerdict
            rw [hstl, hst1]
            simp
          · right; left
            refine ⟨hs', h2, k, f, ?_⟩
            rw [htakeP]
            exact first_append B _ [bLF] _ hf
        · show 3 * s.rows.length + (lf + 1) ≤ lf + 1
          rw [hrows0]; simp
      · -- the start-line
        have hk' : ¬ (decide (l = []) && decide (s.empties < B.empties)) = true := by simpa using hk
        rw [ite_f hk']
        have hkk : ¬ (l = [] ∧ ls.length < B.empties) := by rw [hE, hskls] at hk; exact hk
        obtain ⟨hst2, hsk2, hpr2, hpl2, hrow2, hsec2⟩ := start_lines B ls l hstl hkk
        have hprof := h.hshape.1
        by_cases hwd : B.words = true
        · have hwh : B.whole = false := by
            rcases hprof with ⟨_, _, hw⟩ | ⟨_, hw', _⟩ | hb
            · exact hw
            · rw [hwd] at hw'; cases hw'
            · rw [hsl] at hb; cases hb
          obtain ⟨hws, hwu⟩ := h.hwords hstl hwd
          simp only [hwd, ↓reduceIte]
          rw [words_flaw B w (lf - 1) s.line (by omega) _ ?_ ?_ _ ?_]
          rotate_left
          · exact hws
          · exact hwu
          · rw [h.range_line]
            exact crOk_line l s.line s.bare s.firstCr h.hbare h.hfirstCr
          rw [h.range_line]
          cases hfl : flaw B l with
          | some f =>
            right
            refine ⟨⟨by simp, ?_, fun n hn' => by simp at hn',
              fun n hn' => by simp at hn', fun _ ho => by simp at ho⟩, by simp, Or.inr (by simp)⟩
            rcases h.hopen with hn | ⟨_, _, k, g, hg⟩
            · have hf := h.firstP hn
              have hcv : closeVerdict B ls l (lf + 1) = some (.start f) := by
                unfold closeVerdict; rw [hstl, hst2]; simp [hwd, hfl]
              rw [hcv] at hf
              rw [refRows_of_first B w _ _ (first_w B w _ _ _ (by simpa using hf)), h.linesP]
              simp [foundOf, hs', hrows0]
            · have hflaw := first_start_flaw B (w.take lf) ls (l ++ [bCR]) k g h.hsplit hstl hg
              rw [open_snoc_cr, hfl] at hflaw
              cases hflaw
              have hk := ((first_some_iff B _ k _).mp hg).2.1
              rw [h.take_len] at hk
              have hsk : ∃ x, split (w.take k) = some x := by
                have hpre : w.take lf = w.take k ++ (w.take lf).drop k := by
                  have := List.take_append_drop (i := k) (l := w.take lf)
                  rw [List.take_take, Nat.min_eq_left hk] at this
                  exact this.symm
                have hs0 := h.hsplit
                rw [hpre] at hs0
                obtain ⟨a, b, hab⟩ := split_some_of_append _ _ _ _ hs0
                exact ⟨_, hab⟩
              obtain ⟨x, hx⟩ := hsk
              rw [refRows_of_first B w _ _ (first_w B w _ _ _ hg), linesAt_start_of_some B _ _ _ hx]
              simp [foundOf, hs', hrows0]
          | none =>
            left
            simp only [hwh, Bool.false_eq_true, ↓reduceIte, words_pos, words_line, words_phase,
              words_dirty, words_bare, words_empties, words_proper, words_rows, words_firstCr]
            refine ⟨by simp, ⟨⟨by simp; omega, ?_, ?_, ?_, fun h' => by simp at h', ?_,
              lastOk_of B _ ls l h.splitP (fun h' => by rw [hstl] at h'; cases h')⟩,
              fun h' => by simp at h'⟩, by simp, by simp⟩
            · apply abs_after B w lf (ls ++ [l]) _ h.splitP hlenP rfl rfl rfl rfl rfl
              · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
                · show s.empties = _; rw [hsk2, hE, hskls]
                · show true = _; rw [hst2]
                · show lf + 1 = _
                  rw [hsec2, hwh, hoffP]; rfl
                · show s.proper = _; rw [hpr2, hprop0]
                · show rowM s.line l = _; rw [hrow2, hoffls]
                · show s.rows = _; rw [hpl2, hrows0]; rfl
              · intro h'; rw [hst2] at h'; cases h'
            · rcases h.hopen with hn | ⟨_, _, k, g, hg⟩
              · apply h.pending _ hn
                left
                unfold closeVerdict; rw [hstl, hst2]; simp [hwd, hfl]
              · have hflaw := first_start_flaw B (w.take lf) ls (l ++ [bCR]) k g h.hsplit hstl hg
                rw [open_snoc_cr, hfl] at hflaw
                cases hflaw
            · exact words_spaces_le w (lf - 1) _ h.hspaces
            · show 3 * s.rows.length + (lf + 1) ≤ lf + 1
              rw [hrows0]; simp
        · have hwdf : B.words = false := by simpa using hwd
          have hwh : B.whole = true := by
            rcases hprof with ⟨_, hw', _⟩ | ⟨_, _, hw⟩ | hb
            · rw [hwdf] at hw'; cases hw'
            · exact hw
            · rw [hsl] at hb; cases hb
          simp only [hwdf, hwh, Bool.false_eq_true, ↓reduceIte]
          have hn : NoDec B (w.take lf) (w.take lf).length := by
            rcases h.hopen with hn | ⟨_, h2, _⟩
            · exact hn
            · rw [hwdf] at h2; cases h2
          left
          refine ⟨by simp, ⟨⟨by simp; omega, ?_, ?_, h.hspaces, fun h' => by simp at h', ?_,
            lastOk_of B _ ls l h.splitP (fun h' => by rw [hstl] at h'; cases h')⟩,
            fun h' => by simp at h'⟩, by simp, by simp⟩
          · apply abs_after B w lf (ls ++ [l]) _ h.splitP hlenP rfl rfl rfl rfl rfl
            · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · show s.empties = _; rw [hsk2, hE, hskls]
              · show true = _; rw [hst2]
              · show s.sect = _; rw [hsec2, hwh, hsect0, hoffls]; rfl
              · show s.proper = _; rw [hpr2, hprop0]
              · show rowM s.line l = _; rw [hrow2, hoffls]
              · show s.rows = _; rw [hpl2, hrows0]; rfl
            · intro h'; rw [hst2] at h'; cases h'
          · apply h.pending _ hn
            have hsz : size B (ls ++ [l]) [] = lf + 1 - s.line := by
              unfold size; rw [hoffP, hsec2, hwh, hoffls]; simp
            by_cases hz : size B (ls ++ [l]) [] > B.maxSection
            · right
              refine ⟨by unfold closeVerdict; simp [hstl, hst2, hwdf, hz], Or.inl rfl, ?_⟩
              show s.sect + B.maxSection + 1 ≤ lf + 1
              rw [hsz] at hz; omega
            · left
              unfold closeVerdict; simp [hstl, hst2, hwdf, hz]
          · show 3 * s.rows.length + s.sect ≤ lf + 1
            rw [hrows0, hsect0]; simp; omega

end Http1BridgeLinesModel
