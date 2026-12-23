import Http1BridgeLinesStep
import Http1BridgeLinesRefScan
import Http1BridgeDecoder

/-! # Bridge: `lines.rs`, the translated scanner finds the reference's lines

`Decoder::scan` in `decoder.rs` keeps one `Scanner` and calls `Scanner::scan`
on a slice that grows: the segment itself when nothing is buffered, then the
buffer it copies each new segment into after the octets it holds. Each call
rescans from the saved state. For the translated `Scanner::new` followed by
`Scanner::scan` on slices each extending the one before, every call before
the first slice on which `ref` of `Http1BridgeLinesFacts` settles the section
answers `More`, and that call answers `ref`'s verdict, with `ref`'s
start-line row and field-line rows in the scanner and its row table, and
the octets taken up to where the section ends (`scans_ref`). One call is
`scan_step`; it is `scan_spec` (the translation computes the model) composed
with `scan_ref` (the model computes the reference).

The bounds are any the decoder's sections can have (`Shape`, which every set
`fn bounds` gives meets: `bounds_shape`), with a row table that holds the
field lines of a section within its limit (`max_section < 3 * LINES`, which
`fn fits` checks). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1BridgeLinesFacts Http1BridgeLinesModel
open Http1Bridge (sb)

namespace Http1BridgeLines

set_option autoImplicit false

/-! ## The bounds the decoder gives -/

/-- Every set of bounds `decoder.rs` `fn bounds` gives (a request head, a
response head, a trailer section) has the decoder's shape, with the start-line
flag `Decoder` creates its scanner with (`Scanner::new(head)`). -/
theorem bounds_shape (limits : http1.head.Limits) (server head : Bool) (bd : http1.lines.Bounds)
    (h : http1.decoder.bounds limits server head = ok bd) : Shape (lbOf head bd) := by
  obtain ⟨r, hr, -⟩ := Http1BridgeDecoder.max_response_spec limits
  rw [Http1DecoderBody.bounds_eq] at h
  cases head <;> cases server <;> simp [hr] at h <;> subst h <;>
    simp [Shape, LB.Profile, lbOf]

/-- The row table of a decoder whose sizes `fn fits` accepts holds the field
lines of every section of its side within its limit. -/
theorem bounds_capacity (limits : http1.head.Limits) (server head : Bool) (bd : http1.lines.Bounds)
    (HEAD LINES : Nat) (hfits : Http1BridgeDecoder.Fits limits server HEAD LINES)
    (h : http1.decoder.bounds limits server head = ok bd) :
    (lbOf head bd).maxSection < 3 * LINES := by
  obtain ⟨h0, hn, _, h3, h1, h2, _⟩ := hfits
  obtain ⟨r, hr, hrv⟩ := Http1BridgeDecoder.max_response_spec limits
  have hU : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hr' : server = false → r.val = Http1BridgeDecoder.respLimit limits := fun hs => hrv (by
    subst hs
    simp only [Http1BridgeDecoder.respNeed, Bool.false_eq_true, ↓reduceIte] at hn
    unfold Http1BridgeDecoder.respLimit
    omega)
  rw [Http1DecoderBody.bounds_eq] at h
  cases head <;> cases server <;> simp [hr] at h <;> subst h <;>
    simp [lbOf, Http1BridgeDecoder.headLimit, Http1BridgeDecoder.respNeed] at h1 hn hr' ⊢ <;>
    omega

/-! ## Octets that grow -/

theorem octet_prefix (q w : Bytes) (h : q <+: w) (i : Nat) (hi : i < q.length) :
    octet w i = octet q i := by
  unfold octet
  obtain ⟨u, rfl⟩ := h
  rw [List.getElem?_append_left hi]

/-- `WF` stays when the octets grow. -/
theorem wf_extend (q w : Bytes) (L : Nat) (s : MS) (hwf : WF q L s) (hq : q <+: w)
    (hw : w.length < Usize.max) : WF w L s := by
  obtain ⟨_, hpos, hlp, hsl, hcr, hbr, hpc, hsp, hns, hrl⟩ := hwf
  have hql := hq.length_le
  have hsl' : startLength s ≤ s.pos - s.line := startLength_le s
  refine ⟨hw, by omega, hlp, hsl, fun h => ?_, hbr, hpc, hsp, fun h => ?_, hrl⟩
  · obtain ⟨h1, h2⟩ := hcr h
    exact ⟨h1, by rw [octet_prefix q w hq _ (by omega)]; exact h2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hns h
    refine ⟨h1, h2, fun h' => ?_, fun h' => ?_⟩
    · obtain ⟨k1, k2, k3⟩ := h3 h'
      exact ⟨k1, k2, by rw [octet_prefix q w hq _ (by omega)]; exact k3⟩
    · obtain ⟨k1, k2, k3⟩ := h4 h'
      exact ⟨k1, k2, by rw [octet_prefix q w hq _ (by omega)]; exact k3⟩

theorem outOf_more (f : http1.lines.Found) : outOf f = .more ↔ f = .More := by
  cases f <;> simp [outOf]

/-! ## One call -/

/-- The translated scanner after the octets `q`: it stands for a model state
that is ready for more octets after `q`. -/
def Tracks {L : Usize} (B : LB) (q : Bytes) (st : http1.lines.Scanner)
    (rows : Array http1.lines.Row L) : Prop :=
  ∃ s, Rel st rows s ∧ WF q L.val s ∧ Ready B q s

/-- `Scanner::new` is ready for the section's first octets. -/
theorem new_tracks {L : Usize} (rows : Array http1.lines.Row L) (startLine : Bool)
    (bd : http1.lines.Bounds) :
    ∃ st, http1.lines.Scanner.new startLine = ok st ∧ Tracks (lbOf startLine bd) [] st rows := by
  obtain ⟨st, hst, hrel⟩ := new_rel rows startLine
  refine ⟨st, hst, MS.new startLine, hrel, new_wf [] L.val startLine (by have := max_ge; simp; omega), ?_⟩
  exact ready_new (lbOf startLine bd)

/-! ## Once started, the model stays started -/

theorem words_started (w : Bytes) (upto : Nat) (s : MS) :
    (words w upto s).started = s.started := by
  induction s using words.induct w upto with
  | case1 s h i hi ih =>
    have hi' : s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) < upto := hi
    rw [words]
    simp only [h.1, h.2, and_self, ↓reduceIte, hi']
    exact ih
  | case2 s h i hi =>
    have hi' : ¬ s.wordsAt + lead (· != bSP) (range w s.wordsAt upto) < upto := hi
    rw [words]
    simp only [h.1, h.2, and_self, ↓reduceIte, hi']
  | case3 s h =>
    rw [words]
    simp only [h, ↓reduceIte]

theorem stop_started (w : Bytes) (s : MS) (e : Nat) : (stop w s e).2.started = s.started := by
  unfold stop; dsimp only; split_ifs <;> rfl

theorem close_started (B : LB) (w : Bytes) (lines : Nat) (s : MS) (lf : Nat)
    (h : s.started = true) : (close B w lines s lf).2.started = true := by
  unfold close
  simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
  split_ifs <;> simp [h]

theorem advance_started (B : LB) (w : Bytes) (lines : Nat) (s : MS) (e : Nat)
    (h : s.started = true) : (advance B w lines s e).2.started = true := by
  unfold advance
  dsimp only
  split <;> (try split_ifs) <;>
    first
    | exact h
    | exact close_started B w lines _ _ h
    | (rw [stop_started]; exact h)

theorem judge_started (B : LB) (w : Bytes) (s : MS) (e : Nat) (h : s.started = true) :
    (judge B w s e).2.started = true := by
  unfold judge
  simp only [h, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> exact h

theorem loop_started (B : LB) (w : Bytes) (lines : Nat) :
    ∀ (fuel : Nat) (s : MS), s.started = true →
      (Http1BridgeLinesModel.loop B w lines fuel s).2.started = true
  | 0, s, h => h
  | fuel + 1, s, h => by
    unfold Http1BridgeLinesModel.loop
    dsimp only
    split_ifs
    · exact judge_started B w s _ h
    · have ha := advance_started B w lines s (window B w s) h
      revert ha
      rcases advance B w lines s (window B w s) with ⟨o, s'⟩
      intro ha
      cases o <;> first | exact loop_started B w lines fuel s' ha | exact ha

theorem linesF_started (B : LB) (w : Bytes) (lines fuel : Nat) (s : MS) (h : s.started = true) :
    (linesF B w lines fuel s).2.started = true := by
  have hl := loop_started B w lines fuel s h
  unfold linesF
  revert hl
  rcases Http1BridgeLinesModel.loop B w lines fuel s with ⟨o, s'⟩
  intro hl
  cases o <;> try exact hl
  dsimp only at hl ⊢
  simp only [hl, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
  split_ifs <;> exact hl

theorem scan_started (B : LB) (w : Bytes) (lines fuel : Nat) (s : MS) (h : s.started = true) :
    (scan B w lines fuel s).2.started = true := by
  unfold scan
  dsimp only
  split_ifs <;> first | exact h | exact linesF_started B w lines fuel _ h

/-- One call of the translated `Scanner::scan`, on a slice that extends the
octets the scanner is ready after: it returns `ok`; its answer, the start-line
row and the field-line rows it keeps are what `ref` finds on the slice; it
takes octets from where it stood up to the end of the slice, up to the end of
the section when it ends; and when it answers `More`, nothing in the slice
settles the section and the scanner is ready after it. -/
theorem scan_step {L : Usize} (bd : http1.lines.Bounds) (startLine : Bool)
    (hB : Shape (lbOf startLine bd)) (hL : (lbOf startLine bd).maxSection < 3 * L.val)
    (q : Bytes) (st : http1.lines.Scanner) (rows : Array http1.lines.Row L)
    (ht : Tracks (lbOf startLine bd) q st rows) (bytes : Slice U8) (hq : q <+: sb bytes)
    (hw : (sb bytes).length < Usize.max) :
    ∃ f st' rows' s', http1.lines.Scanner.scan st bytes rows bd = ok (f, st', rows') ∧
      Rel st' rows' s' ∧
      foundOf (lbOf startLine bd) (outOf f, s') = refRows (lbOf startLine bd) (sb bytes) ∧
      q.length ≤ st'.at.val ∧ st'.at.val ≤ (sb bytes).length ∧
      (∀ m, (outOf f = .done m ∨ outOf f = .doneOver m) → st'.at.val = m) ∧
      (f = .More → first (lbOf startLine bd) (sb bytes) = none ∧
        Tracks (lbOf startLine bd) (sb bytes) st' rows') ∧
      (f ≠ .More → Halt (lbOf startLine bd) (sb bytes) (outOf f, s')) ∧
      (startLine = false → s'.started = true) := by
  obtain ⟨s, hrel, hwf, hr⟩ := ht
  have hs0 : startLine = false → s.started = true := by
    intro h0
    obtain ⟨ls0, t0, -, -, -, -, -, hst0, -⟩ := hr.1
    rw [hst0]; simp [started, lbOf, h0]
  have hwf' := wf_extend q (sb bytes) L.val s hwf hq hw
  obtain ⟨f, st', rows', hscan, hout, hrel', hwf''⟩ :=
    scan_spec st rows bd startLine bytes s hrel hwf'
  have hok := scan_ref (lbOf startLine bd) hB L.val hL q (sb bytes) s hq hr (fuel (sb bytes))
    (by unfold fuel; omega)
  have hss := fun h0 => scan_started (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s
    (hs0 h0)
  generalize scan (lbOf startLine bd) (sb bytes) L.val (fuel (sb bytes)) s = r at hout hrel' hwf'' hok hss
  obtain ⟨o, s'⟩ := r
  simp only at hout hrel' hwf''
  subst hout
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hok
  have hat : st'.at.val = s'.pos := hrel'.1
  refine ⟨f, st', rows', s', hscan, hrel', k1, by rw [hat]; exact k2, by rw [hat]; exact k3,
    fun m hm => by rw [hat]; exact k4 m hm, fun hm => ?_,
    fun hm => k6 (fun h => hm ((outOf_more f).mp h)), hss⟩
  have hm' : outOf f = .more := (outOf_more f).mpr hm
  obtain ⟨j1, j2, _⟩ := k5 hm'
  exact ⟨j1, s', hrel', hwf'' hm', j2⟩

/-! ## The slices, one after another -/

/-- `Scanner::scan` on the slices one after another, from the scanner `st`, as
`Decoder::scan` calls it: until a call answers other than `More`. The answers,
the scanner and the row table after the last call. -/
def scans {L : Usize} (bd : http1.lines.Bounds) :
    http1.lines.Scanner → Array http1.lines.Row L → List (Slice U8) →
      Result (List http1.lines.Found × http1.lines.Scanner × Array http1.lines.Row L)
  | st, rows, [] => ok ([], st, rows)
  | st, rows, b :: bs => do
    let (f, st1, rows1) ← http1.lines.Scanner.scan st b rows bd
    match f with
    | .More => do
      let (fs, st2, rows2) ← scans bd st1 rows1 bs
      ok (.More :: fs, st2, rows2)
    | _ => ok ([f], st1, rows1)

/-- Each slice extends the one before, the first extends `q`. -/
def Grows : Bytes → List Bytes → Prop
  | _, [] => True
  | q, w :: ws => q <+: w ∧ Grows w ws

/-- What `ref` says of the slices one after another: `more` for each slice
before the first it settles the section on, and its verdict there. -/
def refRun (B : LB) : List Bytes → List Out
  | [] => []
  | w :: ws => if (ref B w).out = .more then .more :: refRun B ws else [(ref B w).out]

theorem refRows_out (B : LB) (w : Bytes) : (refRows B w).1 = (ref B w).out := rfl

/-- The slices one after another, from a scanner ready after `q`, each slice
extending the one before: the calls answer what `ref` says of the slices up to
the first it settles the section on (`refRun`). There the scanner and its row
table hold `ref`'s start-line row and field-line rows, and the octets taken
end the section where it ends. When no slice settles it, the scanner is ready
after the last. -/
theorem scans_from {L : Usize} (bd : http1.lines.Bounds) (startLine : Bool)
    (hB : Shape (lbOf startLine bd)) (hL : (lbOf startLine bd).maxSection < 3 * L.val) :
    ∀ (bs : List (Slice U8)) (q : Bytes) (st : http1.lines.Scanner) (rows : Array http1.lines.Row L),
      Tracks (lbOf startLine bd) q st rows → Grows q (bs.map sb) →
      (∀ b ∈ bs, (sb b).length < Usize.max) →
      ∃ fs st' rows', scans bd st rows bs = ok (fs, st', rows') ∧
        fs.map outOf = refRun (lbOf startLine bd) (bs.map sb) ∧
        (∀ i (hi : i < bs.length), (ref (lbOf startLine bd) (sb bs[i])).out ≠ .more →
          (∀ j (hj : j < i), (ref (lbOf startLine bd) (sb (bs[j]'(by omega)))).out = .more) →
          ∃ s', Rel st' rows' s' ∧
            foundOf (lbOf startLine bd) ((ref (lbOf startLine bd) (sb bs[i])).out, s') =
              refRows (lbOf startLine bd) (sb bs[i]) ∧
            st'.at.val ≤ (sb bs[i]).length ∧
            (∀ m, ((ref (lbOf startLine bd) (sb bs[i])).out = .done m ∨
              (ref (lbOf startLine bd) (sb bs[i])).out = .doneOver m) → st'.at.val = m)) ∧
        ((∀ b ∈ bs, (ref (lbOf startLine bd) (sb b)).out = .more) →
          Tracks (lbOf startLine bd) ((bs.map sb).getLastD q) st' rows') := by
  intro bs
  induction bs with
  | nil =>
    intro q st rows ht _ _
    exact ⟨[], st, rows, rfl, rfl, fun i hi => by simp at hi, fun _ => ht⟩
  | cons b bs ih =>
    intro q st rows ht hg hlen
    obtain ⟨hqb, hg'⟩ := hg
    obtain ⟨f, st1, rows1, s1, hscan, hrel1, hfound, hq1, hl1, hdone, hmore, -⟩ :=
      scan_step bd startLine hB hL q st rows ht b hqb (hlen b (by simp))
    have hout : outOf f = (ref (lbOf startLine bd) (sb b)).out := by
      rw [← refRows_out, ← hfound]; rfl
    by_cases hf : f = .More
    · subst hf
      obtain ⟨_, ht1⟩ := hmore rfl
      obtain ⟨fs, st', rows', hscans, hmap, hset, hall⟩ :=
        ih (sb b) st1 rows1 ht1 hg' (fun b' hb' => hlen b' (by simp [hb']))
      have hbm : (ref (lbOf startLine bd) (sb b)).out = .more := by rw [← hout]; rfl
      refine ⟨.More :: fs, st', rows', ?_, ?_, ?_, ?_⟩
      · simp [scans, hscan, hscans]
      · simp only [List.map_cons, refRun, hbm, ↓reduceIte, hmap]
        rfl
      · intro i hi hne hbefore
        cases i with
        | zero => exact absurd hbm hne
        | succ i =>
          exact hset i (by simp at hi; omega) hne (fun j hj => hbefore (j + 1) (by omega))
      · intro hm
        have := hall (fun b' hb' => hm b' (by simp [hb']))
        rw [List.map_cons, List.getLastD_cons]
        exact this
    · have hne : (ref (lbOf startLine bd) (sb b)).out ≠ .more := by
        rw [← hout]; intro h; exact hf ((outOf_more f).mp h)
      refine ⟨[f], st1, rows1, ?_, ?_, ?_, ?_⟩
      · cases f <;> first | exact absurd rfl hf | simp [scans, hscan]
      · simp only [List.map_cons, List.map_nil, refRun, hne, ↓reduceIte, hout]
      · intro i hi _ hbefore
        cases i with
        | zero =>
          exact ⟨s1, hrel1, by simpa [← hout] using hfound, hl1,
            fun m hm => hdone m (by rw [hout]; exact hm)⟩
        | succ i => exact absurd (hbefore 0 (by omega)) hne
      · intro hm; exact absurd (hm b (by simp)) hne

/-- The translated scanner from `Scanner::new` on slices each extending the
one before, as `Decoder::scan` calls it: every call before the first slice on
which `ref` settles the section answers `More`; that call answers `ref`'s
verdict, and the scanner and its row table hold `ref`'s start-line row and
field-line rows, and the octets taken end the section where it ends. For any
bounds of the decoder's sections and a row table that holds the field lines
of a section within its limit. -/
theorem scans_ref {L : Usize} (bd : http1.lines.Bounds) (startLine : Bool)
    (hB : Shape (lbOf startLine bd)) (hL : (lbOf startLine bd).maxSection < 3 * L.val)
    (rows : Array http1.lines.Row L) (bs : List (Slice U8))
    (hg : Grows [] (bs.map sb)) (hlen : ∀ b ∈ bs, (sb b).length < Usize.max) :
    ∃ st, http1.lines.Scanner.new startLine = ok st ∧
      ∃ fs st' rows', scans bd st rows bs = ok (fs, st', rows') ∧
        fs.map outOf = refRun (lbOf startLine bd) (bs.map sb) ∧
        (∀ i (hi : i < bs.length), (ref (lbOf startLine bd) (sb bs[i])).out ≠ .more →
          (∀ j (hj : j < i), (ref (lbOf startLine bd) (sb (bs[j]'(by omega)))).out = .more) →
          ∃ s', Rel st' rows' s' ∧
            foundOf (lbOf startLine bd) ((ref (lbOf startLine bd) (sb bs[i])).out, s') =
              refRows (lbOf startLine bd) (sb bs[i]) ∧
            st'.at.val ≤ (sb bs[i]).length ∧
            (∀ m, ((ref (lbOf startLine bd) (sb bs[i])).out = .done m ∨
              (ref (lbOf startLine bd) (sb bs[i])).out = .doneOver m) → st'.at.val = m)) := by
  obtain ⟨st, hst, ht⟩ := new_tracks rows startLine bd
  obtain ⟨fs, st', rows', h1, h2, h3, _⟩ := scans_from bd startLine hB hL bs [] st rows ht hg hlen
  exact ⟨st, hst, fs, st', rows', h1, h2, h3⟩

end Http1BridgeLines

#print axioms Http1BridgeLines.bounds_shape
#print axioms Http1BridgeLines.bounds_capacity
#print axioms Http1BridgeLines.scan_step
#print axioms Http1BridgeLines.scans_ref
