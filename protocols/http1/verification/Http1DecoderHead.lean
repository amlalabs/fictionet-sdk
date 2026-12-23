import Http1RfcHeadAccept
import Http1DecoderHeadFacts
import Http1DecoderHeadBound
import Http1BridgeLines
import Http1BridgeLinesRef
import Http1DecoderBody.DecoderSpecs
import Http1DecoderBody.DecoderHeadSpecs

/-! # A request head, once the scanner found its end, in the RFC spec's words

`head::request_head` on the head the lines scanner found (`Found::End`,
`Found::EndOver`), with the scanner and its rows as the reference of the
lines says (`ref (srvLB lim) w` of `Http1BridgeLinesFacts`, `HeadScanned`),
gives the outcome `headVerdict` gives the complete head the RFC reference
reads from the same octets (`headOf ch true w`), and the head is over the
limits exactly when the RFC spec says (`headerTooLargeAt`):
`request_head_scanned`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ServerOkFacts Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-! ## The reference, on the octets up to where it settled -/

theorem ref_take (B : LB) (w : Bytes) (k : Nat) (v : Out) (h : first B w = some (k, v)) :
    ref B (w.take k) = ref B w := by
  obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff B w k v).mp h
  have h' : first B (w.take k) = some (k, v) := by
    apply (first_some_iff B _ k v).mpr
    refine ⟨h1, by simp; omega, by rw [List.take_take, Nat.min_self]; exact h3, ?_⟩
    intro i hi1 hi2
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact h4 i hi1 hi2
  rw [ref_some h, ref_some h', List.take_take, Nat.min_self]

/-! ## Octets after a complete head do not change whether it is too large -/

theorem headerTooLargeB_complete (lim : Limits) (ch : Choices) (h : Bytes) (st : Bytes)
    (fls : List Bytes) (rest : Bytes) (hc : headOf ch true h = .complete st fls rest) (X : Bytes) :
    headerTooLargeB lim ch (h ++ X) = headerTooLargeB lim ch h := by
  have hc' := headOf_complete_append ch true h X st fls rest hc
  have hc0 := hc
  rw [headOf_server] at hc0
  obtain ⟨hst, hg, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hc0
  have hD' : dropEmptyLines ch ch.emptyLinesBeforeRequest (h ++ X) =
      dropEmptyLines ch ch.emptyLinesBeforeRequest h ++ X :=
    dropEmptyLines_append ch _ h X (Or.inl (by rw [hD]; simp; omega))
  rw [headerTooLargeB_eq, headerTooLargeB_eq, headSectionLen_complete hc,
    headSectionLen_complete hc', headFieldBytes_eq, headFieldBytes_eq, hD', hD]
  have e1 : st ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: rest) ++ X =
      st ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: (rest ++ X)) := by simp
  rw [e1, afterLF_crlf _ hst, afterLF_crlf _ hst]
  obtain ⟨f1, hf1⟩ := fuel_pos fls (bCR :: bLF :: (rest ++ X)) hg
  obtain ⟨f2, hf2⟩ := fuel_pos fls (bCR :: bLF :: rest) hg
  rw [fieldLineTooLongB_lines _ fls _ hg, fieldLineTooLongB_lines _ fls _ hg, hf1, hf2, go_end,
    go_end]
  have hl : (joinLines fls ++ bCR :: bLF :: (rest ++ X)).length - (rest ++ X).length =
      (joinLines fls ++ bCR :: bLF :: rest).length - rest.length := by simp; omega
  rw [hl]

/-! ## The scanner's state, as the reference of the lines says -/

/-- The scanner and its rows hold the lines `R` the reference of the lines
found: the start-line when one was read (and the scanner then has read it),
and one row per field line, each row
the scanner's (`RowIs` of `rowM`: its place, `clean` and `bare_cr`). -/
structure RowsOf (R : Found) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) : Prop where
  started : R.start.isSome = true → lines.started = true
  start : ∀ o l, R.start = some (o, l) → RowIs lines.start (rowM o l)
  count : lines.count.val = R.fields.length
  rows : ∀ i (h : i < R.fields.length), ∃ hi : i < rows.val.length,
    RowIs (rows.val[i]'hi) (rowM (R.fields[i]'h).1 (R.fields[i]'h).2)

/-- The scanner and its rows hold what the reference of the lines finds in the
octets `w` (`ref B w`). -/
abbrev HeadScanned (B : LB) (w : Bytes) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) : Prop :=
  RowsOf (ref B w) lines rows

theorem rowM_start (o : Nat) (l : Bytes) (h : o + l.length < 4294967296) :
    (rowM o l).start = o ∧ (rowM o l).stop = o + l.length := by
  unfold rowM
  simp only
  constructor <;> apply Nat.mod_eq_of_lt <;> omega

theorem specBytes_seg (bytes : Slice U8) (o : Nat) (l : Bytes)
    (h : ((sb bytes).drop o).take l.length = l) :
    ((bytes.val.take (o + l.length)).drop o).map (fun b : U8 => UInt8.ofNat b.val) = l := by
  rw [List.map_drop, List.map_take, List.drop_take, Nat.add_sub_cancel_left]
  exact h

/-- A complete head is no longer than the octets: its field lines with their
CRLF, the start-line, two CRLF and what follows. -/
theorem complete_length (ch : Choices) (isServer : Bool) (w st : Bytes) (fls : List Bytes)
    (rest : Bytes) (hc : headOf ch isServer w = .complete st fls rest) :
    (joinLines fls).length + st.length + 4 + rest.length ≤ w.length := by
  unfold headOf at hc
  obtain ⟨-, -, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hc
  obtain ⟨es, hin, -⟩ := dropEmptyLines_split ch (ch.emptyLinesBefore isServer) w
  have h1 := congrArg List.length hin
  rw [hD] at h1
  simp only [List.length_append, List.length_cons] at h1
  omega

theorem fields_fit (fls : List Bytes) :
    (fls.map List.length).sum + fls.length ≤ (joinLines fls).length := by
  rw [← off_length_eq]
  unfold off
  rw [List.take_of_length_le (Nat.le_refl _)]
  induction fls with
  | nil => simp
  | cons l fls ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- `request_head` on a head the scanner read to its end, as the reference of
the lines says (`HeadScanned`, with the verdict `done n`, or `doneOver n` when
`over`): the octets `w` hold a complete head that ends after `n` octets, it
is over the limits exactly when the RFC spec says so, and `request_head`
gives `headVerdict`'s outcome for it. -/
theorem request_head_scanned (lim : Limits) (ch : Choices) (hS : StrictServer ch)
    (hinv : ch.invalidTeUntilClose = false) (hka : ch.honorKeepAlive = true)
    (bytes : Slice U8) (lines : http1.lines.Scanner) (rows : Slice http1.lines.Row)
    (config : http1.head.Config) (read : http1.head.RequestHead) (n : Nat) (over : Bool)
    (hout : (ref (srvLB lim) (sb bytes)).out = if over then .doneOver n else .done n)
    (hscan : HeadScanned (srvLB lim) (sb bytes) lines rows)
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hT : config.limits.max_target.val = lim.maxTarget)
    (hM : config.limits.max_method.val = lim.maxMethod)
    (hmc : config.max_content.val = ch.maxContent) :
    ∃ start fls, headOf ch true (sb bytes) = .complete start fls ((sb bytes).drop n) ∧
      (over = true ↔ headerTooLargeAt lim ch ((sb bytes).take n)) ∧
      ∃ v rows' read', http1.head.request_head bytes lines rows config
          (if over then .WholeOver else .Whole) read = ok (v, rows', read') ∧
        Http1Bridge.Head.VerdictAgrees v
          (Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly over start fls) ∧
        (v = .Head → ∀ rl fs kind, decodeHead start fls = some (rl, fs) →
          framingF ch ⟨true, [], 0, fs⟩ = .ok kind →
          (∀ m, kind = .length m → m ≤ config.max_content.val) →
          RequestHeadReads ch bytes read' rows' rl fs kind ∧ fs.length = lines.count.val ∧
            rows'.val.length = rows.val.length) := by
  generalize hw : sb bytes = w at hout hscan ⊢
  have hdone : (ref (srvLB lim) w).out = .done n ∨ (ref (srvLB lim) w).out = .doneOver n := by
    cases over <;> simp [hout]
  obtain ⟨hnw, hset, o, st, hst, hsa, hover⟩ := srv_done lim ch hS w n hdone
  have hc := (headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa
  -- the reference settled at `n`
  have hfirst : ∃ v, first (srvLB lim) w = some (n, v) := by
    cases hf : first (srvLB lim) w with
    | none =>
      rw [ref_none hf] at hdone
      rcases endVerdict_cases (srvLB lim) w with e | e <;> rw [e] at hdone <;> simp at hdone
    | some kv =>
      obtain ⟨k, v⟩ := kv
      rw [settledAt_some hf] at hset
      subst hset
      exact ⟨v, rfl⟩
  obtain ⟨v0, hf0⟩ := hfirst
  have htake := ref_take (srvLB lim) w n v0 hf0
  have hbound : n ≤ lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 := by
    rw [← hset]; exact settled_le lim w
  obtain ⟨hL1, hL2, -, -, -, -⟩ := srv_lines (srvLB lim) (w.take n)
  obtain ⟨hW1, hW2, -, -, -, -⟩ := srv_lines (srvLB lim) w
  rw [htake] at hL1 hL2
  have hwlen : w.length = bytes.val.length := by
    rw [← hw]; simp [Http1Bridge.sb, Http1ChunkLine.specBytes]
  have htn : (w.take n).length = n := by rw [List.length_take]; omega
  -- the start-line row
  obtain ⟨hsB, -⟩ := hL1 o st hst
  rw [htn] at hsB
  have hsr := hscan.start o st hst
  obtain ⟨hs_start, hs_end, -, hs_bare, -⟩ := hsr
  obtain ⟨hm1, hm2⟩ := rowM_start o st (by omega)
  have hstarted : lines.started = true := hscan.started (by rw [hst]; rfl)
  -- the field-line rows
  have hcount := hscan.count
  have hlenrows : lines.count.val ≤ rows.val.length := by
    rw [hcount]
    by_cases e : (ref (srvLB lim) w).fields.length = 0
    · omega
    · obtain ⟨hi, -⟩ := hscan.rows ((ref (srvLB lim) w).fields.length - 1) (by omega)
      omega
  generalize hfields : (ref (srvLB lim) w).fields = fields at hcount hL2 hW2 hc
  generalize hfls : fields.map Prod.snd = fls at hc
  have hn : fls.length = lines.count.val := by rw [← hfls, List.length_map, hcount]
  have hjl := complete_length ch true w st fls (w.drop n) hc
  have hff := fields_fit fls
  have hdl : (w.drop n).length = w.length - n := List.length_drop ..
  have hsmall : lines.count.val < 2 ^ 32 := by
    rw [← hn]
    have : fls.length ≤ (fls.map List.length).sum + fls.length := Nat.le_add_left _ _
    omega
  have hfitU : (fls.map List.length).sum + fls.length ≤ Usize.max := by
    have : 4294967295 ≤ Usize.max := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max_eq, U64.max_eq]
    omega
  have hrows : ∀ k, k < lines.count.val → ∃ row, rows.val[k]? = some row ∧
      row.start.val ≤ row.end.val ∧ row.end.val ≤ bytes.val.length ∧ row.next.val = 0 ∧
      fls[k]? = some (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)) ∧
      row.clean = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).all (fun x => isFieldVchar x || isWsp x) ∧
      row.bare_cr = (((bytes.val.take row.end.val).drop row.start.val).map
        (fun b : U8 => UInt8.ofNat b.val)).contains bCR := by
    intro k hk
    rw [hcount] at hk
    have hk' : k < (ref (srvLB lim) w).fields.length := by rw [hfields]; exact hk
    obtain ⟨hi, hR⟩ := hscan.rows k hk'
    simp only [hfields] at hR
    obtain ⟨r1, r2, r3, r4, -, -, -, r8, -⟩ := hR
    have hmem : (fields[k].1, fields[k].2) ∈ fields := by simp
    obtain ⟨hb1, -⟩ := hL2 fields[k].1 fields[k].2 hmem
    rw [htn] at hb1
    obtain ⟨-, hb2⟩ := hW2 fields[k].1 fields[k].2 hmem
    obtain ⟨e1, e2⟩ := rowM_start fields[k].1 fields[k].2 (by omega)
    have hseg := specBytes_seg bytes fields[k].1 fields[k].2 (by rw [hw]; exact hb2)
    refine ⟨rows.val[k], List.getElem?_eq_getElem hi, ?_, ?_, r8, ?_, ?_, ?_⟩
    · rw [r1, r2, e1, e2]; omega
    · rw [r2, e2]; omega
    · rw [r1, r2, e1, e2, hseg, ← hfls, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    · rw [r3, r1, r2, e1, e2, hseg]; rfl
    · rw [r4, r1, r2, e1, e2, hseg]; rfl
  have hstart := specBytes_seg bytes o st (by rw [hw]; exact (hW1 o st hst).2)
  obtain ⟨vv, rows', read', hrh, hva⟩ := request_head_verdict bytes lines rows config
    (if over then .WholeOver else .Whole) read ch hS hinv over st fls rfl hstarted
    (by rw [hs_start, hs_end, hm1, hm2]; omega) (by rw [hs_end, hm2]; omega)
    (by rw [hs_start, hs_end, hm1, hm2]; exact hstart)
    (by rw [hs_bare]; rfl) hlenrows hsmall hn hrows hfitU hmc
  have hreads : vv = .Head → ∀ rl fs kind, decodeHead st fls = some (rl, fs) →
      framingF ch ⟨true, [], 0, fs⟩ = .ok kind →
      (∀ m, kind = .length m → m ≤ config.max_content.val) →
      RequestHeadReads ch bytes read' rows' rl fs kind ∧ fs.length = lines.count.val ∧
        rows'.val.length = rows.val.length := by
    intro hv rl fs kind hd hf hl
    subst hv
    exact request_head_reads bytes lines rows config _ read ch hS hinv hka st fls hstarted
      (by rw [hs_start, hs_end, hm1, hm2]; omega) (by rw [hs_end, hm2]; omega)
      (by rw [hs_start, hs_end, hm1, hm2]; exact hstart) hlenrows hsmall hn hrows hfitU rl fs kind
      hd hf hl hrh
  refine ⟨st, fls, hc, ?_, vv, rows', read', hrh, ?_, hreads⟩
  · cases over
    · simp only [Bool.false_eq_true, false_iff]
      intro h
      have := (hover.mpr h)
      rw [hout] at this
      simp at this
    · simp only [true_iff]
      apply hover.mp
      rw [hout]
      rfl
  · rw [hT, hM] at hva
    exact hva

/-! ## `request_done` on a head the scanner read to its end -/

theorem enter_intro {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step)
    (P : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Prop)
    (h : ∀ d1 o1, o1.event = out.event → d1.request = d.request → d1.fields = d.fields →
      d1.rows = d.rows → d1.buffer = d.buffer → d1.filled = d.filled →
      d1.buffered = d.buffered → d1.origin = d.origin → P d1 o1) :
    ∃ d1 o1, http1.decoder.Decoder.enter d kind out = ok (d1, o1) ∧ P d1 o1 := by
  cases kind <;>
    simp only [Http1DecoderBody.enter_eq, Http1DecoderBody.chunk_line_eq,
      Http1DecoderBody.chunk_line_new_eq, Std.bind_ok]
  case Length n =>
    split
    · exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
    · exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  all_goals exact ⟨_, _, rfl, h _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- `request_done` on a head the scanner read to its end (`Found::End`, or
`Found::EndOver` when `over`), with the scanner and its rows as the reference
of the lines says: the step reports `RequestHead` exactly when `headVerdict`
delivers the complete head the RFC reference reads in the octets, and the
decoder then holds the head `request_head` wrote. -/
theorem request_done_scanned {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true) (d : http1.decoder.Decoder HEAD LINES) (rest bytes : Slice U8) (out : http1.decoder.Step)
    (n : Nat) (over : Bool) (nn : Usize)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hout : (ref (srvLB lim) (sb bytes)).out = if over then .doneOver n else .done n)
    (hscan : HeadScanned (srvLB lim) (sb bytes) d.scanner (Array.to_slice d.rows))
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent) :
    ∃ start fls, headOf ch true (sb bytes) = .complete start fls ((sb bytes).drop n) ∧
      (over = true ↔ headerTooLargeAt lim ch ((sb bytes).take n)) ∧
      ∃ v rows' read', http1.head.request_head bytes d.scanner (Array.to_slice d.rows) d.config
          (if over then .WholeOver else .Whole) d.request = ok (v, rows', read') ∧
        (v = .Head → ∀ rl fs kind, decodeHead start fls = some (rl, fs) →
          framingF ch ⟨true, [], 0, fs⟩ = .ok kind →
          (∀ m, kind = .length m → m ≤ d.config.max_content.val) →
          RequestHeadReads ch bytes read' rows' rl fs kind ∧ fs.length = d.scanner.count.val ∧
            rows'.val.length = (Array.to_slice d.rows).val.length) ∧
        ∃ d1 o1, http1.decoder.Decoder.request_done d rest
            (if over then .EndOver nn else .End nn) out = ok (d1, o1) ∧
          (o1.event = some .RequestHead ↔
            ∃ x, Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly over
              start fls = .ok x) ∧
          (o1.event = some .RequestHead → v = .Head ∧ d1.request = read' ∧
            d1.fields = d.scanner.count ∧ d1.rows = Array.from_slice d.rows rows' ∧
            d1.buffer = d.buffer ∧ d1.filled = d.filled ∧ d1.buffered = d.buffered ∧
            d1.origin = d.origin) := by
  obtain ⟨start, fls, hc, hover, v, rows', read', hrh, hva, hreads⟩ := request_head_scanned lim ch
    hS hinv hka bytes d.scanner (Array.to_slice d.rows) d.config d.request n over hout hscan hfit32
    hT hM hmc
  refine ⟨start, fls, hc, hover, v, rows', read', hrh, hreads, ?_⟩
  have hagree : v = .Head →
      ∃ x, Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly over
        start fls = .ok x := by
    intro hv
    subst hv
    revert hva
    generalize Http1Bridge.Head.headVerdict _ _ _ _ _ _ _ = r
    cases r <;> simp [Http1Bridge.Head.VerdictAgrees]
  rw [Http1DecoderBody.request_done_eq]
  cases hbuf : d.buffered
  all_goals
    simp only [hbuf, Bool.false_eq_true, ↓reduceIte] at hbytes
    try (have hrb : rest = bytes := by simpa using hbytes
         subst hrb)
  all_goals
    cases v with
    | Head =>
      cases over <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrh <;>
        simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hbytes, Array.to_slice_mut,
          hrh, uncurry_apply_pair, lift] <;>
        apply enter_intro <;> intro d1 o1 hev hreq hf hr hb hfi hbu hor <;>
        simp only at hev hreq hf hr hb hfi hbu hor <;>
        exact ⟨by simp only [hev, true_iff]; exact hagree rfl,
          fun _ => ⟨trivial, hreq, hf, hr, hb, hfi, by simp_all, hor⟩⟩
    | Rejected e =>
      have hno : ¬ ∃ x, Http1Bridge.Head.headVerdict ch lim.maxTarget lim.maxMethod chunkedOnly
          over start fls = .ok x := by
        rintro ⟨x, hx⟩
        rw [hx] at hva
        simp [Http1Bridge.Head.VerdictAgrees] at hva
      cases over <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrh <;>
        simp only [↓reduceIte, Bool.false_eq_true, Std.bind_ok, hbytes, Array.to_slice_mut,
          hrh, uncurry_apply_pair, lift, Http1DecoderBody.stop_eq] <;>
        exact ⟨_, _, rfl, by simp [hno], by simp⟩
    | Unfinished => exact absurd hva (by simp [Http1Bridge.Head.VerdictAgrees])

/-- Over the limits as the scanner says (`EndOver`) is the spec's header size
check of all the octets. -/
theorem over_eq (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w start : Bytes)
    (fls : List Bytes) (n : Nat) (over : Bool)
    (hc : headOf ch true w = .complete start fls (w.drop n))
    (hover : over = true ↔ headerTooLargeAt lim ch (w.take n)) :
    over = headerTooLargeB lim ch w := by
  obtain ⟨head, hw, hhead⟩ := headOf_complete_length ch true w start fls (w.drop n) hc
  have hh : head = w.take n := by
    have h3 := congrArg List.length hw
    simp only [List.length_append, List.length_drop] at h3
    have hp : w.take head.length = head := by rw [hw]; simp
    rcases Nat.lt_or_ge n w.length with h | h
    · rw [← hp]; congr 1; omega
    · rw [List.take_of_length_le h, ← hp, List.take_of_length_le (by omega)]
  have e := headerTooLargeB_complete lim ch head start fls [] hhead (w.drop n)
  rw [← hw] at e
  rw [e, hh, Bool.eq_iff_iff, hover,
    (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl _)]

/-- `request_done` on a head the scanner read to its end, in the RFC spec's
words: the step reports `RequestHead` exactly when the octets begin with a
complete request head, of `n` octets, that the strict server accepts
(`ServerAccepts`); and the decoder then holds what `request_head` wrote. -/
theorem reads_rows {ch : Choices} {bytes : Slice U8} {read : http1.head.RequestHead}
    {rows rows' : Slice http1.lines.Row} {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (h : RequestHeadReads ch bytes read rows rl fs kind) (e : rows'.val = rows.val) :
    RequestHeadReads ch bytes read rows' rl fs kind :=
  ⟨h.method, h.methodIn, h.target, h.form, h.version, h.body, h.codings, h.host, h.close, h.connection_close,
    h.connection_upgrade, h.upgrade, h.expect_continue, fun k hk => by rw [e]; exact h.fields k hk⟩

theorem request_done_accepts {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hS : StrictServer ch) (hinv : ch.invalidTeUntilClose = false)
    (hka : ch.honorKeepAlive = true)
    (d : http1.decoder.Decoder HEAD LINES) (rest bytes : Slice U8) (out : http1.decoder.Step)
    (n : Nat) (over : Bool) (nn : Usize)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hout : (ref (srvLB lim) (sb bytes)).out = if over then .doneOver n else .done n)
    (hscan : HeadScanned (srvLB lim) (sb bytes) d.scanner (Array.to_slice d.rows))
    (hfit32 : lim.maxMethod + lim.maxTarget + lim.maxHeader + 15 < 4294967296)
    (hT : d.config.limits.max_target.val = lim.maxTarget)
    (hM : d.config.limits.max_method.val = lim.maxMethod)
    (hmc : d.config.max_content.val = ch.maxContent) :
    ∃ d1 o1, http1.decoder.Decoder.request_done d rest
        (if over then .EndOver nn else .End nn) out = ok (d1, o1) ∧
      (o1.event = some .RequestHead ↔
        ∃ start fls rl fs kind, ServerAccepts lim ch (sb bytes) start fls ((sb bytes).drop n)
          rl fs kind) ∧
      (o1.event = some .RequestHead →
        (∀ start fls rl fs kind, ServerAccepts lim ch (sb bytes) start fls ((sb bytes).drop n)
          rl fs kind →
          RequestHeadReads ch bytes d1.request (Array.to_slice d1.rows) rl fs kind ∧
            d1.fields.val = fs.length) ∧
        d1.buffer = d.buffer ∧ d1.filled = d.filled ∧ d1.buffered = d.buffered ∧
        d1.origin = d.origin) := by
  obtain ⟨start, fls, hc, hover, v, rows', read', hrh, hreads, d1, o1, hdone, hev, hkeep⟩ :=
    request_done_scanned lim ch hS hinv hka d rest bytes out n over nn hbytes hout hscan hfit32 hT
      hM hmc
  have ho := over_eq lim ch hS _ start fls n over hc hover
  refine ⟨d1, o1, hdone, ?_, fun he => ?_⟩
  · rw [hev]
    constructor
    · rintro ⟨⟨rl, fs, kind⟩, hx⟩
      rw [ho] at hx
      exact ⟨start, fls, rl, fs, kind, (headVerdict_accepts_iff hS hc rl fs kind).mp hx⟩
    · rintro ⟨start', fls', rl, fs, kind, hacc⟩
      have hc' := hacc.1
      rw [hc] at hc'
      cases hc'
      refine ⟨(rl, fs, kind), ?_⟩
      rw [ho]
      exact (headVerdict_accepts_iff hS hc rl fs kind).mpr hacc
  · obtain ⟨hv, hreq, hfields, hrows, hb, hfi, hbu, hor⟩ := hkeep he
    refine ⟨fun start' fls' rl fs kind hacc => ?_, hb, hfi, hbu, hor⟩
    have hc' := hacc.1
    rw [hc] at hc'
    simp only [HeadScan.complete.injEq] at hc'
    obtain ⟨rfl, rfl, -⟩ := hc'
    have hpass := hacc.2.1 trustedContext (trusted_not_misdirected rl fs)
    have hlen : ∀ m, kind = .length m → m ≤ d.config.max_content.val := by
      intro m hm
      subst hm
      have h7 := (hacc.2.2 trustedContext .open).2.2.2.2.2.2 m rfl
      rw [contentTooLarge_length hS hc hpass.decode hpass.framing, ← hmc] at h7
      omega
    obtain ⟨hr, hcnt, hrl⟩ := hreads hv rl fs kind hpass.decode hpass.framing hlen
    rw [hreq, hrows, hfields]
    refine ⟨reads_rows hr ?_, by rw [hcnt]⟩
    have hl : rows'.val.length = LINES.val := by
      rw [hrl]; simp [Array.to_slice]
    simp [Array.to_slice, Array.from_slice_val _ _ hl]

end Http1Rfc

#print axioms Http1Rfc.request_done_scanned
#print axioms Http1Rfc.request_done_accepts
