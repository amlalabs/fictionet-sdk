import Http1DecoderRespRun
import Http1DecoderRequest

/-! # Every call of the client's decoder in a response head returns

`response_done` returns once the scanner found the head's end
(`response_done_exists`), and so does a step of the client's decoder in a
head (`step_client_ok`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)
open Http1Bridge.Field (seg)

set_option autoImplicit false

namespace Http1Rfc

/-- `respFold` returns. -/
theorem respFold_exists {HEAD LINES : Usize} (lim : Limits)
    (d : http1.decoder.Decoder HEAD LINES) (rest bytes : Slice U8) (nn : Usize) (b : Bool)
    (st : Bytes) (fls : List Bytes)
    (hbytes : (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
      else ok rest) = ok bytes)
    (hfill : d.buffered = true → d.filled.val = nn.val)
    (hrest : d.buffered = false → bytes = rest)
    (hcnt : d.scanner.count.val = fls.length)
    (hrow : ∀ k (hk : k < fls.length), ∃ r, (Array.to_slice d.rows).val[k]? = some r ∧
      r.start.val = st.length + 2 + off fls k ∧ r.end.val = r.start.val + fls[k].length ∧
      r.next.val = 0 ∧ r.clean = fls[k].all valueOctet ∧
      bytes.val[r.end.val]? = some 13#u8 ∧ seg bytes.val r.start.val r.end.val = fls[k])
    (hnn : nn.val = st.length + 2 + (joinLines fls).length + 2) (hnm : nn.val ≤ respMax lim)
    (hnb : nn.val ≤ bytes.val.length)
    (hroom : respMax lim ≤ HEAD.val) (hHU : HEAD.val + 2 ≤ Usize.max) :
    ∃ t, respFold d rest nn b = ok t := by
  unfold respFold
  simp only [lift, bind_ok]
  cases b
  · exact ⟨_, rfl⟩
  have hHl : (Array.to_slice d.buffer).val.length = HEAD.val := by simp [Array.to_slice]
  have hR : d.scanner.count.val ≤ (Array.to_slice d.rows).val.length := by
    rcases Nat.eq_zero_or_pos fls.length with hz | hz
    · omega
    · obtain ⟨r, hr, -⟩ := hrow (fls.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp hr).1
      omega
  -- `unfold` returns on any octets that agree with the head's up to its end
  have hunf : ∀ (a2 : Std.Array U8 HEAD), (∀ j, j < nn.val → a2.val[j]? = bytes.val[j]?) →
      ∃ r, http1.head.unfold (Array.to_slice a2) (Array.to_slice d.rows) d.scanner.count = ok r := by
    intro a2 hag
    have hA2 : (Array.to_slice a2).val.length = HEAD.val := by simp [Array.to_slice]
    obtain ⟨hL, -, -⟩ := resp_lines (Array.to_slice a2).val (Array.to_slice d.rows).val
      d.scanner.count.val st fls nn.val bytes.val hcnt.symm hR hrow hnn hnb
      (fun j hj => by rw [Array.val_to_slice]; exact hag j hj)
      (by rw [hA2]; omega) (by rw [hA2]; omega)
    obtain ⟨kept, bytes3, rows3, h, -⟩ :=
      Http1Bridge.Unfold.unfold_spec (Array.to_slice a2) (Array.to_slice d.rows) d.scanner.count
        fls hL
    exact ⟨_, h⟩
  cases hbu : d.buffered
  · have hbr' := hrest hbu
    subst hbr'
    obtain ⟨s2', hs2', hs2v⟩ := part_zero bytes nn (by omega)
    obtain ⟨s3', hs3', hs3v⟩ := Http1Bridge.keep_spec (Array.to_slice d.buffer) 0#usize s2'
    have hs3l : s3'.val = bytes.val.take nn.val ++ d.buffer.val.drop nn.val := by
      rw [hs3v]
      unfold Http1Bridge.overwrite
      have : (0#usize : Usize).val + s2'.val.length ≤ (Array.to_slice d.buffer).val.length := by
        rw [hs2v, hHl]; simp; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true this), hs2v]
      simp [Array.to_slice]
      omega
    obtain ⟨r, hr⟩ := hunf (Array.from_slice d.buffer s3') (fun j hj => by
      rw [Array.from_slice_val d.buffer s3' (by rw [hs3l]; simp; omega), hs3l,
        List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hj])
    simp only [Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair,
      hs2', hs3', bind_ok, hr]
    exact ⟨_, rfl⟩
  · simp only [hbu, ↓reduceIte] at hbytes
    obtain ⟨x, hx, hxv⟩ := part_zero (Array.to_slice d.buffer) d.filled (by
      rw [hHl, hfill hbu]; omega)
    rw [hx] at hbytes
    simp only [ok.injEq] at hbytes
    subst hbytes
    obtain ⟨r, hr⟩ := hunf d.buffer (fun j hj => by
      rw [hxv, List.getElem?_take_of_lt (by rw [hfill hbu]; omega), Array.val_to_slice])
    simp only [↓reduceIte, Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair, bind_ok, hr]
    exact ⟨_, rfl⟩

/-- `response_done` returns, with what the scanner found and kept as
`response_done_step` takes it. -/
theorem response_done_exists {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true) (h0 : ch.emptyLinesBeforeResponse = 0)
    (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8) (out : http1.decoder.Step)
    (found : http1.lines.Found) (P : Bytes) (m : Slice U8)
    (hout : outOf found = (ref (cltB lim) P).out)
    (hend : ∀ nn, found = .End nn → ∃ bytes k,
      (if d.buffered then http1.class.part (Array.to_slice d.buffer) 0#usize d.filled
        else ok rest) = ok bytes ∧
      sb bytes = P.take k ∧ ref (cltB lim) (P.take k) = ref (cltB lim) P ∧
      HeadScanned (cltB lim) (sb bytes) d.scanner (Array.to_slice d.rows) ∧
      (d.buffered = true → d.filled.val = nn.val))
    (hask : http1.head.asked m = ok d.asked)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max) :
    ∃ d' o, http1.decoder.Decoder.response_done d rest found out = ok (d', o) := by
  unfold http1.decoder.Decoder.response_done
  cases found with
  | End nn =>
    obtain ⟨bytes, k, hbytes, hW, href, hscan, hfill⟩ := hend nn rfl
    have hdn : (ref (cltB lim) (sb bytes)).out = .done nn.val := by
      rw [hW, href, ← hout]; rfl
    obtain ⟨st, fls, hc, hnn, hnm, hnb, -, hs0, hse, hscl, hcnt, hrow⟩ :=
      clt_scanned lim ch h0 bytes d.scanner (Array.to_slice d.rows) nn.val hscan hdn h32
    have hfold := folded_spec bytes (Array.to_slice d.rows) d.scanner.count fls hcnt.symm
      (fun k hk => by
        obtain ⟨r, hr, h1, h2, -, -, h5, h6⟩ := hrow k (by omega)
        have he : r.end.val < bytes.val.length := (List.getElem?_eq_some_iff.mp h5).1
        refine ⟨r, hr, by omega, ?_⟩
        rw [List.getElem?_eq_getElem (show k < fls.length by omega), Option.getD_some, ← h6]
        exact startsWs_seg bytes.val (by omega) he h5)
    have hrest : d.buffered = false → bytes = rest := by
      intro hbu
      simp only [hbu, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hbytes
      exact hbytes.symm
    have hst : ((bytes.val.take d.scanner.start.end.val).drop d.scanner.start.start.val).map
        (fun b : U8 => UInt8.ofNat b.val) = st := by
      rw [hs0, hse]
      have hw := hc
      rw [headOf_client ch h0, scanHead_complete_iff] at hw
      obtain ⟨-, -, hw⟩ := hw
      have := congrArg (List.take st.length) hw
      rw [List.take_left' rfl] at this
      simp only [Http1Bridge.sb, specBytes, ← List.map_take] at this
      simp only [List.drop_zero]
      exact this
    obtain ⟨⟨b1, i, a, a1, count'⟩, ht⟩ := respFold_exists lim d rest bytes nn _ st fls hbytes
      hfill hrest hcnt hrow hnn hnm hnb hroom hHU
    obtain ⟨bytes', hbytes'⟩ : ∃ bytes', (if b1 then http1.class.part (Array.to_slice a1) 0#usize i
        else ok rest) = ok bytes' := by
      cases b1
      · exact ⟨rest, rfl⟩
      · obtain ⟨x, hx, -⟩ := Http1Bridge.part_spec (Array.to_slice a1) 0#usize i
        exact ⟨x, by simpa using hx⟩
    obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, -⟩ := resp_prep lim d rest bytes bytes' nn _ b1 i
      count' a a1 st fls hbytes hfill rfl hrest hst hcnt hrow hnn hnm hnb hse hroom h32 hHU ht
      hbytes'
    have hUL := unfoldLines_fit fls
    have hfitF : (fls.map List.length).sum + fls.length ≤ nn.val := by
      have := fields_fit fls
      omega
    obtain ⟨res, rows', read', hres, -, -⟩ := response_head_reads ch hC hka bytes'
      d.scanner (Array.to_slice a) count' m d.asked d.response st fls hask (by rw [hs0]; omega)
      hp1 hp2 hscl hp3 hp4 hp5 hp6 (by omega)
    have ht' := ht
    unfold respFold at ht'
    simp only [lift, bind_ok] at ht'
    simp only [lift, bind_ok]
    rw [hbytes]
    simp only [bind_ok]
    rw [hfold]
    simp only [bind_ok]
    rw [ht']
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    rw [hbytes']
    simp only [bind_ok, Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair]
    rw [hres]
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases res with
    | Ok u =>
      simp only
      obtain ⟨d1, o1, he, -⟩ := enter_keeps _ read'.kind
        { out with event := some http1.decoder.Event.ResponseHead } (fun _ _ => True)
        (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      exact ⟨d1, o1, he⟩
    | Err e =>
      simp only [http1.decoder.Decoder.stop]
      exact ⟨_, _, rfl⟩
  | _ =>
    simp only [http1.decoder.Decoder.stop]
    exact ⟨_, _, rfl⟩

theorem bind_exists {α β : Type} {x : Result α} {f : α → Result β} (hx : ∃ a, x = ok a)
    (hf : ∀ a, x = ok a → ∃ b, f a = ok b) : ∃ b, (x >>= f) = ok b := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hf a ha
  refine ⟨b, ?_⟩
  rw [ha]
  simpa using hb

theorem rd_exists_of {HEAD LINES : Usize} {d : http1.decoder.Decoder HEAD LINES} {rest : Slice U8}
    {found : http1.lines.Found} {out : http1.decoder.Step}
    (h : ∃ d' o, http1.decoder.Decoder.response_done d rest found out = ok (d', o)) :
    ∃ a, http1.decoder.Decoder.response_done d rest found out = ok a := by
  obtain ⟨d', o, h⟩ := h
  exact ⟨_, h⟩

/-- In a head, a step is the one move `head` makes. -/
theorem step_of_head {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (hs : d.state = .Head) {r : Bool × http1.decoder.Decoder HEAD LINES × http1.decoder.Step}
    (h : http1.decoder.Decoder.head d seg ⟨0#usize, none, none⟩ = ok r) :
    ∃ o d', http1.decoder.Decoder.step d seg = ok (o, d') := by
  obtain ⟨g, d1, o1⟩ := r
  obtain ⟨rfl, -⟩ := Http1DecoderBody.head_ok _ _ _ rfl rfl h
  refine ⟨o1, d1, ?_⟩
  unfold http1.decoder.Decoder.step
  rw [http1.decoder.Decoder.step_loop.eq_1]
  simp only [↓reduceIte, http1.decoder.Decoder.advance, hs, h, bind_ok,
    Aeneas.Std.uncurry_apply_pair]
  rw [http1.decoder.Decoder.step_loop.eq_1]
  simp

/-- A step of the client's decoder in a response head returns, on any
segment. -/
theorem step_client_ok {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0) {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (cltB lim) bd)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (d : http1.decoder.Decoder HEAD LINES) (q : Bytes) (hd : HeadAt S d q)
    (hsrv : d.server = false) (m : Slice U8) (hask : http1.head.asked m = ok d.asked)
    (seg : Slice U8) (hmaxlen : seg.val.length < Usize.max) :
    ∃ o d', http1.decoder.Decoder.step d seg = ok (o, d') := by
  have hHu : HEAD.val < Usize.max := by omega
  have hHEAD : ∀ w n, n ≤ w.length → NoDec (cltB lim) w n → n < HEAD.val := by
    intro w n hn hd
    have := clt_unsettled_le (respLim lim) Usize.max w n hn hd
    simp only [respLim] at this
    unfold respMax at hroom
    omega
  suffices ∃ r, http1.decoder.Decoder.head d seg ⟨0#usize, none, none⟩ = ok r by
    obtain ⟨r, hr⟩ := this
    exact step_of_head d seg hd.state hr
  unfold http1.decoder.Decoder.head
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hrs : rest = seg := slice_eq (by rw [hrv]; rfl)
  subst hrs
  rw [hrest, Std.bind_ok]
  by_cases hseg : rest.val = []
  · have hne : core.slice.Slice.is_empty rest = ok true := by
      simp [core.slice.Slice.is_empty]; exact hseg
    rw [hne, Std.bind_ok]
    exact ⟨_, rfl⟩
  have hne : core.slice.Slice.is_empty rest = ok false := by
    simp [core.slice.Slice.is_empty]; exact hseg
  rw [hne, Std.bind_ok, hd.bounds]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hd.store with ⟨hbuf, rfl, hsi⟩ | ⟨hbuf, hfill, hq, hsi, hqH⟩
  · obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      scan_in_place S d rest hbuf hsi hHEAD hmaxlen
    rw [hscan]
    simp only [uncurry_eq, hbuf, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, lift]
    by_cases hm : (ref (cltB lim) (sb rest)).out = .more
    · obtain ⟨rfl, -⟩ := hmore hm
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨_, rfl⟩
    · obtain ⟨hout, hhs, hb1, htk⟩ := hset hm
      cases found
      · exact absurd (by rw [← hout]; rfl) hm
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv]
        refine bind_exists (rd_exists_of ?_) (fun _ _ => ⟨_, rfl⟩)
        exact response_done_exists lim ch hC hka h0 _ rest _ _ (sb rest) m hout
          (fun nn _ => ⟨rest, (sb rest).length, by simp only at hb1 ⊢; rw [hb1]; rfl,
            by rw [List.take_of_length_le (Nat.le_refl _)],
            by rw [List.take_of_length_le (Nat.le_refl _)], hhs,
            fun hb => by simp only at hb1 hb; rw [hb1] at hb; cases hb⟩)
          (by exact hask) hroom h32 hHU
  · obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      scan_buffered S d rest q hbuf hfill hq hsi hd.nodec hHEAD hqH hHu
    rw [hscan]
    simp only [uncurry_eq, hbuf, ↓reduceIte, Std.bind_ok, lift]
    by_cases hm : (ref (cltB lim) (q ++ sb rest)).out = .more
    · obtain ⟨rfl, -⟩ := hmore hm
      simp only [Std.bind_ok, ↓reduceIte]
      exact ⟨_, rfl⟩
    · obtain ⟨hout, hend⟩ := hset hm
      cases found
      · exact absurd (by rw [← hout]; rfl) hm
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv]
        refine bind_exists (rd_exists_of ?_) (fun _ _ => ⟨_, rfl⟩)
        exact response_done_exists lim ch hC hka h0 _ rest _ _ (q ++ sb rest) m hout
          (fun nn hnn => by
            obtain ⟨htk, hf1, hb1, hhs⟩ := hend ⟨nn, Or.inl hnn⟩
            have hdn : (ref (cltB lim) (q ++ sb rest)).out = .done nn.val := by
              rw [← hout, hnn]; rfl
            obtain ⟨k, v, hfk⟩ := first_of_done _ _ _ (Or.inl hdn)
            have hks : settledAt (cltB lim) (q ++ sb rest) = k := settledAt_some hfk
            have hkH : k ≤ buffer.val.length := by
              obtain ⟨h1, h2, -, h4⟩ := (first_some_iff _ _ k v).mp hfk
              have := hHEAD _ (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega))
              have hbl : buffer.val.length = HEAD.val := buffer.property
              omega
            obtain ⟨bytes, hbytes, hbv⟩ := Http1Bridge.part_spec (Array.to_slice buffer) 0#usize filled
            have hbv' : bytes.val = buffer.val.take filled.val := by
              rw [hbv]
              have hbs : (Array.to_slice buffer).val = buffer.val := by simp [Array.to_slice]
              have hc : filled.val ≤ buffer.val.length := by rw [hf1, hks]; exact hkH
              simp only [Http1Bridge.range, hbs, show (0#usize : Usize).val = 0 from rfl, Nat.zero_le,
                hc, and_self, ↓reduceIte, List.drop_zero]
            have hW : sb bytes = (q ++ sb rest).take k := by
              simp only [Http1Bridge.sb, hbv']
              rw [← hks]
              exact hb1
            refine ⟨bytes, k, by simpa using hbytes, hW, (ref_take_ge _ _ k k v hfk (Nat.le_refl _)).1,
              by rw [hW, ← hks]; exact hhs, fun _ => ?_⟩
            rw [hf1, hks]
            have := clt_done (respLim lim) Usize.max ch h0 _ _ hdn
            unfold cltB at hks
            rw [← hks]
            exact this.2.1)
          (by exact hask) hroom h32 hHU

open Http1DecoderRequest in
/-- `response_done` that reports `ResponseHead`: the body starts as `enter`
says, with the whole count budget. -/
theorem response_done_enter {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1))
    (hev : o1.event = some .ResponseHead) :
    d1.config = d.config ∧ d1.server = d.server ∧ d1.trailer_bounds = d.trailer_bounds ∧
      d1.budget = core.num.U64.MAX ∧ Entered d1.response.kind o1 d1 := by
  unfold http1.decoder.Decoder.response_done at h
  invert h
  all_goals first
    | (have hE := enter_eq h
       obtain ⟨-, hc, hs, ht, -, hb, -, -, hk⟩ := enter_entered _ _ _ (by simpa using hstop) h
       refine ⟨hc, hs, ht, hb, ?_⟩
       rw [hE.2.2.1]
       exact hk)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       simp at hev)

open Http1DecoderRequest in
/-- `response_done` from a step with no stop out: `ResponseHead`, or a stop. -/
theorem response_done_answer {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    o1.event = some .ResponseHead ∨ o1.stop ≠ none := by
  unfold http1.decoder.Decoder.response_done at h
  invert h
  all_goals first
    | (obtain ⟨-, -, -, -, -, -, hev1, -, -⟩ := enter_entered _ _ _ (by simpa using hstop) h
       exact Or.inl hev1)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨rfl, rfl⟩ := h
       exact Or.inr (by simp))

open Http1DecoderRequest in
/-- A call of the client's decoder in a head that reports `ResponseHead`
leaves it where `enter` puts it for the head's body kind, with the
configuration, side and trailer bounds it had and the whole count budget. -/
theorem step_response_enter {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (seg : Slice U8) {o : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (hsrv : d.server = false)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) (hev : o.event = some .ResponseHead) :
    d'.config = d.config ∧ d'.server = false ∧ d'.trailer_bounds = d.trailer_bounds ∧
      d'.budget = core.num.U64.MAX ∧ Entered d'.response.kind o d' := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  rw [Http1DecoderBody.bind_eq_ok] at hh
  obtain ⟨rest, _, h1⟩ := hh
  rw [Http1DecoderBody.bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    simp at hev
  · rw [Http1DecoderBody.bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    obtain ⟨k1, k2, k3, -⟩ := scan_keeps _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [Http1DecoderBody.bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hk : d3.config = d.config ∧ d3.server = d.server ∧ d3.trailer_bounds = d.trailer_bounds := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; subst hd3; exact ⟨k1, k2, k3⟩)
    simp only [lift, Std.bind_ok] at h4
    rw [Http1DecoderBody.bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨-, -, rfl⟩ := h5
      simp at hev
    · split at h5
      · rename_i hs'
        exact absurd (hk.2.1.symm.trans hs') (by rw [hsrv]; simp)
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        obtain ⟨c1, c2, c3, c4, c5⟩ := response_done_enter _ _ _ _ rfl hdone hev
        exact ⟨c1.trans hk.1, by rw [c2, hk.2.1, hsrv], c3.trans hk.2.2, c4, c5⟩

open Http1DecoderRequest in
/-- A call of the client's decoder in a head answers nothing, or
`ResponseHead`, or stops. -/
theorem step_client_answer {HEAD LINES : Usize} (d : http1.decoder.Decoder HEAD LINES)
    (seg : Slice U8) {o : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (hsrv : d.server = false)
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    (o.event = none ∧ o.stop = none) ∨ o.event = some .ResponseHead ∨ o.stop ≠ none := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  rw [Http1DecoderBody.bind_eq_ok] at hh
  obtain ⟨rest, _, h1⟩ := hh
  rw [Http1DecoderBody.bind_eq_ok] at h1
  obtain ⟨b, _, h2⟩ := h1
  split at h2
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2
    exact Or.inl ⟨rfl, rfl⟩
  · rw [Http1DecoderBody.bind_eq_ok] at h2
    obtain ⟨⟨⟨found, taken⟩, d2⟩, hscan, h3⟩ := h2
    obtain ⟨-, k2, -, -⟩ := scan_keeps _ _ _ hscan
    simp only [uncurry_apply_pair] at h3
    rw [Http1DecoderBody.bind_eq_ok] at h3
    obtain ⟨d3, hd3, h4⟩ := h3
    have hk : d3.server = d.server := by
      split at hd3 <;> (simp only [Result.ok.injEq] at hd3; subst hd3; exact k2)
    simp only [lift, Std.bind_ok] at h4
    rw [Http1DecoderBody.bind_eq_ok] at h4
    obtain ⟨b1, _, h5⟩ := h4
    split at h5
    · simp only [Result.ok.injEq, Prod.mk.injEq] at h5
      obtain ⟨-, -, rfl⟩ := h5
      exact Or.inl ⟨rfl, rfl⟩
    · split at h5
      · rename_i hs'
        exact absurd (hk.symm.trans hs') (by rw [hsrv]; simp)
      · rw [Http1DecoderBody.bind_eq_ok] at h5
        obtain ⟨⟨d4, o4⟩, hdone, h6⟩ := h5
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at h6
        obtain ⟨-, rfl, rfl⟩ := h6
        exact Or.inr (response_done_answer _ _ _ _ rfl hdone)

open Http1DecoderRequest Http1DecoderRun in
/-- A run exists from a response head for every cut of the rest of the
stream, when the chunked trailer section has an account (`hTP`). -/
theorem response_head_exists {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0) {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (cltB lim) bd)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max) (m : Slice U8) (dB : http1.decoder.Decoder HEAD LINES)
    (hTP : ∀ d1 : http1.decoder.Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = false →
      d1.config = dB.config → d1.budget = core.num.U64.MAX →
      d1.trailer_bounds = dB.trailer_bounds →
      ∃ b : BodyLimits, b.maxContent = d1.budget.val ∧
        Nonempty (Http1DecoderChunked.TrailerPart b d1)) :
    ∀ (n : Nat) (d : http1.decoder.Decoder HEAD LINES) q (held : List U8)
      (segs : List (List U8)),
      2 * (held.length + (segs.map List.length).sum) + segs.length ≤ n →
      HeadAt S d q → d.server = false → d.config = dB.config →
      d.trailer_bounds = dB.trailer_bounds → http1.head.asked m = ok d.asked →
      held.length < Usize.max → (∀ x ∈ segs, x.length < Usize.max) →
      ∃ outs d', Runs d false held segs outs d'
  | 0, d, q, held, segs, hn, _, _, _, _, _, _, _ => by
    have h1 : held = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : segs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2
    exact ⟨[], d, Feed.Feeds.idle d⟩
  | n + 1, d, q, held, segs, hn, hd, hsrv, hcfg, htb, hask, hl0, hls => by
    by_cases hh : held = []
    · subst hh
      cases segs with
      | nil => exact ⟨[], d, Feed.Feeds.idle d⟩
      | cons seg segs =>
        obtain ⟨outs, d', hf⟩ := response_head_exists lim ch hC hka h0 S hroom h32 hHU m dB hTP
          n d q seg segs (by simp only [List.length_nil, List.map_cons, List.sum_cons,
            List.length_cons] at hn; omega) hd hsrv hcfg htb hask (hls seg (List.mem_cons_self ..))
          (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        exact ⟨outs, d', Feed.Feeds.arrive hf⟩
    · have hle : held.length ≤ Usize.max := by omega
      have hv : (Slice.from held hle).val = held := Slice.from_val held hle
      obtain ⟨o, d1, hc⟩ := step_client_ok lim ch hC hka h0 S hroom h32 hHU d q hd hsrv m hask
        (Slice.from held hle) (by rw [hv]; exact hl0)
      obtain ⟨hmo, hset⟩ := step_response_head lim ch hC hka h0 S hroom h32 hHU d q hd hsrv m hask
        _ (by rw [hv]; exact hh) (by rw [hv]; exact hl0) hc
      cases hso : stopped o with
      | true => exact ⟨_, _, Feed.Feeds.stop (Or.inl hh) hv hc hso⟩
      | false =>
        have hst : o.stop = none := by simpa [stopped] using hso
        by_cases hq : o.event = none
        · have hm : (ref (cltB lim) (q ++ sb (Slice.from held hle))).out = .more := by
            apply Classical.byContradiction
            intro hnm
            rcases (hset hnm).1 with h | ⟨e, h⟩ <;> rw [hq] at h <;> cases h
          obtain ⟨-, -, htk, hd', hsrv', hask'⟩ := hmo hm
          obtain ⟨hcfg', -, htb'⟩ := step_head_keeps d _ hd.state hc
          have hdrop : held.drop (took o) = [] := by
            rw [List.drop_eq_nil_iff, took, htk, hv]
          have hag : again o = false := by simp [again, hq]
          have hpos : 0 < held.length := List.length_pos_iff.mpr hh
          obtain ⟨outs, d', hf⟩ := response_head_exists lim ch hC hka h0 S hroom h32 hHU m dB hTP
            n d1 _ [] segs (by simp only [List.length_nil] at hn ⊢; omega) hd'
            (by rw [hsrv']; exact hsrv) (by rw [hcfg']; exact hcfg) (htb'.trans htb)
            (by rw [hask']; exact hask) (by simp; omega) hls
          rw [← hag, ← hdrop] at hf
          exact ⟨_, _, Feed.Feeds.step (Or.inl hh) hv hc hso hf⟩
        · rcases step_client_answer d _ hd.state hsrv hc with h | hev | h
          · exact absurd h.1 hq
          · obtain ⟨e1, e2, e3, e4, e6⟩ := step_response_enter d _ hd.state hsrv hc hev
            have hhl : (held.drop (took o)).length ≤ Usize.max := by simp; omega
            have hsg : ∀ g ∈ segs, g.length ≤ Usize.max := fun g hg => by
              have := hls g hg; omega
            have hbody : ∃ outs d', Runs d1 (again o) (held.drop (took o)) segs outs d' := by
              generalize hrk : d1.response.kind = rk at e6
              cases rk <;> simp only [Entered] at e6
              · rw [hst] at e6; cases e6
              · rw [hst] at e6; cases e6
              · rw [hst] at e6; cases e6
              · obtain ⟨hcs, hline, -⟩ := e6
                obtain ⟨b, hbm, ⟨TP⟩⟩ := hTP d1 hcs e2 (e1.trans hcfg) e4 (e3.trans htb)
                exact (Http1DecoderChunked.chunked_runs b d1 TP hcs hline hbm _ _ _ hhl hsg).1
              · exact (until_close_runs d1 e6.1 _ _ _ hhl hsg).1
              · rename_i len
                rcases e6 with ⟨-, h0'⟩ | ⟨h0', hls', -⟩
                · rw [hst] at h0'; cases h0'
                · exact (length_runs d1 len (by omega) hls' _ _ _ hhl hsg).1
            obtain ⟨outs, d', hf⟩ := hbody
            exact ⟨_, _, Feed.Feeds.step (Or.inl hh) hv hc hso hf⟩
          · exact absurd hst h

open Http1DecoderRun in
/-- A run of the client's decoder made by `Decoder::client` after
`response(asked)` exists for every cut of the stream into segments, given an
account of the chunked trailer section (`hTP`, the trailer lane's). -/
theorem response_exists {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0)
    (d0 d : http1.decoder.Decoder HEAD LINES) (m : Slice U8) (asked : http1.head.Asked)
    (hask : http1.head.asked m = ok asked)
    (hresp : http1.decoder.Decoder.impl.response d0 asked = ok d)
    (hsrv : d0.server = false)
    (hbnd : http1.decoder.bounds d0.config.limits false true = ok d0.head_bounds)
    (hfits : Http1BridgeDecoder.Fits d0.config.limits false HEAD.val LINES.val)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (hT : d0.config.limits.max_target.val = lim.maxTarget)
    (hM : d0.config.limits.max_method.val = lim.maxMethod)
    (hH : d0.config.limits.max_header.val = lim.maxHeader)
    (hTP : ∀ d1 : http1.decoder.Decoder HEAD LINES, d1.state = .ChunkSize → d1.server = false →
      d1.config = d0.config → d1.budget = core.num.U64.MAX →
      d1.trailer_bounds = d0.trailer_bounds →
      ∃ b : BodyLimits, b.maxContent = d1.budget.val ∧
        Nonempty (Http1DecoderChunked.TrailerPart b d1))
    (segs : List (List U8)) (hsegs : ∀ x ∈ segs, x.length < Usize.max) :
    ∃ outs d', Runs d false [] segs outs d' := by
  have hL := bounds_capacity d0.config.limits false true d0.head_bounds HEAD.val LINES.val
    hfits hbnd
  obtain ⟨h1, -, h3, -, -, -⟩ := hfits
  have hU : 4294967295 ≤ Usize.max := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hB := bounds_shape d0.config.limits false true d0.head_bounds hbnd
  have heq := lbOf_client d0.config.limits d0.head_bounds lim hbnd (by omega) hT hM hH
  have S := scanSpec_tracks d0.head_bounds hB hL
  rw [heq] at S
  obtain ⟨hd, hs, hc, hak⟩ := response_headAt S d0 d asked rfl hresp
  have htb : d.trailer_bounds = d0.trailer_bounds := by
    unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at hresp
    rw [bind_ok_iff] at hresp
    obtain ⟨st, -, hresp⟩ := hresp
    simp only [Result.ok.injEq] at hresp
    subst hresp
    rfl
  have hroom : respMax lim ≤ HEAD.val := by unfold respMax; omega
  exact response_head_exists lim ch hC hka h0 S hroom (by omega) hHU m d0 hTP _ d [] [] segs
    (le_refl _) hd (by rw [hs]; exact hsrv) hc htb (by rw [hak]; exact hask) (by simp; omega) hsegs

end Http1Rfc

#print axioms Http1Rfc.respFold_exists
#print axioms Http1Rfc.response_done_exists
#print axioms Http1Rfc.step_client_ok
#print axioms Http1Rfc.step_response_enter
#print axioms Http1Rfc.step_client_answer
#print axioms Http1Rfc.response_head_exists
#print axioms Http1Rfc.response_exists
