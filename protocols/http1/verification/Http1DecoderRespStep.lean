import Http1DecoderRespDone

/-! # One step of the client's decoder in a response head

`Decoder::step` while the client's decoder is in a head (`State::Head`), on
the octets of a segment, after the head's first octets `q` came in earlier
segments (`HeadAt`, with the client's bounds `cltB`): with `P` the octets of
the head so far, while `ref` of the lines settles nothing in `P` the step
takes the whole segment, reports nothing and stays in the head with `P`;
otherwise it reports `ResponseHead` or `RejectedResponse`, `ResponseHead`
exactly when `P` begins with a head the client reads (`ClientHead`), having
then taken the segment's octets up to the end of the head
(`step_response_head`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- One step of the client's decoder in a response head, on a segment that is
not empty, after the head's first octets `q` came in earlier segments. -/
theorem step_response_head {HEAD LINES : Usize} (lim : Limits) (ch : Choices)
    (hC : StrictClient ch) (hka : ch.honorKeepAlive = true)
    (h0 : ch.emptyLinesBeforeResponse = 0) {bd : http1.lines.Bounds}
    (S : ScanSpec LINES (cltB lim) bd)
    (hroom : respMax lim ≤ HEAD.val) (h32 : respMax lim < 4294967296)
    (hHU : HEAD.val + 2 ≤ Usize.max)
    (d : http1.decoder.Decoder HEAD LINES) (q : Bytes) (hd : HeadAt S d q)
    (hsrv : d.server = false) (m : Slice U8) (hask : http1.head.asked m = ok d.asked)
    (seg : Slice U8) (hseg : seg.val ≠ []) (hmaxlen : seg.val.length < Usize.max)
    {o : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (o, d')) :
    ((ref (cltB lim) (q ++ sb seg)).out = .more →
      o.event = none ∧ o.stop = none ∧ o.consumed.val = seg.val.length ∧
      HeadAt S d' (q ++ sb seg) ∧ d'.server = d.server ∧ d'.asked = d.asked) ∧
    ((ref (cltB lim) (q ++ sb seg)).out ≠ .more →
      (o.event = some .ResponseHead ∨ ∃ e, o.event = some (.RejectedResponse e)) ∧
      (o.event = some .ResponseHead ↔
        ∃ sl fs kind ah, ClientHead lim ch (sb m) (q ++ sb seg) sl fs kind ah) ∧
      (o.event = some .ResponseHead →
        o.consumed.val + q.length = settledAt (cltB lim) (q ++ sb seg) ∧
        ∀ sl fs kind ah, ClientHead lim ch (sb m) (q ++ sb seg) sl fs kind ah →
          ∃ bytes, http1.decoder.Decoder.octets d' seg = ok bytes ∧
            ResponseHeadReads ch bytes d'.response (Array.to_slice d'.rows) sl fs kind ∧
            d'.fields.val = fs.length)) := by
  have hHu : HEAD.val < Usize.max := by omega
  have hHEAD : ∀ w n, n ≤ w.length → NoDec (cltB lim) w n → n < HEAD.val := by
    intro w n hn hd
    have := clt_unsettled_le (respLim lim) Usize.max w n hn hd
    simp only [respLim] at this
    unfold respMax at hroom
    omega
  have hh := step_in_head d seg hd.state h
  unfold http1.decoder.Decoder.head at hh
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hrs : rest = seg := slice_eq (by rw [hrv]; rfl)
  subst hrs
  have hne : core.slice.Slice.is_empty rest = ok false := by
    simp [core.slice.Slice.is_empty]
    exact hseg
  rw [hrest, Std.bind_ok, hne, Std.bind_ok, hd.bounds] at hh
  simp only [Bool.false_eq_true, ↓reduceIte] at hh
  rcases hd.store with ⟨hbuf, rfl, hsi⟩ | ⟨hbuf, hfill, hq, hsi, hqH⟩
  · -- nothing kept: the scanner reads the segment where it is
    obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, buffered, rfl⟩, hmore, hset⟩ :=
      scan_in_place S d rest hbuf hsi hHEAD hmaxlen
    rw [bind_ok_iff] at hh
    obtain ⟨⟨⟨found', taken'⟩, d1'⟩, hscan', hh⟩ := hh
    rw [hscan] at hscan'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hscan'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hscan'
    simp only [uncurry_eq, hbuf, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, lift,
      Http1DecoderBody.usize_wadd_zero] at hh
    rw [List.nil_append]
    by_cases hm : (ref (cltB lim) (sb rest)).out = .more
    · obtain ⟨rfl, htk, hb1, hf1, hbuf1, hinv1⟩ := hmore hm
      simp only [↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
      obtain ⟨rfl, rfl⟩ := hh
      refine ⟨fun _ => ⟨rfl, rfl, htk, ⟨hd.state, hd.bounds, hm, Or.inr
        ⟨hb1, by rw [hf1, sb_length], ?_, hinv1, ?_⟩⟩, rfl, rfl⟩, fun h => absurd hm h⟩
      · simp only at hbuf1 ⊢
        rw [sb_length, hbuf1]
      · have := hHEAD (sb rest) (sb rest).length (Nat.le_refl _) (ref_more_noDec _ _ hm)
        omega
    · obtain ⟨hout, hhs, hb1, htk, -⟩ := hset hm
      have hne : found ≠ .More := fun e => by subst e; exact hm (by rw [← hout]; rfl)
      cases found
      · exact absurd rfl hne
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv] at hh
        rw [bind_ok_iff] at hh
        obtain ⟨⟨d3, o3⟩, hdone, hh⟩ := hh
        simp only [uncurry_eq, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
        obtain ⟨rfl, rfl⟩ := hh
        have hend' : ∀ (f : http1.lines.Found) nn, f = http1.lines.Found.End nn → ∃ bytes k,
            (if buffered then http1.class.part (Array.to_slice buffer) 0#usize filled
              else ok rest) = ok bytes ∧
            sb bytes = (sb rest).take k ∧ ref (cltB lim) ((sb rest).take k) = ref (cltB lim) (sb rest) ∧
            HeadScanned (cltB lim) (sb bytes) sc (Array.to_slice rows) ∧
            (buffered = true → filled.val = nn.val) := by
          intro _ nn _
          simp only at hb1
          refine ⟨rest, (sb rest).length, by rw [hb1]; rfl,
            by rw [List.take_of_length_le (Nat.le_refl _)],
            by rw [List.take_of_length_le (Nat.le_refl _)], hhs, fun hb => by rw [hb1] at hb; cases hb⟩
        have hstep := response_done_step (h := hdone) lim ch hC hka h0 _ rest _ _ (sb rest) m hout
          (hend' _) (by exact hask) hroom h32 hHU
        obtain ⟨hev, hcons, hor, hbuf3, hiff, hreads⟩ := hstep
        refine ⟨fun h => absurd h hm, fun _ => ⟨hev, hiff, fun he => ⟨?_, ?_⟩⟩⟩
        · rw [hcons]
          simp only [List.length_nil, Nat.add_zero]
          obtain ⟨sl, fs, kind, ah, hch⟩ := hiff.mp he
          have hdn := clientHead_done h0 (by omega) hch
          have hdn' := hdn
          rw [← hout] at hdn'
          rw [htk _ (Or.inl hdn')]
          exact ((clt_done (respLim lim) Usize.max ch h0 _ _ hdn).2.1).symm
        · intro sl fs kind ah hch
          obtain ⟨bytes', hb', hrd, hfl⟩ := hreads he sl fs kind ah hch
          refine ⟨bytes', ?_, hrd, hfl⟩
          unfold http1.decoder.Decoder.octets
          cases hbb : d3.buffered
          · simp only [hbb, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hb' ⊢
            rw [hor]
            simp only at hb1 ⊢
            rw [← hb', ← hrest]
          · simp only [hbb, ↓reduceIte] at hb' ⊢
            simp only [lift, Std.bind_ok]
            exact hb'
  · -- the head's first octets are kept: the scanner goes on in the buffer
    obtain ⟨found, taken, d1, hscan, ⟨sc, rows, buffer, filled, rfl⟩, hmore, hset⟩ :=
      scan_buffered S d rest q hbuf hfill hq hsi hd.nodec hHEAD hqH hHu
    rw [bind_ok_iff] at hh
    obtain ⟨⟨⟨found', taken'⟩, d1'⟩, hscan', hh⟩ := hh
    rw [hscan] at hscan'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hscan'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hscan'
    simp only [uncurry_eq, hbuf, ↓reduceIte, Std.bind_ok, lift,
      Http1DecoderBody.usize_wadd_zero] at hh
    by_cases hm : (ref (cltB lim) (q ++ sb rest)).out = .more
    · obtain ⟨rfl, htk, hf1, hbuf1, hinv1⟩ := hmore hm
      simp only [↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
      obtain ⟨rfl, rfl⟩ := hh
      have hq' : (q ++ sb rest).length = q.length + rest.val.length := by
        rw [List.length_append, sb_length]
      refine ⟨fun _ => ⟨rfl, rfl, ?_, ⟨hd.state, hd.bounds, hm, Or.inr
        ⟨rfl, by rw [hq']; exact hf1, by rw [hq']; exact hbuf1, hinv1, ?_⟩⟩, rfl, rfl⟩,
        fun h => absurd hm h⟩
      · exact htk
      · have := hHEAD _ _ (Nat.le_refl _) (ref_more_noDec _ _ hm)
        omega
    · obtain ⟨hout, -, hend, -⟩ := hset hm
      have hne : found ≠ .More := fun e => by subst e; exact hm (by rw [← hout]; rfl)
      cases found
      · exact absurd rfl hne
      all_goals
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hsrv] at hh
        rw [bind_ok_iff] at hh
        obtain ⟨⟨d3, o3⟩, hdone, hh⟩ := hh
        simp only [uncurry_eq, Result.ok.injEq, Prod.mk.injEq, true_and] at hh
        obtain ⟨rfl, rfl⟩ := hh
        refine ⟨fun h => absurd h hm, fun _hm => ?_⟩
        have hstep := response_done_step (h := hdone) lim ch hC hka h0 _ rest _ _ (q ++ sb rest) m hout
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
        obtain ⟨hev, hcons, hor, hbuf3, hiff, hreads⟩ := hstep
        refine ⟨hev, hiff, fun he => ⟨?_, ?_⟩⟩
        · obtain ⟨sl, fs, kind, ah, hch⟩ := hiff.mp he
          have hdn := clientHead_done h0 (by omega) hch
          rw [← hout] at hdn
          obtain ⟨nn, hfe, -⟩ := outOf_done hdn
          rw [hcons]
          exact (hend ⟨nn, Or.inl hfe⟩).1
        · intro sl fs kind ah hch
          obtain ⟨bytes', hb', hrd, hfl⟩ := hreads he sl fs kind ah hch
          refine ⟨bytes', ?_, hrd, hfl⟩
          unfold http1.decoder.Decoder.octets
          cases hbb : d3.buffered
          · exact absurd (hbuf3 rfl) (by simp [hbb])
          · simp only [hbb, ↓reduceIte] at hb' ⊢
            simp only [lift, Std.bind_ok]
            exact hb'

end Http1Rfc

#print axioms Http1Rfc.step_response_head
