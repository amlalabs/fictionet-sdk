import Http1TrailerPart.Returns

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1BridgeDecoder (Decoder Step)
open Http1Spec Http1Spec.Ref Http1Spec.Ref.ChunkedFacts
open Http1BridgeLinesFacts Http1BridgeLinesModel Http1BridgeLines
open Http1Bridge (sb)
open Http1DecoderRun Http1DecoderChunks Http1DecoderChunked
open Http1Rfc.TrailerOctets Http1TrailerScanner

namespace Http1TrailerPart

set_option autoImplicit false

variable {HEAD LINES : Usize} {b : BodyLimits} {d0 : Decoder HEAD LINES}

/-- A call in the trailer section: what `TrailerPart.move` asks. -/
theorem move (hc : Layout b d0) (d : Decoder HEAD LINES) (T P C : List U8) (x : Slice U8)
    (out : Step) (hS : Same d0 d) (hs : d.state = .Trailers) (hT : TAt b d0 d T)
    (hk : out.consumed.val ≤ x.length) (hev : out.event = none) (hstop : out.stop = none)
    (hfr : ∀ y, fr (some b) [] (specBytes (P ++ x.val.take out.consumed.val) ++ y) =
      .trailer (specBytes C) (specBytes T ++ y)) :
    ∃ d1 o1, http1.decoder.Decoder.advance d x out = ok (false, d1, o1) ∧ Same d d1 ∧ Within x o1 ∧
      (stopped o1 = true → StopOk b d0.server (Report b d0) P C x.val o1 d1) ∧
      (stopped o1 = false → o1.event = none ∧ took o1 = x.length ∧ d1.state = .Trailers ∧
        ∃ T', TAt b d0 d1 T' ∧ ∀ y, fr (some b) [] (specBytes (P ++ x.val) ++ y) =
          .trailer (specBytes C) (specBytes T' ++ y)) := by
  rw [advance_trailers d x out hs]
  rw [Http1DecoderBody.trailers_eq]
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec x out.consumed
  rw [hrest, bind_ok]
  by_cases hemp : rest.val = []
  · -- nothing of the segment is left: the call takes nothing more
    have he : core.slice.Slice.is_empty rest = ok true := by
      simp [core.slice.Slice.is_empty, hemp]
    rw [he, bind_ok]
    simp only [↓reduceIte]
    have hkx : out.consumed.val = x.length := by
      have := congrArg List.length hrv
      rw [hemp] at this
      simp at this
      simp only [Slice.length] at hk ⊢; omega
    refine ⟨d, out, rfl, Same.refl d, ⟨hk, by simp [hev]⟩, fun h => by simp [stopped, hstop] at h, fun _ =>
      ⟨hev, hkx, hs, T, hT, fun y => ?_⟩⟩
    rw [← hfr y, hkx, List.take_of_length_le (by simp [Slice.length])]
  · have he : core.slice.Slice.is_empty rest = ok false := by
      simp [core.slice.Slice.is_empty, hemp]
    rw [he, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨found, taken, d1, hscan, small, d2, hd2, ⟨sc, rows, buffer, filled, buffered, origin, hd2e⟩,
      bytes, hbytes, hoct, hmore, hset⟩ := scan_tr hc d T hS hT x out.consumed rest hrv
    have h2 : (if d.buffered then ok d1 else ok { d1 with origin := out.consumed } :
        Result (Decoder HEAD LINES)) = ok d2 := by
      rw [hd2]; split <;> rfl
    rw [hscan]
    simp only [bind_ok, Std.uncurry_apply_pair]
    rw [h2, bind_ok]
    simp only [lift, bind_ok]
    have hbytes' : (if d2.buffered = true then http1.class.part d2.buffer.to_slice 0#usize d2.filled
        else ok rest) = ok bytes := by simpa [lift] using hbytes
    rw [hbytes', bind_ok]
    have hTB : d.trailer_bounds = d0.trailer_bounds := hS.2.2.2
    have hS2 : Same d d2 := by rw [hd2e]; exact Same.refl d
    have hsrv : d2.server = d0.server := hS2.2.1.trans hS.2.1
    have hcfg : d2.config = d0.config := hS2.1.trans hS.1
    have hck2 : d2.check = d.check := by rw [hd2e]
    have hst2 : d2.state = d.state := by rw [hd2e]
    have hTrun : trailerRun d0.server b (specBytes C) (specBytes T) = .more (specBytes C) :=
      hT.1 _
    have hTW : (specBytes T ++ sb rest).take T.length = specBytes T := by
      rw [List.take_append_of_le_length (by rw [Http1DecoderChunks.sb_length])]
      rw [List.take_of_length_le (by rw [Http1DecoderChunks.sb_length])]
    have hrl : rest.val.length + out.consumed.val = x.val.length := by
      rw [hrv, List.length_drop]; simp only [Slice.length] at hk; omega
    have hHD : HEAD.val ≤ 4294967295 := hc.fits.2.2.2.1
    have hmx : 4294967295 ≤ Usize.max := Http1BridgeLines.max_ge
    have hHm := usize_le HEAD
    have hx := Http1BridgeLines.len_le x
    have within : (core.num.Usize.wrapping_add out.consumed taken).val ≤ x.length := by
      rw [Http1Bridge.wadd_val _ _ (by omega)]
      simp only [Slice.length]
      omega
    by_cases hm : (ref (TB d0) (specBytes T ++ sb rest)).out = .more
    · -- the section goes on past the segment
      obtain ⟨rfl, htk, hbuf2, hfill2, hbuf2v, hsbW, htr⟩ := hmore hm
      obtain ⟨s, hrel, hwf, hready⟩ := htr
      obtain ⟨ls, t, hsp, hpos, hline, hph, hls, -⟩ :=
        (abs_iff (TB d0) (specBytes T ++ sb rest) s).mp hready.1
      have hWl : (specBytes T ++ sb rest).length = T.length + rest.val.length := by
        simp
      have hnd : NoDec (TB d0) (specBytes T ++ sb rest) (specBytes T ++ sb rest).length :=
        hready.2.1
      have hWH := tr_room hc _ _ le_rfl hnd
      have hbl : bytes.val.length = (specBytes T ++ sb rest).length := by
        rw [← Http1BridgeLines.sb_length, hsbW]
      have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by
        rw [hsbW, hpos, List.take_length]; exact hsp
      have hline' : s.line = s.pos - t.length := by rw [hline, hpos]
      obtain ⟨v, hv, -⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
        (by omega) (by omega) (Http1TrailerStop.ready_cr _ _ _ hready)
      have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
        rw [hck2, hsbW]
        rcases hT.2 with ⟨rfl, -, -, hckN⟩ | ⟨-, -, -, -, s0, ls0, t0, hrel0, hwf0, hready0, hsplit0,
          hck0⟩
        · rw [hckN]; exact checkOk_new _ _ _ _ (by omega)
        · obtain ⟨ls0', t0', hsp0, hpos0, hline0, -⟩ :=
            (abs_iff (TB d0) (specBytes T) s0).mp hready0.1
          rw [hsplit0] at hsp0
          simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
          obtain ⟨rfl, rfl⟩ := hsp0
          have hlm := line_mono hsplit0 hsp
          have hTl := Http1DecoderChunks.sb_length T
          have hrl' := Http1BridgeLines.sb_length rest
          simp only [List.length_append] at hlm
          exact checkOk_grow hck0 (List.prefix_append _ _)
            (Http1Rfc.Lines.split_prefix_lines hsplit0 hsp) (by omega) (by omega) (by omega)
            (by omega)
      obtain ⟨flaw, check', hfl, hflv, hck'⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
        hrel bytes (by omega) (by omega) ls t hsplitb hline' hph hls hck
      have hokW : okq (specBytes T ++ sb rest) =
          (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) := by
        simp only [okq, hsp]
      have hflaw : flaw = !okq (specBytes T ++ sb rest) := by
        rw [hflv, hokW]
        cases hb : s.bare
        · simp
        · have := bare_ready hsp hph hready.2.2.2.1 hb (!ls.isEmpty)
          simp [this]
      obtain ⟨htl, hopen⟩ := Http1TrailerStop.stop_more b hc.trailer hc.line _ hm
      have hi : (core.num.Usize.wrapping_add out.consumed taken).val = x.val.length := by
        have h1 : taken.val = rest.val.length := htk
        have h2 : out.consumed.val + taken.val = x.val.length := by omega
        rw [Http1BridgeLines.wadd _ _ (by omega), h2]
      simp only [Http1BridgeLines.all_eq, hv, hfl, bind_ok, Bool.false_and, Bool.or_true,
        Bool.and_false, Bool.or_false, ↓reduceIte, Std.uncurry_apply_pair]
      cases hok : okq (specBytes T ++ sb rest)
      · -- the lines are ruled out: a broken body
        have hf1 : flaw = true := by rw [hflaw, hok]; rfl
        rw [hf1]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq,
          Std.uncurry_apply_pair]
        refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp⟩, fun _ => ⟨rfl, Or.inl ⟨_, rfl, ?_⟩⟩,
          fun h => by simp [stopped] at h⟩
        obtain ⟨r, p, hr, -⟩ := thresholds b _ _ hopen
        have hp : ∀ j, j ≤ (specBytes T ++ sb rest).length →
            tlq b ((specBytes T ++ sb rest).take j) =
              decide ((specBytes T ++ sb rest).length + 1 ≤ j) := by
          intro j hj
          rw [tlq_take_false htl j]; simp; omega
        have hrK : r ≤ (specBytes T ++ sb rest).length := by
          have := hr _ le_rfl
          rw [List.take_length, hok] at this
          simpa using this
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) _ T.length _ r _ hopen
          (by omega) (by rw [hTW]; exact hTrun) hr hp (Or.inl hrK)
        have he : errOf d0.server r ((specBytes T ++ sb rest).length + 1) = .badChunked := by
          unfold errOf; cases d0.server <;> simp <;> omega
        rw [he] at hm4
        exact settles_tr hfr hrv m hm1 (by omega) hm3 hm4
      · -- the section can still end: the call takes the segment and holds it
        have hf0 : flaw = false := by rw [hflaw, hok]; rfl
        rw [hf0]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp [hev]⟩, fun h => by simp [stopped, hstop] at h,
          fun _ => ⟨hev, ?_, by rw [hst2]; exact hs, T ++ rest.val, ⟨fun c => ?_, Or.inr ⟨?_, hbuf2,
            ?_, ?_, s, ls, t, hrel, ?_, ?_, ?_, ?_⟩⟩, fun y => ?_⟩⟩
        · simp only [took]; rw [hi]
        · have hW' : specBytes (T ++ rest.val) = specBytes T ++ sb rest := by
            rw [sb_append]
          obtain ⟨ls', t', hs', hne'⟩ := hopen _ le_rfl
          rw [List.take_length] at hs'
          rw [hW', tr_open d0.server b c _ hs' hne', hok, htl]
          cases d0.server <;> rfl
        · intro h
          exact hemp (List.append_eq_nil_iff.mp h).2
        · simp only [List.length_append]; omega
        · simpa using hbuf2v
        · rw [sb_append]; exact hwf
        · rw [sb_append]; exact hready
        · rw [sb_append]; exact hsp
        · rw [sb_append, ← hsbW]; exact (hck' hf0).1
        · have hx' : x.val = x.val.take out.consumed.val ++ rest.val := by
            rw [hrv, List.take_append_drop]
          conv_lhs => rw [hx']
          rw [← List.append_assoc, sb_append, List.append_assoc, hfr, sb_append,
            List.append_assoc]
    · obtain ⟨hout, W', hW'1, hW'2, hrefW, hstopat, hnonEnd, hEnd⟩ := hset hm
      obtain ⟨s, hrel, hfo, hqs, hposW, hhalt, hstd, hdone⟩ := hstopat
      have hst' : s.started = true := hstd rfl
      have hout' : (ref (TB d0) W').out = outOf found := by rw [hrefW, hout]
      have hTl := Http1DecoderChunks.sb_length T
      have hTW' : W'.take T.length = specBytes T := by
        obtain ⟨u, hu⟩ := hW'2
        rw [← hu, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hW'W : ∀ j, j ≤ W'.length → (specBytes T ++ sb rest).take j = W'.take j := by
        intro j hj
        obtain ⟨u, hu⟩ := hW'1
        rw [← hu, List.take_append_of_le_length hj]
      have hW'l : W'.length ≤ T.length + rest.val.length := by
        have := hW'1.length_le
        simp only [List.length_append, Http1BridgeLines.sb_length] at this
        omega
      have hqs' : T.length ≤ s.pos := by simpa using hqs
      have hrunT : trailerRun d0.server b (specBytes C) (W'.take T.length) = .more (specBytes C) := by
        rw [hTW']; exact hTrun
      have hlb : lbOf false d.trailer_bounds = TB d0 := by rw [hTB]; exact tr_lb hc
      -- the reference breaks the section inside the call where it breaks `W'`
      have hset' : ∀ (m : Nat) (e : RequestError), T.length < m → m ≤ W'.length →
          trailerRun d0.server b (specBytes C) (W'.take (m - 1)) = .more (specBytes C) →
          trailerRun d0.server b (specBytes C) (W'.take m) = .broken (specBytes C) e →
          Settles b d0.server P x.val C e := by
        intro m e h1 h2 h3 h4
        rw [← hW'W _ (by omega)] at h3
        rw [← hW'W _ h2] at h4
        exact settles_tr hfr hrv m h1 (by omega) h3 h4
      by_cases space : (found = .TooLarge ∨ found = .BareLf ∨ found = .BareLfOver) →
          HEAD.val + 4 ≤ Usize.max
      case neg =>
        obtain ⟨bad, full⟩ := Classical.not_imp.mp space
        have small : Usize.max = 4294967295 := by
          rcases Usize.bounds_eq with h | h
          · rw [h, U32.max_eq]
          · rw [h, U64.max_eq] at full
            omega
        have hsb : sb bytes = W' := hnonEnd (by
          rcases bad with rfl | rfl | rfl <;> exact fun _ => ⟨nofun, nofun⟩)
        have inv := (hhalt.2 hst' (by rcases bad with rfl | rfl | rfl <;> simp [outOf])).1
        obtain ⟨ls, t, sp, _, _, _, hls, _⟩ := (abs_iff _ _ _).mp inv.2.1
        have pos : s.pos ≤ bytes.val.length := by
          rw [← Http1BridgeLines.sb_length, hsb]; exact hposW
        have maxBytes := Http1BridgeLines.len_le bytes
        obtain ⟨_, over⟩ := over_returns d2.scanner bytes d.trailer_bounds
        obtain ⟨_, _, flaw⟩ := flaw_returns d2.check d2.scanner d2.rows s hrel bytes
          (by omega) pos ls t (by rw [hsb]; exact sp) hls
        obtain ⟨_, ruled⟩ := ruled_returns d2.scanner d2.rows.list.deref bytes
        rcases bad with rfl | rfl | rfl
        all_goals
          simp only [over, Http1BridgeLines.all_eq, bind_ok, flaw, ruled, Std.uncurry_apply_pair,
            Bool.true_or, Bool.false_or, Bool.and_true, Bool.or_false]
          repeat' first
            | exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp [hev]⟩,
                fun stop => ⟨stop, Or.inr (Or.inr fun room => absurd room full)⟩,
                fun no => by simp [stopped] at no⟩
            | simp only [↓reduceIte, bind_ok, Std.uncurry_apply_pair,
                Http1DecoderBody.give_up_eq, Http1DecoderBody.stop_eq]
            | split
      cases found with
      | More => exact absurd (by rw [← hout]; rfl) hm
      | Start f => exact absurd hout' (fun h => ref_not_start _ _ _ W' (flawOf f) h)
      | EndOver n => exact absurd hout' (fun h => Http1TrailerStop.no_doneOver W' n.val h)
      | End n =>
        obtain ⟨htk, hpre1, hpre2, hbufn⟩ := hEnd n rfl
        have hob : (ref (TB d0) W').out = .done n.val := hout'
        obtain ⟨hn2, hnW, ls, hspn, hne, hfields, hWn1, hopen1, htl1⟩ :=
          Http1TrailerStop.stop_done b hc.trailer hc.line W' n.val hob
        obtain ⟨hl1, hph1, hd1, hb1⟩ := hhalt.1 n.val (Or.inl rfl)
        dsimp only at hl1 hph1 hd1 hb1
        have hpn : s.pos = n.val := hdone n.val (Or.inl rfl)
        have hWn : (specBytes T ++ sb rest).take n.val = W'.take n.val := hW'W _ hnW
        have hWl' : n.val ≤ (specBytes T ++ sb rest).length := le_trans hnW hW'1.length_le
        have hbn : (sb bytes).take n.val = W'.take n.val := by
          obtain ⟨u, hu⟩ := hpre1
          rw [← hu, List.take_left' (by rw [List.length_take]; omega), hWn]
        have hbl : n.val ≤ bytes.val.length := by
          have := hpre1.length_le
          rw [Http1BridgeLines.sb_length, List.length_take] at this; omega
        have hjn : W'.take n.val = joinLines ls ++ [bCR, bLF] := by
          rw [(split_shape _ _ _ hspn).1, joinLines_app]
          simp [joinLines, CRLF]
        have hlfl : ∀ l ∈ ls, bLF ∉ l := fun l hl =>
          (split_shape _ _ _ hspn).2.2 l (List.mem_append_left _ hl)
        -- one octet before: the lines and the CR of the empty line
        have hq1 : split (W'.take (n.val - 1)) = some (ls, [bCR]) := by
          rw [hWn1, split_snoc, Http1Rfc.Lines.split_joinLines ls hlfl,
            splitStep_other _ _ _ (by decide)]
          rfl
        have hok1 : okq (W'.take (n.val - 1)) = trailerLinesOk false ls := by
          simp only [okq, hq1, trailerTailOk]
          simp
        have hrun1 : ∀ c, trailerRun d0.server b c (W'.take (n.val - 1)) =
            runOf d0.server (trailerLinesOk false ls) false c := by
          intro c
          rw [tr_open d0.server b c _ hq1 hne, hok1, htl1]
        have htlj : tooLarge b (joinLines ls) = false := by
          rw [← tlq_end ls hne hlfl, ← hWn1]; exact htl1
        have hrunn : ∀ c, trailerRun d0.server b c (W'.take n.val) =
            trailerRun d0.server b c (W'.take n.val ++ []) := fun c => by rw [List.append_nil]
        have hTn : T.length < n.val := by
          by_contra hcn
          have hTn' : T.length = n.val := by omega
          have h1 := hrunT
          rw [hTn', hrunn, Http1Rfc.TrailerRef.trailerRun_split_end d0.server b _ _ hspn hne []]
            at h1
          revert h1
          cases d0.server <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
            (try split) <;> (try split) <;> simp
        have hnd : NoDec (TB d0) W' (n.val - 1) := by
          obtain ⟨kk, v, hf⟩ := Http1Rfc.first_of_done _ _ n.val (Or.inl hob)
          obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ _ kk v).mp hf
          have hv : v = .done n.val := by
            have := hob; rw [Http1Rfc.Lines.ref_some hf] at this; exact this
          rw [hv] at h3
          have := Http1Rfc.verdictAt_done_len _ _ _ (Or.inl h3)
          rw [List.length_take] at this
          intro i hi1 hi2; exact h4 i hi1 (by omega)
        have hnH : n.val ≤ HEAD.val := by
          have := tr_room hc W' (n.val - 1) (by omega) hnd; omega
        have hrowsS : s.rows = (placed (TB d0) ls).2.map (fun p => rowM p.1 p.2) := by
          have := congrArg (fun r => r.2.2) hfo
          simp only [foundOf, refRows] at this
          rw [this, hfields]
        obtain ⟨hcount, hrows⟩ := rows_end d2.scanner d2.rows s hrel d0.server _ _ ls hrowsS
        obtain ⟨hc1, hc2⟩ := check_end hT hW'2 hspn (by omega)
        rw [← hck2] at hc1 hc2
        obtain ⟨flaw, check', hfl, hflv⟩ := trailer_flaw_end d0.server _ _ d2.check d2.scanner
          d2.rows s hrel bytes (by omega) (by omega) ls (by rw [hpn, hbn, hjn]) hrowsS
          (by omega) hph1 hd1 hb1 hc1 hc2
        obtain ⟨_, hv⟩ := over_returns d2.scanner bytes d.trailer_bounds
        simp only [Http1BridgeLines.all_eq, hv, hfl, Bool.or_true, ↓reduceIte, bind_ok,
          Std.uncurry_apply_pair, Bool.false_or]
        cases hlo : trailerLinesOk false ls
        · -- a line is no field line or continuation: a broken body
          rw [hflv, hlo]
          simp only [Bool.not_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok, Http1DecoderBody.stop_eq, Std.uncurry_apply_pair]
          obtain ⟨r, -, hr, -⟩ := thresholds b W' (n.val - 1) hopen1
          have hrK : r ≤ n.val - 1 := by
            have := hr (n.val - 1) le_rfl
            rw [hok1, hlo] at this; simpa using this
          have hp : ∀ j, j ≤ n.val - 1 → tlq b (W'.take j) = decide (n.val ≤ j) := by
            intro j hj
            have := tlq_take_false htl1 j
            rw [List.take_take, Nat.min_eq_left hj] at this
            rw [this]; simp; omega
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length
            (n.val - 1) r n.val hopen1 (by omega) hrunT hr hp (Or.inl hrK)
          have he : errOf d0.server r n.val = .badChunked := by
            cases d0.server
            · rw [errOf_client, decide_eq_true (by omega)]; rfl
            · rw [errOf_server, decide_eq_true (by omega)]; rfl
          rw [he] at hm4
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp⟩,
            fun _ => stop_broken .BadChunked rfl rfl (hset' m _ hm1 (by omega) hm3 hm4),
            fun h => by simp [stopped] at h⟩
        · -- the section ends: its fields
          rw [hflv, hlo]
          simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, bind_ok]
          have hfill : d2.buffered = true → d2.filled = n := fun h =>
            UScalar.eq_of_val_eq (hbufn h).1
          obtain ⟨b4, i2, a, a1, count, a2, sect, he1, he2, hb4, hcont, hread⟩ :=
            Http1TrailerEnd.end_branch d2 rest bytes n ls hbytes hfill hbl hnH (by omega)
              (by rw [hbn]; exact hspn) hne hlo hcount hrows
          simp only [lift, Http1BridgeLines.all_eq, bind_ok] at he1 he2
          rw [hbytes', bind_ok] at he1
          rw [he1, bind_ok]
          simp only [Std.uncurry_apply_pair]
          rw [he2, bind_ok]
          simp only [Std.uncurry_apply_pair]
          have hm1 : trailerRun d0.server b (specBytes C) (W'.take (n.val - 1)) =
              .more (specBytes C) := by
            rw [hrun1, hlo]; cases d0.server <;> rfl
          have hrn : trailerRun d0.server b (specBytes C) (W'.take n.val) =
              (if d0.server then
                (if hasFoldB ls then .broken (specBytes C) .obsFold
                else if tooLarge b (joinLines ls) then .broken (specBytes C) .trailerTooLarge
                else match parseFieldsStrict ls with
                  | some ts => .done (specBytes C) ts []
                  | none => .broken (specBytes C) .badChunked)
              else
                (match parseFieldsFold ls with
                | some ts => if tooLarge b (joinLines ls) then .broken (specBytes C) .trailerTooLarge
                    else .done (specBytes C) ts []
                | none => .broken (specBytes C) .badChunked)) := by
            rw [hrunn, Http1Rfc.TrailerRef.trailerRun_split_end d0.server b _ _ hspn hne []]
            rfl
          have hS2a : d2.after = d0.after := hS2.2.2.1.trans hS.2.2.1
          cases hcs : sect.continuation
          · -- the end of the body
            obtain ⟨tr, hparse, hcnt, bytes', hb', hrr⟩ := hread hcs
            have hsv' : d2.server = d0.server := hsrv
            have hdone : trailerRun d0.server b (specBytes C) (W'.take n.val) =
                .done (specBytes C) tr [] := by
              rw [hrn]
              rw [hcs, hsv'] at hcont
              rw [hsv'] at hparse
              cases hsv : d0.server
              · rw [hsv] at hparse
                simp only [Bool.false_eq_true, ↓reduceIte] at hparse ⊢
                rw [hparse, htlj]; rfl
              · rw [hsv] at hparse hcont
                simp only [↓reduceIte, Bool.true_and] at hparse hcont ⊢
                rw [← hcont, htlj, hparse]; rfl
            have htkx : taken.val ≤ rest.val.length := by omega
            have hi' : (core.num.Usize.wrapping_add out.consumed taken).val =
                out.consumed.val + taken.val := by
              rw [Http1BridgeLines.wadd _ _ (by omega)]
            simp only [↓reduceIte, Http1DecoderBody.stop_eq, bind_ok, Std.uncurry_apply_pair,
              Bool.false_eq_true]
            refine ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp⟩, fun _ => ⟨rfl, Or.inr (Or.inr fun _ =>
              ⟨rfl, by rw [hS2a], tr, ⟨hcnt, fun xs hxs k hk => ?_⟩, ?_⟩)⟩,
              fun h => by simp [stopped] at h⟩
            · rw [Http1DecoderBody.octets_eq]
              dsimp only
              cases hb4v : b4
              · have hd2b := hb4 hb4v
                have ho := hoct xs hxs
                rw [Http1DecoderBody.octets_eq] at ho
                rw [hd2b] at ho hbytes'
                simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at ho hbytes'
                rw [hb4v] at hb'
                simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hb'
                subst hbytes' hb'
                exact ⟨_, ho, hrr k hk⟩
              · rw [hb4v] at hb'
                simp only [↓reduceIte] at hb' ⊢
                exact ⟨bytes', hb', hrr k hk⟩
            · simp only [took]
              rw [hi', List.take_add, ← hrv, ← List.append_assoc, chunked_tr hfr, sb_append]
              have : specBytes (rest.val.take taken.val) = (sb rest).take taken.val := by
                simp [sb, specBytes, List.map_take]
              rw [this]
              rw [show specBytes T ++ (sb rest).take taken.val =
                  (specBytes T ++ sb rest).take n.val by
                have hTl' := Http1DecoderChunks.sb_length T
                rw [List.take_append,
                  List.take_of_length_le (show (specBytes T).length ≤ n.val by omega), hTl']
                congr 2; omega]
              rw [hWn]
              exact hdone
          · -- an obs-fold: a server refuses it
            have hfo' : d0.server = true ∧ hasFoldB ls = true := by
              rw [hcs, hsrv] at hcont
              simpa using hcont.symm
            have hbr : trailerRun d0.server b (specBytes C) (W'.take n.val) =
                .broken (specBytes C) .obsFold := by
              rw [hrn, hfo'.1, hfo'.2]; rfl
            simp only [↓reduceIte, Http1DecoderBody.stop_eq, bind_ok, Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp⟩,
              fun _ => stop_broken .ObsFold rfl rfl
                (hset' n.val _ hTn hnW (by rw [show n.val - 1 = n.val - 1 from rfl]; exact hm1) hbr),
              fun h => by simp [stopped] at h⟩

      | TooLarge =>
        have margin := space (Or.inl rfl)
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨K, hK, hKW, hopenK, htlK, hndp, hendok, hcrlt⟩ :=
          Http1TrailerStop.stop_tooLarge b hc.trailer hc.line W' s hout' hhalt hst' hposW
        obtain ⟨hinv0, hbcl, -, -⟩ := hhalt.2 hst' (Or.inl rfl)
        dsimp only [outOf] at hinv0 hbcl
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpH : s.pos ≤ HEAD.val := by
          have := tr_room hc W' (s.pos - 1) (by omega) hndp; omega
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls hndp hendok b
          hc.trailer hc.line K hK (by omega)
        rw [← hvv] at hp
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
          hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
        have hvK : v.val ≤ K := by
          have := hp K le_rfl; rw [htlK] at this; simpa using this
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopenK s.pos (by omega)
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        simp only [Http1BridgeLines.all_eq, hv, hfl, bind_ok, Bool.true_or, Bool.or_false,
          Bool.and_true, ↓reduceIte, Std.uncurry_apply_pair]
        have hKp : K ≤ s.pos + 1 := by rcases hK with h | ⟨h, -⟩ <;> omega
        cases hfw : flaw
        · -- the lines can still be a section's: the limits are passed first
          have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
              false := by rw [← hflv, hfw]
          have hok : okq (W'.take s.pos) = true := by
            simp only [okq, hsp]
            revert h0
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          have hb0 : s.bare = false := by
            revert h0; cases s.bare <;> simp
          have hKp' : K = s.pos := by
            rcases hK with h | ⟨h, hbph, -⟩
            · exact h
            · exfalso
              unfold PhaseOk at hph; rw [hbph] at hph
              rw [hph.1] at hb0; cases hb0
          subst hKp'
          obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopenK
          have hrK : s.pos < r := by
            have := hr s.pos le_rfl; rw [hok] at this; simpa using this
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length s.pos r
            v.val hopenK hqs' hrunT hr hp (Or.inr hvK)
          have he : errOf d0.server r v.val = .trailerTooLarge := by
            unfold errOf; cases d0.server <;> simp <;> omega
          rw [he] at hm4
          have hS' := hset' m _ hm1 (by omega) hm3 hm4
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          cases hsv2 : d2.server
          · have hsv : d0.server = false := hsrv.symm.trans hsv2
            simp only [Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.give_up_eq, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp [hev]⟩,
              fun _ => stop_give_up hsv hev rfl hS', fun h => by simp [stopped] at h⟩
          · simp only [↓reduceIte, Http1DecoderBody.stop_eq, bind_ok, Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
              fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
        · -- the lines are ruled out too: which came first decides
          have hKx : K = s.pos ∨ (K = s.pos + 1 ∧ s.phase = .bare ∧
              ((sb bytes).take s.pos).getLast? = some bCR ∧
              ∃ x, (sb bytes)[s.pos]? = some x ∧ x ≠ bLF ∧ x ≠ bCR) := by
            rw [hsb]
            rcases hK with h | ⟨h1, h2, h3, -, h5⟩
            · exact Or.inl h
            · exact Or.inr ⟨h1, h2, h3, h5⟩
          obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
            bytes (by omega) (by omega) ls t hsplitb hline hph hls hne K hKx (by omega)
          rw [hsb] at hrr'
          obtain ⟨m, hm1, hm2, hm3, hm4⟩ := break_at d0.server (specBytes C) W' T.length K r'.val
            v.val hopenK (by omega) hrunT hrr' hp (Or.inr hvK)
          have hS' := hset' m _ hm1 (by omega) hm3 hm4
          simp only [hr', bind_ok]
          cases hsv2 : d2.server
          · have hsv : d0.server = false := hsrv.symm.trans hsv2
            rw [hsv, errOf_client] at hS'
            have hdv' : decide (r' ≤ v) = decide (r'.val ≤ v.val) := by simp
            rw [hdv']
            cases hdv : decide (r'.val ≤ v.val)
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.give_up_eq,
                bind_ok, Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp [hev]⟩,
                fun _ => stop_give_up hsv hev rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
          · have hsv : d0.server = true := hsrv.symm.trans hsv2
            rw [hsv, errOf_server] at hS'
            have hdv' : decide (r' < v) = decide (r'.val < v.val) := by simp
            rw [hdv']
            cases hdv : decide (r'.val < v.val)
            · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                fun _ => stop_broken .TrailerTooLarge rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
            · simp only [hdv, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                Std.uncurry_apply_pair] at hS' ⊢
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                fun h => by simp [stopped] at h⟩
      | BareLf =>
        have margin := space (Or.inr (Or.inl rfl))
        have hob : (ref (TB d0) W').out = .bareLF := hout'
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨hlf, hopen, hndp, hendok, ⟨ls0, t0, hsp0, hcrl⟩, hcrlt, hsrvb, hclib⟩ :=
          Http1TrailerStop.stop_bare b hc.trailer hc.line W' s (Or.inl hob)
            (by rw [hob]; exact hhalt) hst' hposW (by rw [hob]; exact hfo)
        obtain ⟨hinv0, hbcl, hlfc, -⟩ := hhalt.2 hst' (Or.inr (Or.inl rfl))
        dsimp only [outOf] at hinv0 hbcl hlfc
        have hphc : s.phase ≠ .cr := (hlfc (Or.inl rfl)).2
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        rw [hsp] at hsp0
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
        obtain ⟨rfl, rfl⟩ := hsp0
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpl : s.pos < W'.length := (List.getElem?_eq_some_iff.mp hlf).1
        have hpH : s.pos < HEAD.val := tr_room hc W' s.pos (by omega) hndp
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls
          (Http1TrailerStop.noDec_mono _ hndp (by omega)) hendok b hc.trailer hc.line s.pos
          (Or.inl rfl) (by omega)
        rw [← hvv] at hp
        have hvle : v.val ≠ Usize.max → v.val ≤ s.pos := by
          intro hvm
          rw [hvv] at hvm ⊢
          exact over_le _ W' s (by omega) (Http1TrailerScanner.length_le s (by omega) hcrlt)
            (fun _ _ ho => lone_cr hsp hposW hline hph hphc hlf hbcl ho) hvm
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopen s.pos le_rfl
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        have hvmx : (v = core.num.Usize.MAX) ↔ v.val = Usize.max := by
          rw [Http1BridgeLines.usize_eq, Http1BridgeLines.max_val]
        -- with the flaw found, where the lines are ruled out
        have hruled : ∀ flaw, (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) ||
            s.bare) = flaw → flaw = true → okq (W'.take s.pos) = false := by
          intro flaw hflv hft
          rw [hft] at hflv
          simp only [okq, hsp]
          cases hb : s.bare
          · rw [hb] at hflv; revert hflv
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          · rw [bare_tail hph hb hphc (fun hpb hl => by
              have hl' : (W'.take s.pos).getLast? = some bCR := by
                rw [(split_shape _ _ _ hsp).1,
                  List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hl)]
                exact hl
              rcases hbcl hpb hl' with h | ⟨x, hx, hxl, -⟩
              · omega
              · rw [hlf] at hx; exact absurd (Option.some.inj hx).symm hxl) (!ls.isEmpty)]
            simp
        have htl1 : d0.server = true → tlq b (W'.take (s.pos + 1)) = false := by
          intro hsv
          cases h : tlq b (W'.take (s.pos + 1))
          · rfl
          · have := (hsrvb hsv).mpr h; rw [hob] at this; cases this
        obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopen
        by_cases hvm : v = core.num.Usize.MAX
        · -- no limit passed before the LF: the LF rules the lines out
          have hvm' : v.val = Usize.max := hvmx.mp hvm
          simp only [hv, hvm, bne_self_eq_false, Bool.and_false, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, bind_ok, Std.uncurry_apply_pair,
            Http1DecoderBody.stop_eq]
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
            v.val hopen hlf hsp hcrl hqs' hrunT hr hp
          have he : errOf d0.server (min r (s.pos + 1))
              (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                else s.pos + 2) = .badChunked := by
            rw [ite_f (by omega)]
            cases hsv : d0.server
            · have hle : min r (s.pos + 1) ≤
                  (if tlq b (W'.take (s.pos + 1)) = true then s.pos + 1 else s.pos + 2) := by
                split <;> omega
              rw [errOf_client, decide_eq_true hle]; rfl
            · rw [errOf_server, htl1 hsv]; simp
          rw [he] at hm4
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, rfl, rfl, rfl⟩, ⟨within, by simp⟩,
            fun _ => stop_broken .BadChunked rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
            fun h => by simp [stopped] at h⟩
        · have hvm' : v.val ≠ Usize.max := fun h => hvm (hvmx.mpr h)
          have hvp := hvle hvm'
          have hbne : (v != core.num.Usize.MAX) = true := by simpa using hvm
          obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
            hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
          simp only [Http1BridgeLines.all_eq, hv, hbne, hfl, Bool.and_true, Bool.or_false,
            Bool.false_or, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]
          cases hfw : flaw
          · -- the lines can still be a section's: the limits were passed first
            have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
                false := by rw [← hflv, hfw]
            have hok : okq (W'.take s.pos) = true := by
              simp only [okq, hsp]
              revert h0
              cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
            have hrK : s.pos < r := by
              have := hr s.pos le_rfl; rw [hok] at this; simpa using this
            obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
              v.val hopen hlf hsp hcrl hqs' hrunT hr hp
            have he : errOf d0.server (min r (s.pos + 1))
                (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                  else s.pos + 2) = .trailerTooLarge := by
              rw [ite_t hvp]
              cases d0.server
              · rw [errOf_client]; simp; omega
              · rw [errOf_server]; simp; omega
            rw [he] at hm4
            have hS' := hset' mm _ hm1 (by omega) hm3 hm4
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
            cases hsv2 : d2.server
            · have hsv : d0.server = false := hsrv.symm.trans hsv2
              simp only [Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.give_up_eq, bind_ok,
                Std.uncurry_apply_pair]
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp [hev]⟩,
                fun _ => stop_give_up hsv hev rfl hS', fun h => by simp [stopped] at h⟩
            · simp only [↓reduceIte, Http1DecoderBody.stop_eq, bind_ok, Std.uncurry_apply_pair]
              exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
          · -- both: which came first decides
            obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
              bytes (by omega) (by omega) ls t hsplitb hline hph hls hne s.pos (Or.inl rfl)
              (by omega)
            rw [hsb] at hrr'
            obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos
              r'.val v.val hopen hlf hsp hcrl hqs' hrunT hrr' hp
            rw [ite_t hvp] at hm4
            have hS' := hset' mm _ hm1 (by omega) hm3 hm4
            simp only [hr', bind_ok]
            cases hsv2 : d2.server
            · have hsv : d0.server = false := hsrv.symm.trans hsv2
              rw [hsv, errOf_client] at hS'
              have hdv' : decide (r' ≤ v) = decide (min r'.val (s.pos + 1) ≤ v.val) := by
                simp only [decide_eq_decide, UScalar.le_equiv]; omega
              rw [hdv']
              cases hdv : decide (min r'.val (s.pos + 1) ≤ v.val)
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.give_up_eq,
                  bind_ok, Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp [hev]⟩,
                  fun _ => stop_give_up hsv hev rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                  fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
            · have hsv : d0.server = true := hsrv.symm.trans hsv2
              rw [hsv, errOf_server] at hS'
              have hdv' : decide (r' < v) = decide (min r'.val (s.pos + 1) < v.val) := by
                simp only [decide_eq_decide, UScalar.lt_equiv]; omega
              rw [hdv']
              cases hdv : decide (min r'.val (s.pos + 1) < v.val)
              · simp only [hdv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                  fun _ => stop_broken .TrailerTooLarge rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
              · simp only [hdv, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
                  Std.uncurry_apply_pair] at hS' ⊢
                exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
                  fun _ => stop_broken .BadChunked rfl rfl (by rw [hsv]; exact hS'),
                  fun h => by simp [stopped] at h⟩
      | BareLfOver =>
        have margin := space (Or.inr (Or.inr rfl))
        have hob : (ref (TB d0) W').out = .bareLFOver := hout'
        have hsb : sb bytes = W' := hnonEnd (fun n => ⟨nofun, nofun⟩)
        obtain ⟨hlf, hopen, hndp, hendok, ⟨ls0, t0, hsp0, hcrl⟩, hcrlt, hsrvb, hclib⟩ :=
          Http1TrailerStop.stop_bare b hc.trailer hc.line W' s (Or.inr hob)
            (by rw [hob]; exact hhalt) hst' hposW (by rw [hob]; exact hfo)
        obtain ⟨hinv0, hbcl, hlfc, -⟩ := hhalt.2 hst' (Or.inr (Or.inr rfl))
        dsimp only [outOf] at hinv0 hbcl hlfc
        have hphc : s.phase ≠ .cr := (hlfc (Or.inr rfl)).2
        obtain ⟨ls, t, hsp, hposq, hline, hph, hls, -⟩ := (abs_iff _ _ _).mp hinv0.2.1
        rw [hsp] at hsp0
        simp only [Option.some.injEq, Prod.mk.injEq] at hsp0
        obtain ⟨rfl, rfl⟩ := hsp0
        have hpq : (W'.take s.pos).length = s.pos := by rw [List.length_take]; omega
        rw [hpq] at hline
        have hpl : s.pos < W'.length := (List.getElem?_eq_some_iff.mp hlf).1
        have hpH : s.pos < HEAD.val := tr_room hc W' s.pos (by omega) hndp
        have hbl : bytes.val.length = W'.length := by rw [← Http1BridgeLines.sb_length, hsb]
        obtain ⟨v, hv, hvv⟩ := over_at_spec d2.scanner d2.rows s hrel bytes d.trailer_bounds false
          (by omega) (by omega) hcrlt
        rw [hlb, hsb] at hvv
        have hp := Http1TrailerOver.over_at_tl W' s hposW ls t hsp hline hph hls
          (Http1TrailerStop.noDec_mono _ hndp (by omega)) hendok b hc.trailer hc.line s.pos
          (Or.inl rfl) (by omega)
        rw [← hvv] at hp
        have hvle : v.val ≠ Usize.max → v.val ≤ s.pos := by
          intro hvm
          rw [hvv] at hvm ⊢
          exact over_le _ W' s (by omega) (Http1TrailerScanner.length_le s (by omega) hcrlt)
            (fun _ _ ho => lone_cr hsp hposW hline hph hphc hlf hbcl ho) hvm
        have hck : CheckOk (sb bytes) ls s.line s.pos d2.check := by
          rw [hck2, hsb]; exact check_at hT hW'2 hsp hline hqs' hposW (by omega)
        have hsplitb : split ((sb bytes).take s.pos) = some (ls, t) := by rw [hsb]; exact hsp
        have hne : ∀ l ∈ ls, l ≠ [] := by
          obtain ⟨ls', t', hs', hne'⟩ := hopen s.pos le_rfl
          rw [hsp] at hs'
          simp only [Option.some.injEq, Prod.mk.injEq] at hs'
          rw [hs'.1]; exact hne'
        have hvmx : (v = core.num.Usize.MAX) ↔ v.val = Usize.max := by
          rw [Http1BridgeLines.usize_eq, Http1BridgeLines.max_val]
        -- with the flaw found, where the lines are ruled out
        have hruled : ∀ flaw, (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) ||
            s.bare) = flaw → flaw = true → okq (W'.take s.pos) = false := by
          intro flaw hflv hft
          rw [hft] at hflv
          simp only [okq, hsp]
          cases hb : s.bare
          · rw [hb] at hflv; revert hflv
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          · rw [bare_tail hph hb hphc (fun hpb hl => by
              have hl' : (W'.take s.pos).getLast? = some bCR := by
                rw [(split_shape _ _ _ hsp).1,
                  List.getLast?_append_of_ne_nil _ (by intro h; simp [h] at hl)]
                exact hl
              rcases hbcl hpb hl' with h | ⟨x, hx, hxl, -⟩
              · omega
              · rw [hlf] at hx; exact absurd (Option.some.inj hx).symm hxl) (!ls.isEmpty)]
            simp
        have hsv : d0.server = true := by
          cases h : d0.server
          · have := hclib h; rw [hob] at this; cases this
          · rfl
        have hsv2 : d2.server = true := hsrv.trans hsv
        have htl1 : tlq b (W'.take (s.pos + 1)) = true := (hsrvb hsv).mp hob
        obtain ⟨flaw, check', hfl, hflv, -⟩ := trailer_flaw_spec d2.check d2.scanner d2.rows s
          hrel bytes (by omega) (by omega) ls t hsplitb hline hph hls hck
        simp only [Http1BridgeLines.all_eq, hv, hfl, Bool.true_or, Bool.and_true, ↓reduceIte,
          bind_ok, Std.uncurry_apply_pair, hsv2]
        cases hfw : flaw
        · -- the lines can still be a section's: the limits are passed first
          have h0 : (!(trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) || s.bare) =
              false := by rw [← hflv, hfw]
          have hok : okq (W'.take s.pos) = true := by
            simp only [okq, hsp]
            revert h0
            cases (trailerLinesOk false ls && trailerTailOk (!ls.isEmpty) t) <;> simp
          obtain ⟨r, -, hr, -⟩ := thresholds b W' s.pos hopen
          have hrK : s.pos < r := by
            have := hr s.pos le_rfl; rw [hok] at this; simpa using this
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos r
            v.val hopen hlf hsp hcrl hqs' hrunT hr hp
          have he : errOf d0.server (min r (s.pos + 1))
              (if v.val ≤ s.pos then v.val else if tlq b (W'.take (s.pos + 1)) then s.pos + 1
                else s.pos + 2) = .trailerTooLarge := by
            rw [hsv, htl1, errOf_server]
            have hrm : min r (s.pos + 1) = s.pos + 1 := by omega
            rw [hrm]
            by_cases hvp : v.val ≤ s.pos
            · rw [ite_t hvp, decide_eq_false (by omega)]; rfl
            · rw [ite_f hvp]; simp
          rw [he] at hm4
          have hS' := hset' mm _ hm1 (by omega) hm3 hm4
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Http1DecoderBody.stop_eq,
            Std.uncurry_apply_pair]
          exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
            fun _ => stop_broken .TrailerTooLarge rfl rfl hS', fun h => by simp [stopped] at h⟩
        · -- both: which came first decides
          have hno := hruled _ hflv.symm hfw
          obtain ⟨r', hr', hrr'⟩ := Http1TrailerRuled.ruled_out_at_spec d2.scanner d2.rows s hrel
            bytes (by omega) (by omega) ls t hsplitb hline hph hls hne s.pos (Or.inl rfl)
            (by omega)
          rw [hsb] at hrr'
          have hrp : r'.val ≤ s.pos := by
            have := hrr' s.pos le_rfl; rw [hno] at this; simpa using this
          obtain ⟨mm, hm1, hm2, hm3, hm4⟩ := break_lf d0.server (specBytes C) W' T.length s.pos
            r'.val v.val hopen hlf hsp hcrl hqs' hrunT hrr' hp
          rw [htl1, Nat.min_eq_left (by omega)] at hm4
          simp only [hr', bind_ok]
          have hp'' : (if v.val ≤ s.pos then v.val else
              if true = true then s.pos + 1 else s.pos + 2) =
              (if v.val ≤ s.pos then v.val else s.pos + 1) := by simp
          rw [hp''] at hm4
          by_cases hdv : r'.val < (if v.val ≤ s.pos then v.val else s.pos + 1)
          · have hrv : decide (r' < v) = true := by
              simp only [decide_eq_true_eq, UScalar.lt_equiv]
              by_cases hvp : v.val ≤ s.pos
              · rw [ite_t hvp] at hdv; exact hdv
              · omega
            have he : errOf d0.server r'.val (if v.val ≤ s.pos then v.val else s.pos + 1) =
                .badChunked := by
              rw [hsv, errOf_server, decide_eq_true hdv]; rfl
            rw [he] at hm4
            simp only [hrv, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
              fun _ => stop_broken .BadChunked rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
              fun h => by simp [stopped] at h⟩
          · have hrv : decide (r' < v) = false := by
              simp only [decide_eq_false_iff_not, UScalar.lt_equiv]
              by_cases hvp : v.val ≤ s.pos
              · rw [ite_t hvp] at hdv; exact hdv
              · rw [ite_f hvp] at hdv; omega
            have he : errOf d0.server r'.val (if v.val ≤ s.pos then v.val else s.pos + 1) =
                .trailerTooLarge := by
              rw [hsv, errOf_server, decide_eq_false hdv]; rfl
            rw [he] at hm4
            simp only [hrv, Bool.false_eq_true, ↓reduceIte, Http1DecoderBody.stop_eq, bind_ok,
              Std.uncurry_apply_pair]
            exact ⟨_, _, rfl, hS2.trans ⟨rfl, by simp [hsv2], rfl, rfl⟩, ⟨within, by simp⟩,
              fun _ => stop_broken .TrailerTooLarge rfl rfl (hset' mm _ hm1 (by omega) hm3 hm4),
              fun h => by simp [stopped] at h⟩


/-! ## The decoder's account of the trailer section -/

/-- The account `TrailerPart` the decoder has of a chunked body's trailer
section (`decoder.rs` `Decoder::trailers`), for the decoder `d0` that read the
chunked head with these limits. -/
def readerPart (hc : Layout b d0) : TrailerPart b d0 where
  At := TAt b d0
  Done := Report b d0
  start := fun d _ h => tat_start b d0 d h
  more := fun d T _ h c => tat_more b d0 d T h c
  move := fun d T P C x out hS hs hT hk hev hstop hfr =>
    move hc d T P C x out hS hs hT hk hev hstop hfr

def trailerPart (hc : Ctx b d0) : TrailerPart b d0 where
  At := TAt b d0
  Done := TDone b d0
  start := (readerPart hc.layout).start
  more := (readerPart hc.layout).more
  move := by
    intro d T P C x out hS hs hT hk hev hstop hfr
    obtain ⟨d1, o1, run, same, bound, stop, more⟩ := move hc.layout d T P C x out hS hs hT hk hev hstop hfr
    refine ⟨d1, o1, run, same, bound, fun h => ?_, more⟩
    obtain ⟨st, result⟩ := stop h
    exact ⟨st, result.imp_right (Or.imp_right fun report => report hc.head)⟩

/-- A server's call that ends the body ends it as the request reading asks
(`Http1DecoderRequest.ChunkDone`). -/
theorem trailer_done (hc : Ctx b d0) (hsrv : d0.server = true) (P C x : List U8) (o : Step)
    (d1 : Decoder HEAD LINES) (h : (trailerPart hc).Done P C x o d1) :
    Http1DecoderRequest.ChunkDone b P C x o d1 := by
  obtain ⟨hev, -, tr, hR, hrun⟩ := h
  exact ⟨hev, tr, hR, by rw [← hsrv]; exact hrun⟩

/-- A client's call that ends the body ends it as the response reading asks
(`Http1DecoderResponse.RespChunkDone`), with the stop the decoder keeps. -/
theorem trailer_done_client (hc : Ctx b d0) (hsrv : d0.server = false) (P C x : List U8)
    (o : Step) (d1 : Decoder HEAD LINES) (h : (trailerPart hc).Done P C x o d1) :
    Http1DecoderResponse.RespChunkDone b d0.after P C x o d1 := by
  obtain ⟨hev, hst, tr, hR, hrun⟩ := h
  exact ⟨hev, hst, tr, hR, by rw [← hsrv]; exact hrun⟩

/-- Every run of the decoder over a chunked body, from the state `enter`
leaves after a chunked head, the octets after the head cut into segments
anyhow (each shorter than `usize::MAX`): `Http1DecoderChunked.chunked_runs`
with the decoder's own account of the trailer section. A run that does not
stop has taken every octet and the reference reads a body that can still go
on, with the content reported; a run that stops reports a broken body where
the reference first rules it out, with its error, or (a client) gives up on a
body over its limits where the reference first finds it so, or ends the body
with `EndBody` where the reference reads a whole body, the trailer fields
read through `Decoder::fields`. -/
theorem decoder_chunked_runs (d : Decoder HEAD LINES) (hc : Ctx b d) (hs : d.state = .ChunkSize)
    (hline : http1.chunk_line.ChunkLine.new d.budget false = ok d.line)
    (hb : b.maxContent = d.budget.val) (owed : Bool) (held : List U8) (segs : List (List U8))
    (hh : held.length < Usize.max) (hsg : ∀ seg ∈ segs, seg.length < Usize.max) :
    (∃ outs d', Runs d owed held segs outs d') ∧
    ∀ outs d', Runs d owed held segs outs d' →
      ((∀ a ∈ outs, a.2.1.stop = none) ∧ Feed.taken took outs = held ++ segs.flatten ∧
        chunkedRun d.server b (specBytes (held ++ segs.flatten)) =
          .more (specBytes (Feed.gathered contentOf outs))) ∨
      (∃ pre x o y, outs = pre ++ [(x, o, d')] ∧
        Feed.taken took pre ++ x ++ y = held ++ segs.flatten ∧ o.stop.isSome = true ∧
        ((∃ e, o.event = some (.BrokenBody e) ∧ Settles b d.server [] (held ++ segs.flatten)
            (Feed.gathered contentOf outs) (Http1Bridge.Head.requestErr e)) ∨
          (d.server = false ∧ o.event = none ∧ ∃ e, (e = .contentTooLarge ∨ e = .trailerTooLarge) ∧
            Settles b d.server [] (held ++ segs.flatten) (Feed.gathered contentOf outs) e) ∨
          TDone b d (Feed.taken took pre) (Feed.gathered contentOf pre) x o d')) :=
  chunked_runs b d (trailerPart hc) hs hline hb owed held segs hh hsg

end Http1TrailerPart

#print axioms Http1TrailerPart.trailerPart
#print axioms Http1TrailerPart.trailer_done
#print axioms Http1TrailerPart.trailer_done_client
#print axioms Http1TrailerPart.decoder_chunked_runs
