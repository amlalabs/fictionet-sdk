import LinkNdEncode.SendLawful

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec Wire CodecMeaning LinkPz LinkNdRun

namespace LinkNdEncode

attribute [local simp] Library.result_branch_ok Library.result_branch_err
  Library.result_residual_same

open LinkNdEncodeInternal

/-- `view.read_loop` from `BetweenSend` checks `sendOpts` and accumulates the exact option octets
into `parser.sum`. -/
theorem view_read_loop_sending (env : ndp.Envelope) (H : ndp.Header) (hdrBytes : Bytes)
    (options : Slice U8) (hroom : hdrBytes.length + options.val.length ≤ MAX) :
    ∀ (k : Nat) (pos : Usize) (start : Usize) (s : ndp.Message ndp.RawReceiver)
      (res : core.result.Result Usize ndp.Error),
    options.val.length - pos.val = k → pos.val ≤ options.val.length →
    BetweenSend env H hdrBytes options pos.val s →
    ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
        start false false res = ok (r, s', ()) ∧
      match r with
      | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
          Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
      | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro pos start s res hk hpos hb
    let piece : fictionet_core.piece.Piece (Slice U8) := ⟨options, pos, Slice.len options⟩
    have hvalid : pieceValidOn options piece := ⟨⟨by scalar_tac, le_refl _⟩, rfl, rfl⟩
    have hheld : CodecMeaning.pieceHeld id piece = options.val.drop pos.val := by
      simp [CodecMeaning.pieceHeld, piece, List.slice, List.take_of_length_le]
    have hsstate : SendState s := ⟨hb.receiver, hb.header_done, hb.ended⟩
    have hfifo := piece_fifo_on options
    obtain ⟨did, s1, p1, hpull, ⟨hv1, hp1_bytes, hp1_end⟩, hfeed⟩ :=
      CodecInputProofs.feed_refines_on _ _ _ _ _ _ SendState send_lawful hfifo s hsstate piece hvalid
    rw [hheld] at hfeed
    have hstep_eq : parse.Feed.Blanket.feed parseInst.BytewiseInst
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 s
        { bytes := options, start := pos, «end» := Slice.len options } = ok (did, s1, p1) := hpull
    -- Helper to close when `s1.out = some (.Err e)`
    have err_out : ∀ e, s1.out = some (.Err e) →
        sendOpts H env.source (options.val.drop pos.val) = none →
        ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
            start false false res = ok (r, s', ()) ∧
          match r with
          | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
              Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
          | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
      intro e he hnone
      refine ⟨.Err e, { s1 with out := none }, ?_, hnone⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext : ndp.Message.Insts.Fictionet_codecParseParseEventError.next rawInst s1 =
          ok (some (.Err e), { s1 with out := none }) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
          core.option.Option.take, he]
      rw [hnext, bind_ok]
      simp only [uncurry_apply_pair, fictionet_core.piece.Piece.impl.start, lift, bind_ok]
      rw [view.read_loop]
      simp
    -- Helper to close when `p1` is empty, `s1.out = none`, `s1.done = false`, `s1.ended = false`, `s1.option_have ≠ 0`
    have cut_out : s1.out = none → s1.done = false → s1.ended = false → s1.header_done = true →
        s1.option_have ≠ 0#usize → CodecMeaning.pieceHeld id p1 = [] →
        sendOpts H env.source (options.val.drop pos.val) = none →
        ∃ r s', view.read_loop parseInst ignoreInst s options 0#usize () options pos (Slice.len options)
            start false false res = ok (r, s', ()) ∧
          match r with
          | .Ok _ => ∃ opts, sendOpts H env.source (options.val.drop pos.val) = some opts ∧
              Holds s'.sum (LinkNdChecksum.pseudoStart env ++ hdrBytes ++ options.val)
          | .Err _ => sendOpts H env.source (options.val.drop pos.val) = none := by
      intro ho hd he hhd hnz hemp hnone
      have hempty_ge : p1.start ≥ p1.end := by
        have h1 : p1.start.val ≤ p1.end.val := hv1.1
        have h2 : p1.end.val ≤ p1.bytes.val.length := hv1.2
        have h3 : (p1.bytes.val.slice p1.start.val p1.end.val).length = 0 := by
          simpa [CodecMeaning.pieceHeld] using congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop] at h3
        scalar_tac
      have hise : fictionet_core.piece.Piece.is_empty parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p1 = ok true := by
        simp [fictionet_core.piece.Piece.is_empty, hempty_ge]
      refine ⟨.Err .Cut, s1, ?_, hnone⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext : ndp.Message.Insts.Fictionet_codecParseParseEventError.next rawInst s1 = ok (none, s1) := by
        have hno : { s1 with out := none, ended := false } = s1 := by cases s1; simp_all
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
          core.option.Option.take, ho, he]
        exact hno
      rw [hnext, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hise, bind_ok]
      have hend : ndp.Message.Insts.Fictionet_codecParseParseEventError.end rawInst s1 = ok (.Err .Cut, s1) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.end, hd, hhd,
          bne_iff_ne.mpr hnz]
      simp only [↓reduceIte, hend, bind_ok, uncurry_apply_pair,
        fictionet_core.piece.Piece.impl.start, lift]
      rw [view.read_loop]
      simp
    -- Now case-split on `options.val.drop pos.val`
    match hdrop : options.val.drop pos.val with
    | [] =>
      rw [hdrop, CodecInputProofs.feed] at hfeed
      obtain ⟨rfl, hemp⟩ := Prod.mk.inj hfeed
      have hempty_ge : p1.start ≥ p1.end := by
        have h1 : p1.start.val ≤ p1.end.val := hv1.1
        have h2 : p1.end.val ≤ p1.bytes.val.length := hv1.2
        have h3 : (p1.bytes.val.slice p1.start.val p1.end.val).length = 0 := by
          simpa [CodecMeaning.pieceHeld] using congrArg List.length hemp
        simp only [List.slice, List.length_take, List.length_drop] at h3
        scalar_tac
      have hise : fictionet_core.piece.Piece.is_empty parse.Borrowed.Insts.CoreConvertAsRefSliceU8 p1 = ok true := by
        simp [fictionet_core.piece.Piece.is_empty, hempty_ge]
      have htake_all : options.val.take pos.val = options.val := by
        have hge : options.val.length ≤ pos.val := List.drop_eq_nil_iff.mp hdrop
        exact List.take_of_length_le hge
      refine ⟨.Ok (core.num.Usize.saturating_add 0#usize p1.start),
          { s with done := true, ended := false }, ?_,
          ⟨[], by rw [sendOpts.eq_def], by simpa [htake_all] using hb.sum⟩⟩
      rw [view.read_loop]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep_eq, bind_ok]
      simp only [uncurry_apply_pair]
      have hnext1 : ndp.Message.Insts.Fictionet_codecParseParseEventError.next rawInst s = ok (none, s) := by
        have hno : { s with out := none, ended := false } = s := by
          have ho' := hb.out; have he' := hb.ended; cases s; simp_all
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
          core.option.Option.take, hb.out, hb.ended]
        exact hno
      rw [hnext1, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hise, bind_ok]
      have hend : ndp.Message.Insts.Fictionet_codecParseParseEventError.end rawInst s =
          ok (.Ok (), { s with done := true, ended := true }) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.end,
          hb.done, hb.header_done, hb.have0, hb.sending]
      have hnext2 : ndp.Message.Insts.Fictionet_codecParseParseEventError.next rawInst
          { s with done := true, ended := true } =
          ok (some (.Ok (.Last .End)), { s with done := true, ended := false }) := by
        simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
          core.option.Option.take, hb.out]
      have hshow : ndp.Message.Insts.Fictionet_codecParseParseEventError.show rawInst ignoreInst
          { s with done := true, ended := false } .End
          { input := options, fed := 0#usize,
            «at» := { start := start, «end» := core.num.Usize.saturating_add 0#usize p1.start } } () =
          ok () :=
        show_ignore_ok { s with done := true, ended := false } .End
          { input := options, fed := 0#usize,
            «at» := { start := start, «end» := core.num.Usize.saturating_add 0#usize p1.start } }
          (fun _ h => by simp at h)
      simp only [↓reduceIte, hend, bind_ok, uncurry_apply_pair, hnext2,
        fictionet_core.piece.Piece.impl.start, lift, parse.Fed.is_last, parse.Fed.found, hshow]
      rw [view.read_loop]
      simp
    | [t] =>
      rw [hdrop] at err_out cut_out
      have hnone : sendOpts H env.source [t] = none := by rw [sendOpts.eq_def]
      have hroom1 : s.total.val < MAX := by
        have hlen := congrArg List.length hdrop
        simp only [List.length_drop, List.length_singleton] at hlen
        rw [hb.total]; omega
      have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
      rw [hb.envelope, hb.header] at hst
      by_cases hc : t.val = 1 ∧ env.source = 0#u128 ∧ LinkNdOptionRead.solicits H = true
      · have hst' : ndp.option_started s.envelope.source s.header t = ok (.Err .SourceLinkLayer) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err rawInst s t .SourceLinkLayer
          hb.done hb.out hb.header_done hb.have0 hroom1 hst'
        have hcf := codec_feed_err_at s hsstate [] t [] s t1 .SourceLinkLayer rfl hb.done hb.out hb1 hout1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
        exact err_out .SourceLinkLayer hout1 hnone
      · have hst' : ndp.option_started s.envelope.source s.header t =
            ok (.Ok (LinkNdOptionRead.startedOf t)) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, ht1, hk1⟩ := LinkNdRun.byte_kind rawInst s t _ hb.done hb.out hb.header_done
          hb.have0 hroom1 hst'
        have hcf := feed_snoc_eq [] t s s (afterKind s t t1 (LinkNdOptionRead.startedOf t)) hsstate
          rfl (by simp [hb.done, hb.out]) hk1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, hemp⟩ := Prod.mk.inj hfeed
        exact cut_out (by simp [afterKind, counted, hb.out]) (by simp [afterKind, counted, hb.done])
          (by simp [afterKind, counted, hb.ended]) (by simp [afterKind, counted, hb.header_done])
          (by simp [afterKind, counted]) hemp.symm hnone
    | t :: u :: rest =>
      rw [hdrop] at err_out cut_out
      have hlen_drop : pos.val + (rest.length + 2) = options.val.length := by
        have := congrArg List.length hdrop; simp at this; omega
      have hroom1 : s.total.val < MAX := by rw [hb.total]; omega
      have hst := LinkNdOptionRead.option_started_spec s.envelope.source s.header t
      rw [hb.envelope, hb.header] at hst
      by_cases hc : t.val = 1 ∧ env.source = 0#u128 ∧ LinkNdOptionRead.solicits H = true
      · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
          rw [sendOpts.eq_def]; simp [hc]
        have hst' : ndp.option_started s.envelope.source s.header t = ok (.Err .SourceLinkLayer) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, hb1, hout1⟩ := LinkNdDriveBytes.byte_kind_err rawInst s t .SourceLinkLayer
          hb.done hb.out hb.header_done hb.have0 hroom1 hst'
        have hcf := codec_feed_err_at s hsstate [] t (u :: rest) s t1 .SourceLinkLayer rfl hb.done hb.out hb1 hout1
        rw [hdrop] at hfeed
        simp only [List.nil_append] at hcf
        rw [hcf] at hfeed
        obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
        exact err_out .SourceLinkLayer hout1 hnone
      · have hst' : ndp.option_started s.envelope.source s.header t =
            ok (.Ok (LinkNdOptionRead.startedOf t)) := by
          rw [hb.envelope, hb.header, hst]; simp [hc]
        obtain ⟨t1, ht1, hk1⟩ := LinkNdRun.byte_kind rawInst s t _ hb.done hb.out hb.header_done
          hb.have0 hroom1 hst'
        set a1 := afterKind s t t1 (LinkNdOptionRead.startedOf t)
        have ha1_feed : LinkNdRun.feed rawInst s [t] = ok a1 := by
          rw [LinkNdRun.feed_cons, hk1, bind_ok, LinkNdRun.feed_nil]
        have hroom2 : a1.total.val < MAX := by show t1.val < MAX; rw [ht1, hb.total]; omega
        by_cases hfit : s.total.val + 8 * u.val ≤ Usize.max
        · obtain ⟨rz, hrz, hrz_err, hrz_ok⟩ :=
            option_sized_sending_spec H (LinkNdOptionRead.startedOf t) s.total t u hfit
          by_cases hbadlen : u.val = 0 ∨ ¬ LinkNdFacts.LengthForm t.val u.val
          · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
              rw [sendOpts.eq_def]
              simp only [hc, ↓reduceIte]
              rcases hbadlen with hu0 | hnlf
              · simp [hu0]
              · by_cases hu0 : u.val = 0
                · simp [hu0]
                · by_cases hgt : 8 * u.val - 2 > rest.length
                  · simp [hu0, hgt]
                  · simp only [hu0, hgt, ↓reduceIte]
                    suffices hfalse : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ = false by
                      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
                    cases hB : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ with
                    | false => rfl
                    | true =>
                      exfalso; apply hnlf
                      have hok := (optionSenderOkB_iff _).mp hB
                      refine ⟨?_, ?_⟩
                      · rintro (h1 | h2 | h5)
                        · exact (hok.2.2.2.2.1 (Or.inl h1)).1
                        · exact (hok.2.2.2.2.1 (Or.inr h2)).1
                        · exact (hok.2.2.2.2.2.2.2 h5).1
                      · intro h3; exact (hok.2.2.2.2.2.1 h3).1
            have hrz' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Err .OptionLength) := by
              simpa [a1, afterKind, counted, hb.sending, hb.header, hrz_err hbadlen] using hrz
            obtain ⟨t2, hb2, hout2⟩ := LinkNdDriveBytes.byte_length_err rawInst a1 u t .OptionLength
              hb.done hb.out hb.header_done rfl rfl hroom2 hrz'
            have hcf := codec_feed_err_at s hsstate [t] u rest a1 t2 .OptionLength ha1_feed hb.done hb.out hb2 hout2
            rw [hdrop] at hfeed
            simp only [List.cons_append, List.nil_append] at hcf
            rw [hcf] at hfeed
            obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
            exact err_out .OptionLength hout2 hnone
          · push Not at hbadlen
            obtain ⟨hu0, hlf⟩ := hbadlen
            obtain ⟨sized, size, hrz_ok_eq, hsize_val, hsp⟩ := hrz_ok hu0 hlf
            rw [hrz_ok_eq] at hrz
            have hrz' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Ok (sized, size)) := by
              simpa [a1, afterKind, counted, hb.sending, hb.header] using hrz
            have hbig8 : 8 ≤ size.val := by omega
            obtain ⟨f0, hf0⟩ := LinkNdRun.body_spec sized
            obtain ⟨t2, ht2, hu2⟩ := LinkNdRun.byte_length rawInst a1 u t sized size f0
              hb.done hb.out hb.header_done rfl rfl hroom2 hrz' hbig8 hf0
            set a2 := afterLength a1 u t2 sized size f0
            have ha2_feed : LinkNdRun.feed rawInst s [t, u] = ok a2 := by
              rw [LinkNdRun.feed_cons, hk1, bind_ok, LinkNdRun.feed_cons, hu2, bind_ok, LinkNdRun.feed_nil]
            by_cases htrunc : 8 * u.val - 2 > rest.length
            · have hnone : sendOpts H env.source (t :: u :: rest) = none := by
                rw [sendOpts.eq_def]; simp [hc, hu0, htrunc]
              have ha2_done : a2.done = false := hb.done
              have ha2_out : a2.out = none := hb.out
              have hopen := feed_open_eq [t, u] s hsstate a2 ha2_feed (by simp [ha2_done, ha2_out])
              have ha2_state : SendState a2 := ⟨hb.receiver, hb.header_done, hb.ended⟩
              have hcat : t :: u :: rest = [t, u] ++ rest := rfl
              rw [hdrop, hcat, CodecInputProofs.feed_cut, hopen] at hfeed
              simp only [↓reduceIte] at hfeed
              have hfok : LinkNdDriveBytes.FieldsOk a2.option a2.option_fields := by
                show LinkNdDriveBytes.FieldsOk sized f0
                exact LinkNdDriveBytes.fields_body_ok sized f0 hf0
              have h2v : (2#usize : Usize).val = 2 := rfl
              have ht2_val : t2.val = s.total.val + 2 := by
                simp only [a1, afterKind, counted] at ht2; omega
              have htr := feed_body_trunc rest a2 ha2_state ha2_done ha2_out
                (by show 2 ≤ (2#usize : Usize).val; omega)
                (by show (2#usize : Usize).val + rest.length < size.val; omega)
                (by show t2.val + rest.length ≤ MAX; rw [ht2_val, hb.total]; omega) hfok
              have hs1_state : SendState s1 := by
                have hpres : ∀ l x, SendState x →
                    SendState (CodecInputProofs.feed (fun z => z.done || z.out.isSome) sendByte x l).1 := by
                  intro l; induction l with
                  | nil => intro x hx; exact hx
                  | cons b bs ihb =>
                    intro x hx; simp only [CodecInputProofs.feed]
                    split_ifs
                    · exact hx
                    · exact ihb _ (sendByte_spec x hx b).2
                have := hpres rest a2 ha2_state
                rw [hfeed] at this; exact this
              have htr' : (∃ e, s1.out = some (.Err e)) ∨
                  (CodecMeaning.pieceHeld id p1 = [] ∧ s1.done = false ∧ s1.out = none ∧ s1.option_have ≠ 0#usize) := by
                have htr2 := htr
                generalize hfx : CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte a2 rest = res at htr2 hfeed
                cases hfeed
                exact htr2
              rcases htr' with ⟨e, he⟩ | ⟨hemp, hd1, ho1, hnz⟩
              · exact err_out e he hnone
              · exact cut_out ho1 hd1 hs1_state.2.2 hs1_state.2.1 hnz hemp hnone
            · have hbody_le : 8 * u.val - 2 ≤ rest.length := by omega
              let body := rest.take (8 * u.val - 2)
              let tail := rest.drop (8 * u.val - 2)
              have hblen : body.length = 8 * u.val - 2 := by simp [body]; omega
              obtain ⟨fl, hfl, hflv⟩ := optFixedLen_spec sized
              have h30 : fl.val ≤ 30 := by
                cases sized <;> simp [optFixedLen] at hflv <;> omega
              have hfl_le_body : fl.val ≤ body.length := by
                rw [hblen, hflv]
                cases sized with
                | SourceLinkLayer _ =>
                  have : u.val = 1 := by
                    have h1 : t.val = 1 := by
                      by_contra hne
                      have hne2 : t.val ≠ 2 ∧ t.val ≠ 3 ∧ t.val ≠ 4 ∧ t.val ≠ 5 := by
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        constructor; · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                        · intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp
                      simp [LinkNdOptionRead.startedOf, hne, hne2.1, hne2.2.1, hne2.2.2.1, hne2.2.2.2, LinkNdOptionRead.Spanned] at hsp
                    simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
                      Link.Nd.optPrefixInfo, Link.Nd.optMtu, h1] using hlf
                  simp [optFixedLen]; omega
                | TargetLinkLayer _ => simp [optFixedLen]; omega
                | PrefixInformation _ =>
                  have h3 : t.val = 3 := by
                    by_contra hne
                    have hne' : t.val ≠ 1 ∧ t.val ≠ 2 ∧ t.val ≠ 4 ∧ t.val ≠ 5 := by
                      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; simp [LinkNdOptionRead.startedOf, h, LinkNdOptionRead.Spanned] at hsp)
                    simp [LinkNdOptionRead.startedOf, hne, hne'.1, hne'.2.1, hne'.2.2.1, hne'.2.2.2, LinkNdOptionRead.Spanned] at hsp
                  have : u.val = 4 := by
                    simpa [LinkNdFacts.LengthForm, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
                      Link.Nd.optPrefixInfo, Link.Nd.optMtu, h3] using hlf
                  simp [optFixedLen]; omega
                | RedirectedHeader _ => simp [optFixedLen]; omega
                | Mtu _ => simp [optFixedLen]; omega
                | Unknown _ _ => simp [optFixedLen]
              let fields : Slice U8 := Slice.from (body.take fl.val) (by
                have := options.property
                have : (body.take fl.val).length ≤ options.val.length := by
                  simp [body]; omega
                omega)
              have hfields_val : fields.val = body.take fl.val := Slice.from_val _ _
              have hwhole_iff := whole_sending_iff t u sized s.total body hu0 hlf
                (by simpa [hsize_val] using hsp) hblen fields (by rw [hfields_val, hflv])
              let rawOpt : Link.Nd.RawOption := ⟨t.val, u.val, body.map Link.ofWire⟩
              cases hokB : optionSenderOkB rawOpt with
              | false =>
                have hnone : sendOpts H env.source (t :: u :: rest) = none := by
                  rw [sendOpts.eq_def]
                  simp only [hc, hu0, htrunc, ↓reduceIte]
                  change (if optionSenderOkB rawOpt then _ else none) = none
                  simp [hokB]
                have hnot_ok : ¬ Link.Nd.optionSenderOk rawOpt := by
                  intro h; have := (optionSenderOkB_iff rawOpt).mpr h; rw [hokB] at this; exact Bool.noConfusion this
                obtain ⟨ow, how⟩ := LinkNdRun.option_whole_returns sized fields true
                have hnot_some_ok : ∀ f, ow ≠ some (.Ok f) := by
                  intro f hf; subst hf; exact hnot_ok (hwhole_iff.mp ⟨f, how⟩)
                have hfl_pos : 0 < fl.val := by
                  by_contra h0
                  have hfl0 : fl.val = 0 := by omega
                  have hszU : ∃ k' sp, sized = .Unknown k' sp := by
                    cases sized <;> simp [optFixedLen] at hflv <;> try omega
                    exact ⟨_, _, rfl⟩
                  obtain ⟨k', sp, rfl⟩ := hszU
                  exact hnot_some_ok (.Unknown k' sp) (by
                    have : ndp.option_fixed.whole (.Unknown k' sp) fields true = ok (some (.Ok (.Unknown k' sp))) := rfl
                    rw [this, ok.injEq] at how; exact how.symm)
                have hsome_err : ∃ e, ow = some (.Err e) := by
                  cases ow with
                  | some r =>
                    cases r with
                    | Ok f => exact absurd rfl (hnot_some_ok f)
                    | Err e => exact ⟨e, rfl⟩
                  | none =>
                    -- `whole` returns `none` only when `fields.val.length < fl.val`, impossible!
                    exfalso
                    have hflen_eq : fields.val.length = fl.val := by rw [hfields_val, List.length_take]; omega
                    cases sized with
                    | SourceLinkLayer _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp [h6, ndp.option_fixed.link] at how
                    | TargetLinkLayer _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.LinkBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp [h6, ndp.option_fixed.link] at how
                    | PrefixInformation _ =>
                      have h30' : ¬ fields.val.length < 30 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.PrefixBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (30#usize : Usize).val = 30 from rfl] at how
                      simp only [h30', ↓reduceIte, bind_ok] at how
                      change (do let r1 ← ndp.option_fixed.prefix _ true; ok (some r1)) = _ at how
                      simp only [ndp.option_fixed.prefix, ↓reduceIte] at how
                      obtain ⟨r, hr⟩ := LinkNdSender.sent_prefix_total _
                      rw [hr, bind_ok] at how
                      cases r with
                      | Ok u => cases u; simp [lift, Pz.u32_get] at how
                      | Err e => simp [Library.result_branch_err, Library.result_residual_same] at how
                    | RedirectedHeader sp =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.RedirectBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp only [h6, ↓reduceIte, bind_ok] at how
                      change (do
                        let r1 ← ndp.option_fixed.redirect _ true
                        match r1 with
                        | core.result.Result.Ok _ => ok (some (core.result.Result.Ok (ndp.NdOption.RedirectedHeader sp)))
                        | core.result.Result.Err error => ok (some (core.result.Result.Err error))) = _ at how
                      simp only [ndp.option_fixed.redirect, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok] at how
                      split_ifs at how <;> simp at how
                    | Mtu _ =>
                      have h6 : ¬ fields.val.length < 6 := by simp [optFixedLen] at hflv; omega
                      unfold ndp.option_fixed.whole at how; dsimp only at how
                      rw [ndp.option_fixed.MtuBody.read_from_prefix_eq, LinkNdFixed.read_pad,
                        show (6#usize : Usize).val = 6 from rfl] at how
                      simp only [h6, ↓reduceIte, bind_ok] at how
                      change (do let r1 ← ndp.option_fixed.mtu _ true; ok (some r1)) = _ at how
                      simp only [ndp.option_fixed.mtu, ↓reduceIte, Pz.u16_get, Pz.u32_get, bind_ok] at how
                      split_ifs at how <;> simp at how
                    | Unknown _ _ =>
                      simp [ndp.option_fixed.whole] at how
                obtain ⟨e, hew⟩ := hsome_err
                rw [hew] at how
                obtain ⟨t_err, rem', hcf, hto⟩ := feed_body_whole_err s hsstate t u body tail
                  (LinkNdOptionRead.startedOf t) sized size fl fields e hb.done hb.out hb.have0
                  (by rw [hb.total]; omega) hst'
                  (by simpa [hb.sending, hb.header] using hrz) hbig8 (by omega) hfl h30
                  hfl_le_body hfl_pos hfields_val (by simpa [hb.sending] using how)
                rw [hdrop, show rest = body ++ tail from (List.take_append_drop _ _).symm, hcf] at hfeed
                obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
                exact err_out e hto hnone
              | true =>
                obtain ⟨found, hfound⟩ := hwhole_iff.mpr ((optionSenderOkB_iff rawOpt).mp hokB)
                have hblen_pos : 0 < body.length := by omega
                have h1 := LinkNdRun.take_snoc body (size.val - 3) (by omega)
                rw [show size.val - 3 + 1 = size.val - 2 by omega, List.take_of_length_le (by omega)] at h1
                set init := body.take (size.val - 3)
                set last := body.getD (size.val - 3) 0#u8
                have hinit : init.length + 3 = size.val := by simp [init]; omega
                have hfields_init : fields.val = (init ++ [last]).take fl.val := by rw [← h1, hfields_val]
                obtain ⟨v, r_v, f2, hfv_feed, hvd, hvo, hvhd, hvh2, hvsz, hvtot, hvrec, hvhdr, hvsnd, hvenv, hvsum, hfb, hrg⟩ :=
                  LinkNdDriveBytes.feed_upto_last rawInst s t u last init (LinkNdOptionRead.startedOf t)
                    sized found size fl fields hb.done hb.out hb.header_done hb.have0 (by rw [hb.total]; omega)
                    hst' (by simpa [hb.sending, hb.header] using hrz) hbig8 hinit hfl (by omega)
                    hfields_init (by simpa [hb.sending] using hfound)
                obtain ⟨t_end, ht_end, hfo⟩ := LinkNdRun.feed_option rawInst s t u last init
                  (LinkNdOptionRead.startedOf t) sized found found size fl true fields
                  hb.done hb.out hb.header_done hb.have0 (by rw [hb.total]; omega)
                  hst' (by simpa [hb.sending, hb.header] using hrz) hbig8 hinit hfl (by omega)
                  hfields_init (by simpa [hb.sending] using hfound) (by simp [ndp.delivered, hb.receiver])
                obtain ⟨t_b, ht_b, hlast_ok⟩ := LinkNdRun.byte_body_last rawInst v last r_v f2 found true
                  hvd hvo hvhd hvh2 hvsz (by rw [hvtot, hb.total]; omega) hfb
                  (by rw [hrg]; simp [ndp.delivered, hvrec, hb.receiver])
                obtain ⟨sum_opt, hsum_opt⟩ : ∃ sum_opt, sum_opt = (t :: u :: (init ++ [last])).foldl ibyte s.sum :=
                  ⟨_, rfl⟩
                set s_opt := { s with
                  sum := sum_opt
                  total := t_end
                  option := found
                  option_have := 0#usize
                  option_size := size
                  option_start := s.total
                  option_fields := .Ignore
                  out := some (.Ok (.More (.Option found))) }
                have hlast_eq : LinkNdRun.mbyte rawInst v last = ok s_opt := by
                  have hcat : t :: u :: (init ++ [last]) = (t :: u :: init) ++ [last] := by simp
                  have hfo_split : LinkNdRun.feed rawInst s (t :: u :: (init ++ [last])) = LinkNdRun.mbyte rawInst v last := by
                    rw [hcat, LinkNdRun.feed_append, hfv_feed, bind_ok, LinkNdRun.feed_cons]
                    cases LinkNdRun.mbyte rawInst v last <;> simp [LinkNdRun.feed_nil]
                  rw [← hfo_split, hfo]
                  simp only [s_opt, hsum_opt, ↓reduceIte]
                have hcf_opt : CodecInputProofs.feed (fun x => x.done || x.out.isSome) sendByte s (t :: u :: rest) =
                    (s_opt, tail) := by
                  have hcat : t :: u :: rest = ((t :: u :: init) ++ [last]) ++ tail := by
                    rw [show rest = body ++ tail from (List.take_append_drop _ _).symm, h1]; simp
                  rw [hcat, CodecInputProofs.feed_cut,
                    feed_snoc_eq (t :: u :: init) last s v s_opt hsstate hfv_feed (by simp [hvd, hvo]) hlast_eq]
                  simp only [↓reduceIte]
                  exact CodecInputProofs.feed_full _ _ s_opt tail (by simp [s_opt])
                rw [hdrop, hcf_opt] at hfeed
                obtain ⟨rfl, hp1_held⟩ := Prod.mk.inj hfeed
                -- `p1` has `p1.bytes = options`, `p1.end = options.len`, and `p1.start.val = pos.val + size.val`!
                have hp1_start : p1.start.val = pos.val + size.val := by
                  have hlen_p1 : (CodecMeaning.pieceHeld id p1).length = tail.length :=
                    congrArg List.length hp1_held.symm
                  simp only [CodecMeaning.pieceHeld, hp1_bytes, hp1_end, List.slice,
                    List.length_take, List.length_drop, tail, id_eq] at hlen_p1
                  have hlen_opt : (Slice.len options).val = options.val.length := rfl
                  have h1' : p1.start.val ≤ options.val.length := by
                    have := hv1.1; rw [hp1_end, hlen_opt] at this; exact this
                  rw [hlen_opt] at hlen_p1
                  omega
                set s_next := { s_opt with out := none }
                have hopt_bytes : t :: u :: (init ++ [last]) = options.val.slice pos.val (pos.val + size.val) := by
                  have h1' : options.val.drop pos.val = (t :: u :: body) ++ tail := by
                    rw [hdrop, show rest = body ++ tail from (List.take_append_drop _ _).symm]; rfl
                  have htake_eq := congrArg (List.take size.val) h1'
                  have hlen_tub : (t :: u :: body).length = size.val := by simp [hblen, hsize_val]; omega
                  rw [List.take_append_of_le_length (by omega),
                    List.take_of_length_le (show (t :: u :: body).length ≤ size.val by omega)] at htake_eq
                  rw [← h1]
                  have hslice : options.val.slice pos.val (pos.val + size.val) = (options.val.drop pos.val).take size.val := by
                    simp [List.slice]
                  rw [hslice, htake_eq]
                have htake_next : options.val.take p1.start.val =
                    options.val.take pos.val ++ (t :: u :: (init ++ [last])) := by
                  rw [hp1_start, hopt_bytes]
                  have h1' := (List.take_append_drop pos.val (options.val.take (pos.val + size.val))).symm
                  rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take] at h1'
                  simpa [List.slice] using h1'
                have hb_next : BetweenSend env H hdrBytes options p1.start.val s_next :=
                  { envelope := hb.envelope
                    receiver := hb.receiver
                    sending := hb.sending
                    done := hb.done
                    ended := hb.ended
                    out := rfl
                    header_done := hb.header_done
                    have0 := rfl
                    header := hb.header
                    total := by show t_end.val = hdrBytes.length + p1.start.val; rw [ht_end, hb.total, hp1_start]; omega
                    sum := by
                      have hfold := CodecMeaning.holds_foldl (t :: u :: (init ++ [last])) s.sum _ hb.sum
                      change Holds sum_opt _
                      rw [hsum_opt, htake_next, ← List.append_assoc]
                      exact hfold }
                have hpos_next : p1.start.val ≤ options.val.length := by rw [hp1_start]; omega
                have hlt_k : options.val.length - p1.start.val < k := by rw [hp1_start, ← hk]; omega
                let used := core.num.Usize.saturating_add 0#usize p1.start
                obtain ⟨r_rec, s_rec, hrec_eq, hrec_spec⟩ :=
                  ih (options.val.length - p1.start.val) hlt_k p1.start used s_next (.Ok used) rfl hpos_next hb_next
                have hdrop_next : options.val.drop p1.start.val = tail := by
                  have h1' : options.val.drop (pos.val + size.val) = (options.val.drop pos.val).drop size.val := by
                    rw [List.drop_drop]
                  rw [hp1_start, h1', hdrop]
                  have : size.val = (8 * u.val - 2) + 2 := by omega
                  rw [this]; rfl
                refine ⟨r_rec, s_rec, ?_, ?_⟩
                · rw [view.read_loop]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hstep_eq, bind_ok]
                  simp only [uncurry_apply_pair]
                  have hnext : ndp.Message.Insts.Fictionet_codecParseParseEventError.next rawInst s_opt =
                      ok (some (.Ok (.More (.Option found))), s_next) := by
                    simp [ndp.Message.Insts.Fictionet_codecParseParseEventError.next,
                      core.option.Option.take, s_opt, s_next]
                  have hshow : ndp.Message.Insts.Fictionet_codecParseParseEventError.show rawInst ignoreInst s_next
                      (.Option found)
                      { input := options, fed := 0#usize, «at» := { start := start, «end» := used } } () = ok () :=
                    show_ignore_ok s_next (.Option found) _ (fun _ h => by simp at h)
                  rw [hnext, bind_ok]
                  simp only [uncurry_apply_pair, fictionet_core.piece.Piece.impl.start, lift, bind_ok,
                    parse.Fed.is_last, parse.Fed.found, hp1_bytes, hp1_end]
                  rw [hshow, bind_ok]
                  exact hrec_eq
                · rw [sendOpts.eq_def]
                  simp only [hc, hu0, htrunc, ↓reduceIte]
                  rw [hdrop_next] at hrec_spec
                  have hokB' : optionSenderOkB ⟨t.val, u.val, (rest.take (8 * u.val - 2)).map Link.ofWire⟩ = true := hokB
                  cases r_rec with
                  | Ok v =>
                    obtain ⟨t_opts, ht_opts, hsum⟩ := hrec_spec
                    refine ⟨rawOpt :: t_opts, ?_, hsum⟩
                    have htail_eq : sendOpts H env.source (rest.drop (8 * u.val - 2)) = some t_opts := ht_opts
                    simp only [hokB', ↓reduceIte, htail_eq]; rfl
                  | Err e =>
                    have htail_eq : sendOpts H env.source (rest.drop (8 * u.val - 2)) = none := hrec_spec
                    simp only [hokB', ↓reduceIte, htail_eq]
        · -- Overflow: `s.total.val + 8 * u.val > Usize.max`
          have hmax_le : MAX ≤ Usize.max := LinkNdOptionRead.usize_large
          have hgt : 8 * u.val - 2 > rest.length := by rw [hb.total] at hfit; omega
          have hnone : sendOpts H env.source (t :: u :: rest) = none := by
            rw [sendOpts.eq_def]
            by_cases hu0 : u.val = 0
            · simp [hc, hu0]
            · simp [hc, hu0, hgt]
          obtain ⟨e, he⟩ := option_sized_overflow H (LinkNdOptionRead.startedOf t) s.total t u hfit
          have he' : ndp.option_sized a1.sending a1.header a1.option a1.option_start t u = ok (.Err e) := by
            simpa [a1, afterKind, counted, hb.sending, hb.header] using he
          obtain ⟨t2, hb2, hout2⟩ := LinkNdDriveBytes.byte_length_err rawInst a1 u t e
            hb.done hb.out hb.header_done rfl rfl hroom2 he'
          have hcf := codec_feed_err_at s hsstate [t] u rest a1 t2 e ha1_feed hb.done hb.out hb2 hout2
          rw [hdrop] at hfeed
          simp only [List.cons_append, List.nil_append] at hcf
          rw [hcf] at hfeed
          obtain ⟨rfl, _⟩ := Prod.mk.inj hfeed
          exact err_out e hout2 hnone


end LinkNdEncode
