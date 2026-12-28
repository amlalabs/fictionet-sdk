import Http1Engine.Lemmas.Runs.Server.ReadHead

/-! # Server decode dispatch, EOF, `read_message`, and `receive` step preservation

Proves `ServerInv` preservation for `server_step_dispatch`, `server_end_of_stream_step`,
`server_read_message_step`, and `server_receive_step` using the `Effect/Http1/ReadReceive`
effect lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign octets_bytes tail_len)
open Http1EngineRules (finalCount recvCount)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerReadDispatch

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Decoded request-head data extracted from `Http1Rfc.step_head` on `.RequestHead`. -/
structure StepHeadReqData (ch : Choices) (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
    (s1 : Slice U8) where
  rl : RequestLine
  fs : List Field
  kind : BodyKind
  bytes : Slice U8
  rows : Slice fictionet_proto_http1.http1.lines.Row
  octets : fictionet_proto_http1.http1.decoder.Decoder.octets d' s1 = ok bytes
  reads : Http1Rfc.RequestHeadReads ch bytes d'.request rows rl fs kind
  framing : framingF ch ⟨true, [], 0, fs⟩ = .ok kind

private theorem step_head_req_data {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {d d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {q : Bytes} {s1 : Slice U8} {step : fictionet_proto_http1.http1.decoder.Step}
    (hHat : Http1Rfc.HeadAt ctx.scan d q) (hds : d.server = true)
    (hdc : d.config = config.decoder)
    (hne : s1.val ≠ []) (hs1_len : s1.val.length < Usize.max)
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step d s1 = ok (step, d'))
    (hev : step.event = some .RequestHead) :
    Nonempty (StepHeadReqData ch d' s1) := by
  have hstep_hd := Http1Rfc.step_head (serverLim config.decoder.limits) ch ctx.strict ctx.invTe
    ctx.honorKA ctx.scan ctx.headBound ctx.fit32 d q hHat hds
    (by rw [hdc]; rfl) (by rw [hdc]; rfl) (by rw [hdc]; exact ctx.maxContent)
    s1 hne hs1_len ctx.headLt hstep
  have hnm : (Http1BridgeLinesFacts.ref (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits))
      (q ++ Http1Bridge.sb s1)).out ≠ Http1BridgeLinesFacts.Out.more := by
    intro hm0
    have h0 := (hstep_hd.1 hm0).1
    rw [hev] at h0; cases h0
  have hdec := hstep_hd.2 hnm
  have hacc := hdec.2.1.mp hev
  revert hacc
  simp only [forall_exists_index]
  intro start fls ah rl fs kind hacc
  have hobs := (hdec.2.2 hev).2 start fls ah rl fs kind hacc
  obtain ⟨bytes, hoct, hreads, -⟩ := hobs
  exact ⟨{
    rl := rl, fs := fs, kind := kind, bytes := bytes, rows := _
    octets := hoct, reads := hreads
    framing := (hacc.2.1 Http1Rfc.trustedContext (Http1Rfc.trusted_not_misdirected rl fs)).framing
  }⟩

/-- Postcondition of `server_step_dispatch`, `server_read_message_step`, and `server_receive_step`. -/
structure ServerReadStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧
    ∀ num, Event.RequestHead num ∈ es → ReqHeadLogged evs num

/-- Postcondition of `server_end_of_stream_step`. -/
structure ServerEosStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e

theorem server_step_dispatch {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hrb : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hstart : s.reading.started = true)
    {held : Held B} {s0 s1 : Slice U8}
    {step : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {i : Usize} {b3 : Bool}
    (hseg_eq : s.segment = some held)
    (hbytes0 : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok s0)
    (htail : fields.tail s0 held.at = ok s1)
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1 = ok (step, d'))
    (hb3_eq : b3 = core.option.Option.is_none step.stop)
    (hdisp : StepDispatchOutcome aR aM cB hH kK cC s s' held i d' step b3) :
    ∃ evs, ServerReadStepPost ctx s s' log evs := by
  have hm := decoder_step_meta s.decoder s1 hstep
  have hwe : s.write ≠ .Ended := by
    intro hwe
    have hc := hI.closed_log (Or.inr hwe)
    rcases hrb with hhd | ⟨rd, hbd⟩
    · have hsr0 := (hI.head_ok hlive hhd).open_req
      have hsp0 : s.rules.stop_processing = false := by
        cases e : s.rules.stop_processing
        · rfl
        · rw [hI.rules_inv.procReq e] at hsr0; cases hsr0
      exact (hI.rules_inv.opened hsp0).1 hc
    · exact (hI.rules_inv.opened (hI.body_ok rd hlive hbd).open_proc).1 hc
  have hseg_b : olen held.bytes ≤ config.stream_segment.val := hI.seg_bound held hseg_eq
  have hs0_len : s0.val.length ≤ config.stream_segment.val := by
    have := octets_bytes aR held.bytes s0 hbytes0
    simp only [Slice.length] at this; omega
  have hs1_len : s1.val.length < Usize.max := by
    have := tail_len s0 held.at s1 htail
    simp only [Slice.length] at this
    have := ctx.segLt; omega
  have hseg' : ∀ held', (some { held with «at» := i } : Option (Held B)) = some held' →
      olen held'.bytes ≤ config.stream_segment.val := by
    intro held' h'; cases h'; exact hseg_b
  rcases hrb with hhd | ⟨rd, hbd⟩
  · have hhd_ok := hI.head_ok hlive hhd
    obtain ⟨hpend_lt, q, hHat⟩ := hhd_ok.started_head hstart
    have hd_state : s.decoder.state = .Head := hHat.state
    have hstep_ent := decoder_step_head_enter s.decoder s1 hd_state hstep
    by_cases hne : s1.val = []
    · have hemp := decoder_step_empty_head s.decoder s1 hd_state hne hstep
      cases hdisp with
      | noneStay _ _ eq =>
        subst eq
        refine ⟨[], {
          inv := {
            is_server := hI.is_server, cfg := hI.cfg
            dec_server := hm.server.trans hI.dec_server
            dec_config := hm.config.trans hI.dec_config
            dec_hb := hm.head_bounds.trans hI.dec_hb
            rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
            exch := hI.exch, no_handoff := hI.no_handoff, seg_bound := hseg'
            again_started := fun _ h => by simp [hemp.event, core.option.Option.is_some] at h
            again_seg := fun _ h => by simp [hemp.event, core.option.Option.is_some] at h
            stop_shape := hI.stop_shape, closed_log := by simpa using hI.closed_log
            head_ok := fun _ _ => {
              open_req := hhd_ok.open_req
              not_again := by simp [hemp.event, core.option.Option.is_some]
              no_due := by simpa using hhd_ok.no_due
              started_head := fun _ => ⟨hpend_lt, q, hemp.decoder_eq ▸ hHat⟩
            }
            paused_ok := fun _ hr => by rw [hhd] at hr; cases hr
            body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
            discard_ok := fun _ hr => by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr)
            errors_final := hI.errors_final
          }
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | noneGaveUp _ hcl _ => rw [hemp.stop] at hcl; cases hcl
      | someEvent _ hev _ => rw [hemp.event] at hev; cases hev
    · have hstep_hd := Http1Rfc.step_head (serverLim config.decoder.limits) ch ctx.strict ctx.invTe
        ctx.honorKA ctx.scan ctx.headBound ctx.fit32 s.decoder q hHat hI.dec_server
        (by rw [hI.dec_config]; rfl) (by rw [hI.dec_config]; rfl)
        (by rw [hI.dec_config]; exact ctx.maxContent) s1 hne hs1_len ctx.headLt hstep
      cases hstep_ent.server_event hI.dec_server with
      | none hev =>
        let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
          { s with decoder := d', segment := some { held with «at» := i },
                   reading := { s.reading with
                     started := b3,
                     again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
        have hmid_inv : ServerInv ctx s_mid log := {
          is_server := hI.is_server, cfg := hI.cfg
          dec_server := hm.server.trans hI.dec_server
          dec_config := hm.config.trans hI.dec_config
          dec_hb := hm.head_bounds.trans hI.dec_hb
          rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
          exch := hI.exch, no_handoff := hI.no_handoff, seg_bound := hseg'
          again_started := fun _ h => by simp [s_mid, hev, core.option.Option.is_some] at h
          again_seg := fun _ h => by simp [s_mid, hev, core.option.Option.is_some] at h
          stop_shape := hI.stop_shape, closed_log := hI.closed_log
          head_ok := fun _ _ => {
            open_req := hhd_ok.open_req
            not_again := by simp [s_mid, hev, core.option.Option.is_some]
            no_due := hhd_ok.no_due
            started_head := fun hst_b3 => by
              have hsn : step.stop = none := by
                cases hst : step.stop with
                | none => rfl
                | some _ => dsimp only [s_mid] at hst_b3; rw [hb3_eq, hst] at hst_b3; simp [core.option.Option.is_none] at hst_b3
              by_cases hmore : (Http1BridgeLinesFacts.ref (Http1Rfc.Lines.srvLB (serverLim config.decoder.limits))
                  (q ++ Http1Bridge.sb s1)).out = Http1BridgeLinesFacts.Out.more
              · have hha : Http1Rfc.HeadAt ctx.scan d' (q ++ Http1Bridge.sb s1) := by
                  have hm := hstep_hd.1 hmore
                  revert hm
                  simp only [and_imp]
                  intro _ _ _ hha _ _
                  exact hha
                exact ⟨hpend_lt, q ++ Http1Bridge.sb s1, hha⟩
              · exact absurd hsn ((hstep_hd.2 hmore).1 hev)
          }
          paused_ok := fun _ hr => by rw [hhd] at hr; cases hr
          body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
          discard_ok := fun _ hr => by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr)
          errors_final := hI.errors_final
        }
        cases hdisp with
        | noneStay _ _ eq =>
          subst eq
          exact ⟨[], { inv := by rw [List.append_nil]; exact hmid_inv, user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
        | noneGaveUp _ _ hgu =>
          obtain ⟨sc, hu⟩ := gave_up_server_effect aR aM cB hH kK cC s_mid s' hI.is_server hgu
          exact ⟨[], { inv := by simpa using hmid_inv.of_sameCore sc,
                       user_push := ⟨[], hu ▸ Pushed.refl _, by simp⟩ }⟩
        | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
      | requestHead hev =>
        cases hdisp with
        | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
        | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
        | someEvent ev hev' hdec =>
          rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
          have hsh := decoded_req_head_effect aR aM cB hH kK cC _ s' held.at hdec
          obtain ⟨hd_req⟩ := step_head_req_data hHat hI.dec_server hI.dec_config hne hs1_len hstep hev
          have hbytes' := http1_octets_of_held aR aM cB hH kK cC
            { s with decoder := d', segment := some { held with «at» := i },
                     reading := { s.reading with
                       started := b3,
                       again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) },
                     head_at := held.at }
            rfl rfl hbytes0 htail hd_req.octets
          have hhe := hstep_ent.on_req hev
          have hpre : ServerHeadPre ctx
              { s with decoder := d', segment := some { held with «at» := i },
                       reading := { s.reading with
                         started := b3,
                         again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) },
                       head_at := held.at } log := {
            is_server := hI.is_server, cfg := hI.cfg
            dec_server := hm.server.trans hI.dec_server
            dec_config := hm.config.trans hI.dec_config
            dec_hb := hm.head_bounds.trans hI.dec_hb
            rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
            exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hseg'
            again_started := fun h => by
              simp [hev, core.option.Option.is_some, core.option.Option.is_none] at h
              rw [hb3_eq, h]; rfl
            again_seg := fun _ => by simp
            live := hlive, open_req := hhd_ok.open_req, pend_lt := hpend_lt
            no_due := hhd_ok.no_due, write_not_ended := hwe, errors_final := hI.errors_final
          }
          obtain ⟨evs, hsh_p⟩ := server_head_step aR aM cB hH kK cC hpre hbytes'
            hd_req.reads hd_req.framing
            (fun hk => by
              have hne0 := hhe.no_body_stops (by
                rcases hk with h | h
                · exact h ▸ .none
                · exact h ▸ .zero)
              cases hst : step.stop with
              | none => exact absurd hst hne0
              | some _ =>
                dsimp only; rw [hb3_eq, hst]
                exact ⟨rfl, by simp [core.option.Option.is_none]⟩)
            (fun hk => by
              obtain ⟨hsn, hnh, hnst⟩ := hhe.has_body_runs (by
                rcases hk with h | ⟨n, h, hn⟩
                · exact h ▸ .chunked
                · exact h ▸ .length n hn)
              exact ⟨by rw [hb3_eq, hsn]; rfl, hnh, hnst⟩)
            hsh
          exact ⟨evs, { inv := hsh_p.inv, user_push := hsh_p.user_push }⟩
      | rejectedHead err hev =>
        cases hdisp with
        | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
        | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
        | someEvent ev hev' hdec =>
          rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
          have hsr := decoded_rej_head_effect aR aM cB hH kK cC _ s' err held.at hdec
          have hpre : ServerHeadPre ctx
              { s with decoder := d', segment := some { held with «at» := i },
                       reading := { s.reading with
                         started := b3,
                         again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) },
                       head_at := held.at, visible_fields := none } log := {
            is_server := hI.is_server, cfg := hI.cfg
            dec_server := hm.server.trans hI.dec_server
            dec_config := hm.config.trans hI.dec_config
            dec_hb := hm.head_bounds.trans hI.dec_hb
            rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
            exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hseg'
            again_started := fun h => by
              simp [hev, core.option.Option.is_some, core.option.Option.is_none] at h
              rw [hb3_eq, h]; rfl
            again_seg := fun _ => by simp
            live := hlive, open_req := hhd_ok.open_req, pend_lt := hpend_lt
            no_due := hhd_ok.no_due, write_not_ended := hwe, errors_final := hI.errors_final
          }
          obtain ⟨evs, hsr_p⟩ := server_rejected_step aR aM cB hH kK cC hpre err hsr
          obtain ⟨es, hp, hn⟩ := hsr_p.user_push
          exact ⟨evs, { inv := hsr_p.inv, user_push := ⟨es, hp, fun num hm =>
            False.elim (hn (.RequestHead num) hm)⟩ }⟩
  · have hbd_ok := hI.body_ok rd hlive hbd
    have hbsp := decoder_step_body s.decoder s1 hbd_ok.not_head hbd_ok.not_stopped hstep
    let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
      { s with decoder := d', segment := some { held with «at» := i },
               reading := { s.reading with
                 started := b3,
                 again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
    have hmid_inv : ∀ (hsp_none : step.stop = none), ServerInv ctx s_mid log := by
      intro hsp_none
      have hb3_t : b3 = true := by rw [hb3_eq, hsp_none]; rfl
      exact {
        is_server := hI.is_server, cfg := hI.cfg
        dec_server := hm.server.trans hI.dec_server
        dec_config := hm.config.trans hI.dec_config
        dec_hb := hm.head_bounds.trans hI.dec_hb
        rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
        exch := hI.exch, no_handoff := hI.no_handoff, seg_bound := hseg'
        again_started := fun _ _ => hb3_t, again_seg := fun _ _ => by simp [s_mid]
        stop_shape := fun _ h => by rw [hbd_ok.open_proc] at h; cases h
        closed_log := hI.closed_log
        head_ok := fun _ hr => by rw [hbd] at hr; cases hr
        paused_ok := fun _ hr => by rw [hbd] at hr; cases hr
        body_ok := fun rd' _ hr => by
          rw [hbd] at hr; cases hr
          exact {
            open_proc := hbd_ok.open_proc, recv_pos := hbd_ok.recv_pos
            number_eq := hbd_ok.number_eq, not_to_close := hbd_ok.not_to_close
            close_stops := hbd_ok.close_stops, started := hb3_t
            not_head := hbsp.not_head, not_stopped := hbsp.out.unstopped_live hsp_none
          }
        discard_ok := fun _ hr => by rcases hr with hr | hr <;> (rw [hbd] at hr; cases hr)
        errors_final := hI.errors_final
      }
    rcases hbsp.out.body_event with hev | ⟨sp, hev⟩ | hev | ⟨err, hev⟩
    · have hsn : step.stop = none := by
        by_contra hne
        exact absurd hev (hbsp.out.server_stop_event hI.dec_server hne)
      cases hdisp with
      | noneStay _ _ eq =>
        subst eq
        exact ⟨[], { inv := by rw [List.append_nil]; exact hmid_inv hsn, user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
      | noneGaveUp _ hcl _ => rw [hsn] at hcl; cases hcl
      | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
    · have hsn : step.stop = none := hbsp.out.content_unstopped sp hev
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨c, b_rd, h_rd⟩ := decoded_content_effect aR aM cB hH kK cC s_mid s' rd hbd sp held.at hdec
        have hmid_c := (hmid_inv hsn).of_sameCore_cb (s' := { s_mid with read := .Body rd, carry := some c })
          { server := rfl, config := rfl, rules := rfl, read := hbd.symm, write := rfl,
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl,
            carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl }
        obtain ⟨evs, hrd_p⟩ := server_receive_data_step aR aM cB hH kK cC hmid_c hlive rd rfl b_rd h_rd
        obtain ⟨es, hp, hno⟩ := hrd_p.user_push
        exact ⟨evs, { inv := hrd_p.inv,
                      user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
    · have hne := hbsp.out.end_stops hev
      have hb3_f : b3 = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => rw [hb3_eq, hst]; rfl
      have hag_f : (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => simp [core.option.Option.is_none]
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨s_act, tr, hact, hfr⟩ := decoded_end_body_effect aR aM cB hH kK cC s_mid s' rd hbd held.at hdec
        obtain ⟨sc_act, hu_act⟩ := active_core aR aM cB hH kK cC _ s_act hact
        have hpre : FinishReceivePre ctx s_act log rd := {
          is_server := sc_act.server.trans hI.is_server, cfg := sc_act.config.trans hI.cfg
          dec_server := by rw [sc_act.decoder]; exact hm.server.trans hI.dec_server
          dec_config := by rw [sc_act.decoder]; exact hm.config.trans hI.dec_config
          dec_hb := by rw [sc_act.decoder]; exact hm.head_bounds.trans hI.dec_hb
          rules_inv := by rw [sc_act.rules]; exact hI.rules_inv, trace_ok := hI.trace_ok
          exch := by rw [sc_act.connection, sc_act.exchanges, sc_act.oldest, sc_act.rules]; exact hI.exch
          no_handoff := by rw [sc_act.connection, sc_act.handoff]; exact hI.no_handoff
          seg_bound := by rw [sc_act.segment]; exact hseg'
          not_started := by rw [sc_act.reading]; exact hb3_f
          not_again := by rw [sc_act.reading]; exact hag_f
          live := by rw [sc_act.connection]; exact hlive
          open_proc := by rw [sc_act.rules]; exact hbd_ok.open_proc
          recv_pos := hbd_ok.recv_pos, number_eq := hbd_ok.number_eq
          close_stops := fun hc => by rw [sc_act.rules]; exact hbd_ok.close_stops hc
          write_not_ended := by rw [sc_act.write]; exact hwe
          errors_final := by rw [sc_act.rules]; exact hI.errors_final
        }
        have hfr_p := server_finish_receive_step aR aM cB hH kK cC hpre tr hfr
        obtain ⟨es, hp, hno⟩ := hfr_p.user_push
        exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], {
          inv := hfr_p.inv
          user_push := ⟨es, hu_act ▸ hp, fun num hm => False.elim (hno _ hm)⟩
        }⟩
    · have hne := hbsp.out.broken_stops err hev
      have hag_f : (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) = false := by
        cases hst : step.stop with
        | none => exact absurd hst hne
        | some _ => simp [core.option.Option.is_none]
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨reason, status, hst_eq, hfb⟩ :=
          decoded_broken_body_server_effect aR aM cB hH kK cC s_mid s' hI.is_server rd hbd err held.at hdec
        have hst_fin := error_status_not_info reason status hst_eq
        obtain ⟨r, hcf, hem⟩ := fail_body_server_effect aR aM cB hH kK cC
          { s_mid with server := true, read := .Body rd } s' rfl rd reason status hfb
        have hri' := Http1EngineRules.content_failed_spec ch hI.rules_inv hbd_ok.open_proc
          hbd_ok.recv_pos rd.number hbd_ok.number_eq reason status r hcf
        have cm := rowAt_error_of_content_failed s.rules r rd.number reason status hst_fin
          hI.rules_inv.start hI.rules_inv.pend hcf hI.errors_final
        obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ (Event.Error rd.number reason) s' hem
        have hI1 : ServerInv ctx { s_mid with server := true, read := .Discard, rules := r } log := {
          is_server := rfl, cfg := hI.cfg
          dec_server := hm.server.trans hI.dec_server
          dec_config := hm.config.trans hI.dec_config
          dec_hb := hm.head_bounds.trans hI.dec_hb
          rules_inv := hri', trace_ok := hI.trace_ok
          exch := fun hl => (hI.exch hl).of_rules_eq cm.first cm.pending
          no_handoff := hI.no_handoff, seg_bound := hseg'
          again_started := fun _ h => by dsimp only [s_mid] at h; rw [hag_f] at h; cases h
          again_seg := fun _ h => by dsimp only [s_mid] at h; rw [hag_f] at h; cases h
          stop_shape := fun _ h => by rw [cm.stop_processing, hbd_ok.open_proc] at h; cases h
          closed_log := hI.closed_log
          head_ok := fun _ hr => by cases hr
          paused_ok := fun _ hr => by cases hr
          body_ok := fun _ _ hr => by cases hr
          discard_ok := fun _ _ => cm.stop_requests
          errors_final := cm.errors_final
        }
        refine ⟨[], { inv := by simpa using hI1.of_sameCore sc, user_push := ?_ }⟩
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
        · exact ⟨[Event.Error rd.number reason], hp, by simp⟩
        · exact ⟨[], hp, by simp⟩

/-- Body invariant carried between phase 1 (`Decoder.end`) and phase 2 (`*_eof`) of `end_of_stream`. -/
structure EosBodyMid (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log : List ServerEvent) (rd : Receiving) : Prop where
  open_proc : s1.rules.stop_processing = false
  recv_pos : 0 < Http1EngineRules.recvCount log
  number_eq : rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64
  not_to_close : rd.to_close = false

/-- Intermediate invariant between phase 1 (`Decoder.end` + `decoded`) and phase 2 of `end_of_stream`. -/
structure EosMidInv {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (log evs1 : List ServerEvent) : Prop where
  is_server : s1.server = true
  cfg : s1.config = config
  dec_server : s1.decoder.server = true
  dec_config : s1.decoder.config = config.decoder
  dec_hb : s1.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.RulesInv ch s1.rules (log ++ evs1)
  trace_ok : ServerTraceOk ch true (fun _ => false) (log ++ evs1)
  exch : ExchangesOk s1.exchanges s1.oldest s1.rules
  no_handoff : s1.pending_handoff = none
  seg_bound : ∀ held, s1.segment = some held → olen held.bytes ≤ config.stream_segment.val
  live : s1.connection.live = true
  not_started : s1.reading.started = false
  not_again : s1.reading.again = false
  stop_shape : s1.rules.stop_processing = true →
    (s1.write = .Ended ∨ ∃ w, s1.write = .Body w ∧ w.close.closing = true) ∧
    (s1.read = .Discard ∨ s1.read = .Ended)
  write_closed : s1.write = .Ended → ServerEvent.close ∈ log ++ evs1
  body_mid : ∀ rd, s1.read = .Body rd → EosBodyMid s1 (log ++ evs1) rd
  discard_ok : (s1.read = .Discard ∨ s1.read = .Ended) → s1.rules.stop_requests = true
  errors_final : ErrorsFinal s1.rules
  user_push : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoReqHead e

private theorem eos_mid_of_serverInv {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE} {log evs1 : List ServerEvent}
    (hI1 : ServerInv ctx s1 (log ++ evs1)) (hlive1 : s1.connection.live = true)
    (hst : s1.reading.started = false) (hag : s1.reading.again = false)
    (hpush : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoReqHead e) :
    EosMidInv ctx s s1 log evs1 where
  is_server := hI1.is_server
  cfg := hI1.cfg
  dec_server := hI1.dec_server
  dec_config := hI1.dec_config
  dec_hb := hI1.dec_hb
  rules_inv := hI1.rules_inv
  trace_ok := hI1.trace_ok
  exch := hI1.exch hlive1
  no_handoff := hI1.no_handoff hlive1
  seg_bound := hI1.seg_bound
  live := hlive1
  not_started := hst
  not_again := hag
  stop_shape := hI1.stop_shape hlive1
  write_closed := fun hw => hI1.closed_log (Or.inr hw)
  body_mid rd hbd :=
    let h := hI1.body_ok rd hlive1 hbd
    { open_proc := h.open_proc, recv_pos := h.recv_pos, number_eq := h.number_eq, not_to_close := h.not_to_close }
  discard_ok := hI1.discard_ok hlive1
  errors_final := hI1.errors_final
  user_push := hpush

private theorem eos_mid_of_end_requests {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE} {log evs1 : List ServerEvent}
    (mid : EosMidInv ctx s s1 log evs1) (r2 : connection.Rules PENDING)
    (her : connection.Rules.end_requests s1.rules = ok r2) :
    ServerInv ctx
      { s1 with read := .Ended, rules := r2, connection := { s1.connection with peer_ended := true } }
      (log ++ evs1) := by
  have hri2 := Http1EngineRules.end_requests_spec ch mid.rules_inv r2 her
  rw [Http1EngineRules.rules_end_requests_eq] at her; simp only [ok_eq_ok] at her; subst her
  exact {
    is_server := mid.is_server, cfg := mid.cfg, dec_server := mid.dec_server
    dec_config := mid.dec_config, dec_hb := mid.dec_hb, rules_inv := hri2, trace_ok := mid.trace_ok
    exch := fun _ => mid.exch.of_rules_eq rfl rfl
    no_handoff := fun _ => mid.no_handoff, seg_bound := mid.seg_bound
    again_started := fun _ h => by rw [mid.not_again] at h; cases h
    again_seg := fun _ h => by rw [mid.not_again] at h; cases h
    stop_shape := fun _ h => ⟨(mid.stop_shape h).1, Or.inr rfl⟩
    closed_log := fun hor => by
      rcases hor with hl | hw
      · dsimp only at hl; rw [mid.live] at hl; cases hl
      · exact mid.write_closed hw
    head_ok := fun _ hr => by cases hr
    paused_ok := fun _ hr => by cases hr
    body_ok := fun _ _ hr => by cases hr
    discard_ok := fun _ _ => rfl
    errors_final := mid.errors_final.of_rows rfl rfl rfl
  }

theorem server_end_of_stream_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hag_f : s.reading.again = false) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ServerEosStepPost ctx s s' log evs := by
  cases end_of_stream_server_effect aR aM cB hH kK cC s s' b h with
  | noop eq =>
    subst eq
    exact ⟨[], { inv := by simpa using hI, user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | ran ending s1 hdec htail =>
    have hmid : ∃ evs1, EosMidInv ctx s s1 log evs1 := by
      cases hdec with
      | notStarted hsf eq =>
        subst eq
        exact ⟨[], {
          is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
          dec_config := hI.dec_config, dec_hb := hI.dec_hb
          rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
          exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hI.seg_bound
          live := hlive, not_started := hsf, not_again := hag_f
          stop_shape := hI.stop_shape hlive, write_closed := fun hw => by simpa using hI.closed_log (Or.inr hw)
          body_mid := fun rd hbd =>
            let hb := hI.body_ok rd hlive hbd
            { open_proc := hb.open_proc, recv_pos := by simpa using hb.recv_pos,
              number_eq := by simpa using hb.number_eq, not_to_close := hb.not_to_close }
          discard_ok := hI.discard_ok hlive, errors_final := hI.errors_final
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | decNone _ step d' hend _ eq =>
        subst eq
        have hem := decoder_end_meta s.decoder hend
        exact ⟨[], {
          is_server := hI.is_server, cfg := hI.cfg
          dec_server := hem.dmeta.server.trans hI.dec_server
          dec_config := hem.dmeta.config.trans hI.dec_config
          dec_hb := hem.dmeta.head_bounds.trans hI.dec_hb
          rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
          exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hI.seg_bound
          live := hlive, not_started := rfl, not_again := hag_f
          stop_shape := hI.stop_shape hlive, write_closed := fun hw => by simpa using hI.closed_log (Or.inr hw)
          body_mid := fun rd hbd =>
            let hb := hI.body_ok rd hlive hbd
            { open_proc := hb.open_proc, recv_pos := by simpa using hb.recv_pos,
              number_eq := by simpa using hb.number_eq, not_to_close := hb.not_to_close }
          discard_ok := hI.discard_ok hlive, errors_final := hI.errors_final
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | decEvent hst_t step d' hend ev hev hdec =>
        have hem := decoder_end_meta s.decoder hend
        let ra : ReadActivity := { s.reading with started := false, settled := true }
        let s_e : Http1 B H K C HEAD LINES PENDING USER WIRE := { s with decoder := d', reading := ra }
        have hra_st : ra.started = false := rfl
        have hag_ra : ra.again = false := hag_f
        cases hread : s.read with
        | Head =>
          have hhd_ok := hI.head_ok hlive hread
          obtain ⟨hpend_lt, q, hHat⟩ := hhd_ok.started_head hst_t
          have hwe : s.write ≠ .Ended := by
            intro hwe
            have hsp0 : s.rules.stop_processing = false := by
              cases e : s.rules.stop_processing
              · rfl
              · have hsr0 := hhd_ok.open_req
                rw [hI.rules_inv.procReq e] at hsr0; cases hsr0
            exact (hI.rules_inv.opened hsp0).1 (hI.closed_log (Or.inr hwe))
          rcases hem.head_event hHat.state with h0 | ⟨err, h0⟩
          · rw [hev] at h0; cases h0
          · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
            have hsr := decoded_rej_head_effect aR aM cB hH kK cC s_e s1 err 0#usize hdec
            have hpre : ServerHeadPre ctx
                { s_e with head_at := 0#usize, visible_fields := none } log := {
              is_server := hI.is_server, cfg := hI.cfg
              dec_server := hem.dmeta.server.trans hI.dec_server
              dec_config := hem.dmeta.config.trans hI.dec_config
              dec_hb := hem.dmeta.head_bounds.trans hI.dec_hb
              rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
              exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hI.seg_bound
              again_started := fun h => by rw [hag_ra] at h; cases h
              again_seg := fun h => by rw [hag_ra] at h; cases h
              live := hlive, open_req := hhd_ok.open_req, pend_lt := hpend_lt
              no_due := hhd_ok.no_due, write_not_ended := hwe, errors_final := hI.errors_final
            }
            obtain ⟨evs1, hsr_p⟩ := server_rejected_step aR aM cB hH kK cC hpre err hsr
            exact ⟨evs1, eos_mid_of_serverInv hsr_p.inv (hsr_p.connection ▸ hlive)
              (by rw [hsr_p.reading]) (by rw [hsr_p.reading]; exact hag_ra)
              hsr_p.user_push⟩
        | Body rd =>
          have hbd_ok := hI.body_ok rd hlive hread
          have hwe : s.write ≠ .Ended := fun hwe => (hI.rules_inv.opened hbd_ok.open_proc).1 (hI.closed_log (Or.inr hwe))
          rcases hem.non_head_event hbd_ok.not_head with h0 | h0
          · rw [hev] at h0; cases h0
          · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
            obtain ⟨s_act, tr, hact, hfr⟩ := decoded_end_body_effect aR aM cB hH kK cC s_e s1 rd hread 0#usize hdec
            obtain ⟨sc_act, hu_act⟩ := active_core aR aM cB hH kK cC _ s_act hact
            have hpre : FinishReceivePre ctx s_act log rd := {
              is_server := sc_act.server.trans hI.is_server, cfg := sc_act.config.trans hI.cfg
              dec_server := by rw [sc_act.decoder]; exact hem.dmeta.server.trans hI.dec_server
              dec_config := by rw [sc_act.decoder]; exact hem.dmeta.config.trans hI.dec_config
              dec_hb := by rw [sc_act.decoder]; exact hem.dmeta.head_bounds.trans hI.dec_hb
              rules_inv := by rw [sc_act.rules]; exact hI.rules_inv, trace_ok := hI.trace_ok
              exch := by rw [sc_act.connection, sc_act.exchanges, sc_act.oldest, sc_act.rules]; exact hI.exch
              no_handoff := by rw [sc_act.connection, sc_act.handoff]; exact hI.no_handoff
              seg_bound := by rw [sc_act.segment]; exact hI.seg_bound
              not_started := by rw [sc_act.reading]
              not_again := by rw [sc_act.reading]; exact hag_ra
              live := by rw [sc_act.connection]; exact hlive
              open_proc := by rw [sc_act.rules]; exact hbd_ok.open_proc
              recv_pos := hbd_ok.recv_pos, number_eq := hbd_ok.number_eq
              close_stops := fun hc => by rw [sc_act.rules]; exact hbd_ok.close_stops hc
              write_not_ended := by rw [sc_act.write]; exact hwe
              errors_final := by rw [sc_act.rules]; exact hI.errors_final
            }
            have hfr_p := server_finish_receive_step aR aM cB hH kK cC hpre tr hfr
            obtain ⟨es1, hp1, hno1⟩ := hfr_p.user_push
            exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)],
              eos_mid_of_serverInv hfr_p.inv (by rw [hfr_p.connection, sc_act.connection]; exact hlive)
                (by rw [hfr_p.reading, sc_act.reading])
                (by rw [hfr_p.reading, sc_act.reading]; exact hag_ra)
                ⟨es1, hu_act ▸ hp1, hno1⟩⟩
        | Paused =>
          have hns := (hI.paused_ok hlive hread).not_started
          rw [hns] at hst_t; cases hst_t
        | Discard =>
          have hsr1 := hI.discard_ok hlive (Or.inl hread)
          by_cases hhd_st : s.decoder.state = .Head
          · rcases hem.head_event hhd_st with h0 | ⟨err, h0⟩
            · rw [hev] at h0; cases h0
            · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
              have hsr := decoded_rej_head_effect aR aM cB hH kK cC s_e s1 err 0#usize hdec
              obtain ⟨sc, hu1⟩ := server_rejected_stopped aR aM cB hH kK cC
                (s := { s_e with head_at := 0#usize, visible_fields := none }) hsr1 err hsr
              exact ⟨[], {
                is_server := sc.server.trans hI.is_server, cfg := sc.config.trans hI.cfg
                dec_server := by rw [sc.decoder]; exact hem.dmeta.server.trans hI.dec_server
                dec_config := by rw [sc.decoder]; exact hem.dmeta.config.trans hI.dec_config
                dec_hb := by rw [sc.decoder]; exact hem.dmeta.head_bounds.trans hI.dec_hb
                rules_inv := by rw [sc.rules]; simpa using hI.rules_inv
                trace_ok := by simpa using hI.trace_ok
                exch := by rw [sc.exchanges, sc.oldest, sc.rules]; exact hI.exch hlive
                no_handoff := sc.handoff.trans (hI.no_handoff hlive)
                seg_bound := by rw [sc.segment]; exact hI.seg_bound
                live := by rw [sc.connection]; exact hlive
                not_started := by rw [sc.reading]
                not_again := by rw [sc.reading]; exact hag_ra
                stop_shape := fun hsp => ⟨by rw [sc.write]; exact (hI.stop_shape hlive (sc.rules ▸ hsp)).1, Or.inl sc.read⟩
                write_closed := fun hw => by simpa using hI.closed_log (Or.inr (sc.write ▸ hw))
                body_mid := fun _ hr => by rw [sc.read] at hr; cases hr
                discard_ok := fun _ => by rw [sc.rules]; exact hsr1
                errors_final := by rw [sc.rules]; exact hI.errors_final
                user_push := ⟨[], hu1 ▸ Pushed.refl _, by simp⟩
              }⟩
          · rcases hem.non_head_event hhd_st with h0 | h0
            · rw [hev] at h0; cases h0
            · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
              have heq := decoded_nonbody_end_effect aR aM cB hH kK cC s_e s1 (Or.inl hread) 0#usize hdec
              subst heq
              exact ⟨[], {
                is_server := hI.is_server, cfg := hI.cfg
                dec_server := hem.dmeta.server.trans hI.dec_server
                dec_config := hem.dmeta.config.trans hI.dec_config
                dec_hb := hem.dmeta.head_bounds.trans hI.dec_hb
                rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
                exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hI.seg_bound
                live := hlive, not_started := hra_st, not_again := hag_ra
                stop_shape := fun hsp => ⟨(hI.stop_shape hlive hsp).1, Or.inl hread⟩
                write_closed := fun hw => by simpa using hI.closed_log (Or.inr hw)
                body_mid := fun _ hr => by rw [hread] at hr; cases hr
                discard_ok := fun _ => hsr1, errors_final := hI.errors_final
                user_push := ⟨[], Pushed.refl _, by simp⟩
              }⟩
        | Ended =>
          have hsr1 := hI.discard_ok hlive (Or.inr hread)
          by_cases hhd_st : s.decoder.state = .Head
          · rcases hem.head_event hhd_st with h0 | ⟨err, h0⟩
            · rw [hev] at h0; cases h0
            · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
              have hsr := decoded_rej_head_effect aR aM cB hH kK cC s_e s1 err 0#usize hdec
              obtain ⟨sc, hu1⟩ := server_rejected_stopped aR aM cB hH kK cC
                (s := { s_e with head_at := 0#usize, visible_fields := none }) hsr1 err hsr
              exact ⟨[], {
                is_server := sc.server.trans hI.is_server, cfg := sc.config.trans hI.cfg
                dec_server := by rw [sc.decoder]; exact hem.dmeta.server.trans hI.dec_server
                dec_config := by rw [sc.decoder]; exact hem.dmeta.config.trans hI.dec_config
                dec_hb := by rw [sc.decoder]; exact hem.dmeta.head_bounds.trans hI.dec_hb
                rules_inv := by rw [sc.rules]; simpa using hI.rules_inv
                trace_ok := by simpa using hI.trace_ok
                exch := by rw [sc.exchanges, sc.oldest, sc.rules]; exact hI.exch hlive
                no_handoff := sc.handoff.trans (hI.no_handoff hlive)
                seg_bound := by rw [sc.segment]; exact hI.seg_bound
                live := by rw [sc.connection]; exact hlive
                not_started := by rw [sc.reading]
                not_again := by rw [sc.reading]; exact hag_ra
                stop_shape := fun hsp => ⟨by rw [sc.write]; exact (hI.stop_shape hlive (sc.rules ▸ hsp)).1, Or.inl sc.read⟩
                write_closed := fun hw => by simpa using hI.closed_log (Or.inr (sc.write ▸ hw))
                body_mid := fun _ hr => by rw [sc.read] at hr; cases hr
                discard_ok := fun _ => by rw [sc.rules]; exact hsr1
                errors_final := by rw [sc.rules]; exact hI.errors_final
                user_push := ⟨[], hu1 ▸ Pushed.refl _, by simp⟩
              }⟩
          · rcases hem.non_head_event hhd_st with h0 | h0
            · rw [hev] at h0; cases h0
            · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
              have heq := decoded_nonbody_end_effect aR aM cB hH kK cC s_e s1 (Or.inr hread) 0#usize hdec
              subst heq
              exact ⟨[], {
                is_server := hI.is_server, cfg := hI.cfg
                dec_server := hem.dmeta.server.trans hI.dec_server
                dec_config := hem.dmeta.config.trans hI.dec_config
                dec_hb := hem.dmeta.head_bounds.trans hI.dec_hb
                rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
                exch := hI.exch hlive, no_handoff := hI.no_handoff hlive, seg_bound := hI.seg_bound
                live := hlive, not_started := hra_st, not_again := hag_ra
                stop_shape := fun hsp => ⟨(hI.stop_shape hlive hsp).1, Or.inr hread⟩
                write_closed := fun hw => by simpa using hI.closed_log (Or.inr hw)
                body_mid := fun _ hr => by rw [hread] at hr; cases hr
                discard_ok := fun _ => hsr1, errors_final := hI.errors_final
                user_push := ⟨[], Pushed.refl _, by simp⟩
              }⟩
    obtain ⟨evs1, mid⟩ := hmid
    obtain ⟨es1, hp1, hno1⟩ := mid.user_push
    cases htail mid.is_server (fun rd hr => (mid.body_mid rd hr).not_to_close) with
    | headEof _ r2 her eq =>
      subst eq
      have hI2 := eos_mid_of_end_requests mid r2 her
      exact ⟨evs1, {
        inv := hI2.of_sameCore {
          server := mid.is_server.symm, config := rfl, rules := rfl,
          read := rfl, write := rfl, connection := rfl, decoder := rfl, reading := rfl,
          segment := rfl, carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl
        }
        user_push := ⟨es1, hp1, hno1⟩
      }⟩
    | bodyEof rd hr _ s_f hfb eq =>
      subst eq
      have hb := mid.body_mid rd hr
      obtain ⟨r2, hcf, hem⟩ := fail_body_server_effect aR aM cB hH kK cC s1 s_f mid.is_server rd
        Error.Incomplete 400#u16 hfb
      have hri2 := Http1EngineRules.content_failed_spec ch mid.rules_inv hb.open_proc hb.recv_pos
        rd.number hb.number_eq Error.Incomplete 400#u16 r2 hcf
      have cm := rowAt_error_of_content_failed s1.rules r2 rd.number Error.Incomplete 400#u16
        (by decide) mid.rules_inv.start mid.rules_inv.pend hcf mid.errors_final
      obtain ⟨sc, hp2⟩ := emit_core aR aM cB hH kK cC { s1 with read := .Discard, rules := r2 }
        (Event.Error rd.number Error.Incomplete) s_f hem
      have hI2 : ServerInv ctx
          { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } } (log ++ evs1) := {
        is_server := sc.server.trans mid.is_server, cfg := sc.config.trans mid.cfg
        dec_server := by rw [sc.decoder]; exact mid.dec_server
        dec_config := by rw [sc.decoder]; exact mid.dec_config
        dec_hb := by rw [sc.decoder]; exact mid.dec_hb
        rules_inv := by rw [sc.rules]; exact hri2, trace_ok := mid.trace_ok
        exch := fun _ => by rw [sc.exchanges, sc.oldest, sc.rules]; exact mid.exch.of_rules_eq cm.first cm.pending
        no_handoff := fun _ => sc.handoff.trans mid.no_handoff
        seg_bound := by rw [sc.segment]; exact mid.seg_bound
        again_started := fun _ h => by rw [sc.reading, mid.not_again] at h; cases h
        again_seg := fun _ h => by rw [sc.reading, mid.not_again] at h; cases h
        stop_shape := fun _ h => by rw [sc.rules, cm.stop_processing, hb.open_proc] at h; cases h
        closed_log := fun hor => by
          rcases hor with hl | hw
          · dsimp only at hl; rw [sc.connection, mid.live] at hl; cases hl
          · rw [sc.write] at hw; exact mid.write_closed hw
        head_ok := fun _ hr' => by cases hr'
        paused_ok := fun _ hr' => by cases hr'
        body_ok := fun _ _ hr' => by cases hr'
        discard_ok := fun _ _ => by rw [sc.rules]; exact cm.stop_requests
        errors_final := by rw [sc.rules]; exact cm.errors_final
      }
      refine ⟨evs1, { inv := hI2, user_push := ?_ }⟩
      rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
      · refine ⟨es1 ++ [Event.Error rd.number Error.Incomplete], hp1.trans hp2, fun e he => ?_⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact hno1 e h1
        · simp at h2; subst h2; trivial
      · exact ⟨es1, by simpa using hp1.trans hp2, hno1⟩
    | pausedEof _ r2 her eq =>
      subst eq
      exact ⟨evs1, { inv := eos_mid_of_end_requests mid r2 her, user_push := ⟨es1, hp1, hno1⟩ }⟩
    | discardEof hr hfc =>
      rcases finish_closure_core aR aM cB hH kK cC
          { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } s' hfc with rfl | hfp
      · exact ⟨evs1, {
          inv := {
            is_server := mid.is_server, cfg := mid.cfg, dec_server := mid.dec_server
            dec_config := mid.dec_config, dec_hb := mid.dec_hb, rules_inv := mid.rules_inv
            trace_ok := mid.trace_ok, exch := fun _ => mid.exch, no_handoff := fun _ => mid.no_handoff
            seg_bound := mid.seg_bound
            again_started := fun _ h => by rw [mid.not_again] at h; cases h
            again_seg := fun _ h => by rw [mid.not_again] at h; cases h
            stop_shape := fun _ h => ⟨(mid.stop_shape h).1, Or.inr rfl⟩
            closed_log := fun hor => by
              rcases hor with hl | hw
              · dsimp only at hl; rw [mid.live] at hl; cases hl
              · exact mid.write_closed hw
            head_ok := fun _ hr' => by cases hr'
            paused_ok := fun _ hr' => by cases hr'
            body_ok := fun _ _ hr' => by cases hr'
            discard_ok := fun _ _ => mid.discard_ok (Or.inl hr)
            errors_final := mid.errors_final
          }
          user_push := ⟨es1, hp1, hno1⟩
        }⟩
      · have hcl := hfp.rules
        have hri2 := Http1EngineRules.close_spec ch mid.rules_inv s'.rules hcl
        rw [Http1EngineRules.rules_close_eq] at hcl; simp only [ok_eq_ok] at hcl
        have hsp2 : s'.rules.stop_processing = true := by rw [← hcl]
        have herr2 : ErrorsFinal s'.rules := mid.errors_final.of_rows (by rw [← hcl]) (by rw [← hcl]) (by rw [← hcl])
        obtain ⟨evs2, hce⟩ := close_evs_of_stopped hri2 mid.trace_ok hsp2
        obtain ⟨es2, hp2, hq2⟩ := hfp.user_quiet
        refine ⟨evs1 ++ evs2, { inv := ?_, user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩ }⟩
        · rw [← List.append_assoc]
          exact ServerInv.of_dead (hfp.server.trans mid.is_server) (hfp.config.trans mid.cfg)
            (by rw [hfp.decoder]; exact mid.dec_server)
            (by rw [hfp.decoder]; exact mid.dec_config)
            (by rw [hfp.decoder]; exact mid.dec_hb)
            hce.rules_inv hce.trace_ok (by rw [hfp.segment]; exact mid.seg_bound)
            hfp.not_live hce.mem_close herr2
        · rcases List.mem_append.mp he with h1 | h2
          · exact hno1 e h1
          · exact noReqHead_of_benign (hq2 e h2).1
    | endedEof hr eq =>
      subst eq
      exact ⟨evs1, {
        inv := {
          is_server := mid.is_server, cfg := mid.cfg, dec_server := mid.dec_server
          dec_config := mid.dec_config, dec_hb := mid.dec_hb, rules_inv := mid.rules_inv
          trace_ok := mid.trace_ok, exch := fun _ => mid.exch, no_handoff := fun _ => mid.no_handoff
          seg_bound := mid.seg_bound
          again_started := fun _ h => by rw [mid.not_again] at h; cases h
          again_seg := fun _ h => by rw [mid.not_again] at h; cases h
          stop_shape := fun _ h => mid.stop_shape h
          closed_log := fun hor => by
            rcases hor with hl | hw
            · rw [mid.live] at hl; cases hl
            · exact mid.write_closed hw
          head_ok := fun _ hr' => by rw [hr] at hr'; cases hr'
          paused_ok := fun _ hr' => by rw [hr] at hr'; cases hr'
          body_ok := fun _ _ hr' => by rw [hr] at hr'; cases hr'
          discard_ok := fun _ _ => mid.discard_ok (Or.inr hr)
          errors_final := mid.errors_final
        }
        user_push := ⟨es1, hp1, hno1⟩
      }⟩

theorem server_read_message_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hrb : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hfull : ∀ held len, s.segment = some held →
      fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len →
      ¬ (held.at ≥ len) → s.reading.started = false → s.rules.pending.val < PENDING.val)
    (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ServerReadStepPost ctx s s' log evs := by
  cases read_message_server_effect aR aM cB hH kK cC s s' hI.is_server (hI.again_started hlive) b h with
  | eos hseg heos =>
    have hag_f : s.reading.again = false := by
      cases e : s.reading.again
      · rfl
      · exact absurd hseg (hI.again_seg hlive e)
    obtain ⟨evs, heos_p⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b heos
    obtain ⟨es, hp, hno⟩ := heos_p.user_push
    exact ⟨evs, { inv := heos_p.inv, user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
  | released hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel
    exact ⟨[], { inv := by simpa using hI', user_push := ⟨[], hu' ▸ Pushed.refl _, by simp⟩ }⟩
  | stepped hst held s0 s1 step d' i b3 hrp =>
    exact server_step_dispatch aR aM cB hH kK cC hI hlive hrb hst
      hrp.seg_eq hrp.bytes0 hrp.tail hrp.dec_step hrp.b3_eq hrp.disp
  | startedStepped hsf held len hlen hlt d0 hd0 s0 s1 step d' i b3 hrp =>
    have hhd : s.read = .Head := by
      rcases hrb with h1 | ⟨rd, h1⟩
      · exact h1
      · have hst := (hI.body_ok rd hlive h1).started; rw [hsf] at hst; cases hst
    have hm := decoder_request_meta s.decoder d0 hd0
    have hHat := (Http1Rfc.request_headAt ctx.scan s.decoder d0 hI.dec_hb hd0).1
    have hhd_ok := hI.head_ok hlive hhd
    have hplt := hfull held len hrp.seg_eq hlen hlt hsf
    have hI0 : ServerInv ctx
        { s with decoder := d0, reading := { s.reading with started := true } } log := {
      is_server := hI.is_server, cfg := hI.cfg
      dec_server := hm.1.server.trans hI.dec_server
      dec_config := hm.1.config.trans hI.dec_config
      dec_hb := hm.1.head_bounds.trans hI.dec_hb
      rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
      exch := hI.exch, no_handoff := hI.no_handoff, seg_bound := hI.seg_bound
      again_started := fun _ _ => rfl, again_seg := hI.again_seg
      stop_shape := hI.stop_shape, closed_log := hI.closed_log
      head_ok := fun _ _ => {
        open_req := hhd_ok.open_req, not_again := hhd_ok.not_again
        no_due := hhd_ok.no_due, started_head := fun _ => ⟨hplt, [], hHat⟩
      }
      paused_ok := fun _ hr => by rw [hhd] at hr; cases hr
      body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
      discard_ok := fun _ hr => by rcases hr with hr | hr <;> (rw [hhd] at hr; cases hr)
      errors_final := hI.errors_final
    }
    obtain ⟨evs, hsp⟩ := server_step_dispatch aR aM cB hH kK cC hI0 hlive hrb rfl
      hrp.seg_eq hrp.bytes0 hrp.tail hrp.dec_step hrp.b3_eq hrp.disp
    exact ⟨evs, { inv := hsp.inv, user_push := hsp.user_push }⟩

theorem server_receive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ServerReadStepPost ctx s s' log evs := by
  cases receive_server_effect aR aM cB hH kK cC s s' hI.is_server b h with
  | noop eq =>
    subst eq
    exact ⟨[], { inv := by simpa using hI, user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | readHead hr hfull hrm =>
    exact server_read_message_step aR aM cB hH kK cC hI hlive (Or.inl hr)
      (fun held len hsg hlen hlt hsf =>
        rules_full_false_lt s.rules hI.rules_inv.pend (hfull held len hsg hlen hlt hsf))
      b hrm
  | readBody rd hr hrm =>
    exact server_read_message_step aR aM cB hH kK cC hI hlive (Or.inr ⟨rd, hr⟩)
      (fun _ _ _ _ _ hsf => by
        have hst := (hI.body_ok rd hlive hr).started; rw [hsf] at hst; cases hst)
      b hrm
  | receiveData rd hr hrd =>
    obtain ⟨evs, hrd_p⟩ := server_receive_data_step aR aM cB hH kK cC hI hlive rd hr b hrd
    obtain ⟨es, hp, hno⟩ := hrd_p.user_push
    exact ⟨evs, { inv := hrd_p.inv, user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
  | pausedEos hr heos =>
    have hag_f := (hI.paused_ok hlive hr).not_again
    obtain ⟨evs, heos_p⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b heos
    obtain ⟨es, hp, hno⟩ := heos_p.user_push
    exact ⟨evs, { inv := heos_p.inv, user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
  | discardEos _ hseg heos =>
    have hag_f : s.reading.again = false := by
      cases e : s.reading.again
      · rfl
      · exact absurd hseg (hI.again_seg hlive e)
    obtain ⟨evs, heos_p⟩ := server_end_of_stream_step aR aM cB hH kK cC hI hlive hag_f b heos
    obtain ⟨es, hp, hno⟩ := heos_p.user_push
    exact ⟨evs, { inv := heos_p.inv, user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
  | discardDrop hr seg' hseg_b sc hu =>
    have hI1 : ServerInv ctx
        { s with segment := seg', carry := none, reading := { s.reading with again := false } } log := {
      is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch, no_handoff := hI.no_handoff
      seg_bound := fun held' h' => by
        obtain ⟨held, hsg, hbytes⟩ := hseg_b held' h'
        rw [hbytes]; exact hI.seg_bound held hsg
      again_started := fun _ h => by cases h
      again_seg := fun _ h => by cases h
      stop_shape := hI.stop_shape, closed_log := hI.closed_log
      head_ok := fun _ hr' => by rw [hr] at hr'; cases hr'
      paused_ok := fun _ hr' => by rw [hr] at hr'; cases hr'
      body_ok := fun _ _ hr' => by rw [hr] at hr'; cases hr'
      discard_ok := hI.discard_ok, errors_final := hI.errors_final
    }
    exact ⟨[], { inv := by simpa using hI1.of_sameCore sc,
                 user_push := ⟨[], hu ▸ Pushed.refl _, by simp⟩ }⟩
  | released hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel
    exact ⟨[], { inv := by simpa using hI', user_push := ⟨[], hu' ▸ Pushed.refl _, by simp⟩ }⟩

end ServerReadDispatch

end Http1EngineRuns
