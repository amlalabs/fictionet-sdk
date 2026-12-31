import Http1Engine.Lemmas.Runs.Server.ReadHead

/-! # Server invariants through decoder dispatch -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign octets_bytes tail_len)
open Http1EngineRules (finalCount recvCount)
open Http1Reports
local notation "Answer" => Result (Option fictionet_proto_http1.http1.head.RequestError)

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
    (hne : s1.val ≠ [])
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step d s1 = ok (step, d'))
    (hev : step.event = some .RequestHead) :
    Nonempty (StepHeadReqData ch d' s1) := by
  have hstep_hd := Http1Rfc.step_head (serverLim config.decoder.limits) ch ctx.strict ctx.invTe
    ctx.honorKA ctx.scan ctx.headBound ctx.fit32 d q hHat hds
    (by rw [hdc]; rfl) (by rw [hdc]; rfl) (by rw [hdc]; exact ctx.maxContent)
    s1 hne hstep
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
    (log evs : List ServerEvent) (answer : Answer) : Prop where
  report : Reports s s' answer
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧
    ∀ num, Event.RequestHead num ∈ es → ReqHeadLogged evs num

theorem processing_at_head {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (inv : ServerInv ctx s log) (live : s.connection.live = true) (head : s.read = .Head) :
    s.rules.stop_processing = false := by
  cases eq : s.rules.stop_processing
  · rfl
  · have reading := (inv.head_ok live head).open_req
    rw [inv.rules_inv.procReq eq] at reading
    cases reading

theorem server_step_dispatch {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hrb : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hstart : s.reading.started = true)
    (free : s.read = .Head → s.user.len.val + 6 ≤ USER.val)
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
    ∃ evs, ServerReadStepPost ctx s s' log evs (atHead s.read (ok (rejected step.event))) := by
  have hm := decoder_step_meta s.decoder s1 hstep
  have hwe : s.write ≠ .Ended := by
    intro hwe
    have hc := hI.closed_log (Or.inr hwe)
    rcases hrb with hhd | ⟨rd, hbd⟩
    · exact (hI.rules_inv.opened (processing_at_head hI hlive hhd)).1 hc
    · exact (hI.rules_inv.opened (hI.body_ok rd hlive hbd).open_proc).1 hc
  have hseg_b : olen held.bytes ≤ config.stream_segment.val := hI.seg_bound held hseg_eq
  have hseg' : ∀ held', (some { held with «at» := i } : Option (Held B)) = some held' →
      olen held'.bytes ≤ config.stream_segment.val := by
    intro held' h'; cases h'; exact hseg_b
  rcases hrb with hhd | ⟨rd, hbd⟩
  · have hhd_ok := hI.head_ok hlive hhd
    have headOrder : ReadOrder s.rules .Head := by
      rw [← hhd]
      exact hI.order hlive (processing_at_head hI hlive hhd)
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
            order := hI.order
            errors_final := hI.errors_final
          }
          report := by rw [hhd, hemp.event]; exact .same rfl
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | noneGaveUp _ hcl _ => rw [hemp.stop] at hcl; cases hcl
      | someEvent _ hev _ => rw [hemp.event] at hev; cases hev
    · have hstep_hd := Http1Rfc.step_head (serverLim config.decoder.limits) ch ctx.strict ctx.invTe
        ctx.honorKA ctx.scan ctx.headBound ctx.fit32 s.decoder q hHat hI.dec_server
        (by rw [hI.dec_config]; rfl) (by rw [hI.dec_config]; rfl)
        (by rw [hI.dec_config]; exact ctx.maxContent) s1 hne hstep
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
          order := hI.order
          errors_final := hI.errors_final
        }
        cases hdisp with
        | noneStay _ _ eq =>
          subst eq
          exact ⟨[], {
            inv := by rw [List.append_nil]; exact (hmid_inv).of_sameCore_below (by constructor <;> rfl)
            report := by rw [hhd, hev]; exact .same rfl
            user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
        | noneGaveUp _ _ hgu =>
          obtain ⟨sc, hu⟩ := gave_up_server_effect aR aM cB hH kK cC s_mid s' hI.is_server hgu
          exact ⟨[], { inv := by simpa using hmid_inv.of_sameCore sc,
                       report := by rw [hhd, hev]; exact .same hu
                       user_push := ⟨[], hu ▸ Pushed.refl _, by simp⟩ }⟩
        | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
      | requestHead hev =>
        cases hdisp with
        | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
        | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
        | someEvent ev hev' hdec =>
          rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
          have hsh := decoded_req_head_effect aR aM cB hH kK cC _ s' held.at hdec
          obtain ⟨hd_req⟩ := step_head_req_data hHat hI.dec_server hI.dec_config hne hstep hev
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
            order := headOrder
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
          exact ⟨evs, {
            inv := hsh_p.inv
            report := by rw [hhd, hev]; exact hsh_p.report.change_source rfl rfl
            user_push := hsh_p.user_push }⟩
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
            order := headOrder
            no_due := hhd_ok.no_due, write_not_ended := hwe, errors_final := hI.errors_final
          }
          obtain ⟨evs, hsr_p⟩ := server_rejected_step aR aM cB hH kK cC hpre err hsr
          obtain ⟨es, hp, hn⟩ := hsr_p.user_push
          exact ⟨evs, {
            inv := hsr_p.inv
            report := by rw [hhd, hev]; exact (hsr_p.report (free hhd)).change_source rfl rfl
            user_push := ⟨es, hp, fun num hm => False.elim (hn (.RequestHead num) hm)⟩ }⟩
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
        order := hI.order
        errors_final := hI.errors_final
      }
    refine hbsp.out.body_event.elim ?_ fun other => other.elim ?_ fun last => last.elim ?_ ?_
    · intro hev
      have hsn : step.stop = none := by
        by_contra hne
        exact absurd hev (hbsp.out.server_stop_event hI.dec_server hne)
      cases hdisp with
      | noneStay _ _ eq =>
        subst eq
        exact ⟨[], {
          inv := by rw [List.append_nil]; exact (hmid_inv hsn).of_sameCore_below (by constructor <;> rfl)
          report := by rw [hbd]; exact .same rfl
          user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
      | noneGaveUp _ hcl _ => rw [hsn] at hcl; cases hcl
      | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
    · rintro ⟨sp, hev⟩
      have hsn : step.stop = none := hbsp.out.content_unstopped sp hev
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
                      report := by rw [hbd]; exact .quiet hp (ordinary hno)
                      user_push := ⟨es, hp, fun num hm => False.elim (hno _ hm)⟩ }⟩
    · intro hev
      have hne := hbsp.out.end_stops hev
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
          order := by rw [sc_act.rules, sc_act.read]; exact hI.order hlive hbd_ok.open_proc
          errors_final := by rw [sc_act.rules]; exact hI.errors_final
        }
        have hfr_p := server_finish_receive_step aR aM cB hH kK cC hpre tr hfr
        obtain ⟨es, hp, hno⟩ := hfr_p.user_push
        exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], {
          inv := hfr_p.inv
          report := by rw [hbd]; exact .quiet (hu_act ▸ hp) (ordinary hno)
          user_push := ⟨es, hu_act ▸ hp, fun num hm => False.elim (hno _ hm)⟩
        }⟩
    · rintro ⟨err, hev⟩
      have hne := hbsp.out.broken_stops err hev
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
        have emitted := emit_core aR aM cB hH kK cC _ (Event.Error rd.number reason) s' hem
        have sc := emitted.left
        have hI1 : ServerInv ctx { s_mid with server := true, read := .Discard, rules := r } log := {
          is_server := rfl, cfg := hI.cfg
          dec_server := hm.server.trans hI.dec_server
          dec_config := hm.config.trans hI.dec_config
          dec_hb := hm.head_bounds.trans hI.dec_hb
          rules_inv := hri', trace_ok := hI.trace_ok
          exch := fun hl => (hI.exch hl).of_rules_eq cm.first cm.pending
            (Http1EngineRules.content_failed_fewer hcf)
          no_handoff := hI.no_handoff, seg_bound := hseg'
          again_started := fun _ h => by dsimp only [s_mid] at h; rw [hag_f] at h; cases h
          again_seg := fun _ h => by dsimp only [s_mid] at h; rw [hag_f] at h; cases h
          stop_shape := fun _ h => by rw [cm.stop_processing, hbd_ok.open_proc] at h; cases h
          closed_log := hI.closed_log
          head_ok := fun _ hr => by cases hr
          paused_ok := fun _ hr => by cases hr
          body_ok := fun _ _ hr => by cases hr
          discard_ok := fun _ _ => cm.stop_requests
          order := fun _ _ => (cm.order (hI.order hlive hbd_ok.open_proc)).waiting (by simp)
          errors_final := cm.errors_final
        }
        refine ⟨[], { inv := by simpa using hI1.of_sameCore sc, report := ?_, user_push := ?_ }⟩
        · rw [hbd]
          rcases emitted.right with ⟨-, hp⟩ | ⟨-, hp⟩ <;> exact .quiet hp rfl
        rcases emitted.right with ⟨-, hp⟩ | ⟨-, hp⟩
        · exact ⟨[Event.Error rd.number reason], hp, by simp⟩
        · exact ⟨[], hp, by simp⟩

end ServerReadDispatch

end Http1EngineRuns
