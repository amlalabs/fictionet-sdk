import Http1Engine.Lemmas.Runs.Client.ReadHead

/-! # Client decode dispatch, EOF, `read_message`, and `receive` step preservation

Proves `ClientInvFull` preservation for `client_step_dispatch`,
`client_end_of_stream_step`, `client_read_message_step`, and
`client_receive_step` using `Effect/Http1/ClientRead`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_bytes tail_len)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientReadDispatch

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Decoded response-head data extracted from `Http1Rfc.step_response_head`. -/
structure StepRespHeadData (ch : Choices) (m : Bytes)
    (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) where
  sl : StatusLine
  fs : List Field
  kind : BodyKind
  bytes : Slice U8
  rows : Slice fictionet_proto_http1.http1.lines.Row
  reads : Http1Rfc.ResponseHeadReads ch bytes d'.response rows sl fs kind
  framing : framingF ch ⟨false, m, sl.code, fs⟩ = .ok kind

private theorem step_resp_head_data {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {d d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {q m : Bytes} {m_sl s1 : Slice U8} {step : fictionet_proto_http1.http1.decoder.Step}
    (hq : Http1Rfc.HeadAt ctx.scan d q) (hds : d.server = false)
    (hmsb : Http1Bridge.sb m_sl = m)
    (hask : fictionet_proto_http1.http1.head.asked m_sl = ok d.asked)
    (hne : s1.val ≠ [])
    (hstep : fictionet_proto_http1.http1.decoder.Decoder.step d s1 = ok (step, d'))
    (hev : step.event = some .ResponseHead) :
    Nonempty (StepRespHeadData ch m d') := by
  have hstep_hd := Http1Rfc.step_response_head (serverLim config.decoder.limits) ch
    ctx.strict ctx.honorKA ctx.empty0 ctx.scan ctx.room ctx.fit32
    d q hq hds m_sl hask s1 hne hstep
  have hnm : (Http1BridgeLinesFacts.ref (Http1Rfc.cltB (serverLim config.decoder.limits))
      (q ++ Http1Bridge.sb s1)).out ≠ Http1BridgeLinesFacts.Out.more := by
    intro hm0; have h0 := (hstep_hd.1 hm0).1; rw [hev] at h0; cases h0
  have hdec := hstep_hd.2 hnm
  have hacc := hdec.2.1.mp hev
  revert hacc
  simp only [forall_exists_index]
  intro sl fs kind ah hch
  have hobs := (hdec.2.2 hev).2 sl fs kind ah hch
  obtain ⟨bytes, -, hreads, -⟩ := hobs
  revert hch
  simp only [Http1Rfc.ClientHead, forall_exists_index, and_imp]
  intro _ _ _ _ _ hf_raw _ _
  rw [hmsb] at hf_raw
  exact ⟨{ sl := sl, fs := fs, kind := kind, bytes := bytes, rows := _, reads := hreads, framing := hf_raw }⟩

private theorem body_waits {d d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {seg : Slice U8} {st : fictionet_proto_http1.http1.decoder.Step}
    (left : d.state ≠ .Length 0#u64) (away : d.state ≠ .Head) (live : ∀ a, d.state ≠ .Stopped a)
    (run : fictionet_proto_http1.http1.decoder.Decoder.step d seg = ok (st, d'))
    (goes : st.stop = none) :
    d'.state ≠ .Length 0#u64 ∧ (d'.state = .Finish →
      (core.option.Option.is_some st.event && core.option.Option.is_none st.stop) = true) := by
  have more : d.state ≠ .Finish := fun done => by
    simp [(Http1DecoderBody.step_finish d seg done run).2.1] at goes
  have waits := (decoder_step_body d seg away live run).out.waits ⟨left, more⟩
  refine ⟨waits.1, fun done => ?_⟩
  simp [goes, core.option.Option.is_some, core.option.Option.is_none,
    Option.isSome_iff_ne_none.mpr (waits.2 done)]

theorem client_step_dispatch {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hread : s.read = .Head ∨ ∃ rd, s.read = .Body rd)
    (hstart : s.reading.started = true)
    {held : Held B} {s1 : Slice U8}
    {step : fictionet_proto_http1.http1.decoder.Step}
    {d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES}
    {i : Usize} {b3 : Bool}
    (hseg : s.segment = some held)
    (hstep_dec : fictionet_proto_http1.http1.decoder.Decoder.step s.decoder s1 = ok (step, d'))
    (hb3_eq : b3 = core.option.Option.is_none step.stop)
    (hdisp : StepDispatchOutcome aR aM cB hH kK cC s s' held i d' step b3) :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  have hm := decoder_step_meta s.decoder s1 hstep_dec
  have hseg' : ∀ h0, (some { held with «at» := i } : Option (Held B)) = some h0 →
      olen h0.bytes ≤ config.stream_segment.val := by
    intro h0 heq; cases heq; exact hI.seg_bound held hseg
  rcases hread with hhd | ⟨rd, hbd⟩
  · have hhd_ok := hI.head_ok hlive hhd
    obtain ⟨hst⟩ := hhd_ok.started_head hstart
    have hnsw := hI.no_switch hhd_ok.not_closed
    have hL := hI.rules_inv.live hhd_ok.not_closed hnsw
    have hrow_spec : Http1EngineRules.ClientRow hst.m hst.info := by
      obtain ⟨hrowk⟩ := hL.rows 0 hst.pend_pos
      have h0' : hst.info = hrowk.info := Option.some.inj (hst.row0.symm.trans hrowk.at_k)
      have hm' : hst.m = hrowk.m := Option.some.inj
        (hst.head_meth.symm.trans (by rw [List.head?_eq_getElem?]; exact hrowk.mem))
      rw [h0', hm']
      exact hrowk.row_ok
    have hm_len : hst.m.length ≤ Usize.max := hI.meth_len hst.m (List.mem_of_head? hst.head_meth)
    obtain ⟨m_sl, hmsb⟩ := slice_of_bytes hst.m hm_len
    have hask_m : fictionet_proto_http1.http1.head.asked m_sl = ok s.decoder.asked := by
      rw [hst.asked_eq]
      exact asked_of_askedOf m_sl hst.info.asked (by rw [hmsb]; exact hrow_spec.asked)
    by_cases hempty : s1.val = []
    · have hemp := decoder_step_empty_head s.decoder s1 hst.head_at.state hempty hstep_dec
      cases hdisp with
      | noneStay _ _ eq =>
        subst eq
        refine ⟨[], {
          no_send := by simp
          inv := {
            is_client := hI.is_client, cfg := hI.cfg
            dec_server := hm.server.trans hI.dec_server
            dec_config := hm.config.trans hI.dec_config
            dec_hb := hm.head_bounds.trans hI.dec_hb
            rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
            exch := hI.exch, seg_bound := hseg'
            again_started := fun _ _ ha => by simp [hemp.event, core.option.Option.is_some] at ha
            again_seg := fun _ _ ha => by simp [hemp.event, core.option.Option.is_some] at ha
            meth_len := by simpa using hI.meth_len
            closed_log := fun h => by simpa using hI.closed_log (h.of_eq rfl rfl)
            no_switch := by simpa using hI.no_switch
            close_due_ok := fun hnc hdue =>
              let ⟨hd⟩ := hI.close_due_ok (by simpa using hnc) (by simpa using hdue)
              ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
                 read_body := hd.read_body, close_after := hd.close_after }⟩
            head_ok := fun _ _ => {
              not_closed := by simpa using hhd_ok.not_closed
              not_close_due := by simpa using hhd_ok.not_close_due
              not_again := by simp [hemp.event, core.option.Option.is_some]
              started_head := fun _ => ⟨{
                info := hst.info, m := hst.m, row0 := hst.row0
                head_meth := by simpa using hst.head_meth, pend_pos := hst.pend_pos
                asked_eq := by rw [hemp.decoder_eq]; exact hst.asked_eq
                q := hst.q, head_at := hemp.decoder_eq ▸ hst.head_at
              }⟩
            }
            body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
          }
          user_push := ClientReadPush.of_noResp (Pushed.refl _) (by simp)
        }⟩
      | noneGaveUp _ hcl _ => rw [hemp.stop] at hcl; cases hcl
      | someEvent _ hev _ => rw [hemp.event] at hev; cases hev
    · have hstep_hd := Http1Rfc.step_response_head (serverLim config.decoder.limits) ch
        ctx.strict ctx.honorKA ctx.empty0 ctx.scan ctx.room ctx.fit32
        s.decoder hst.q hst.head_at hI.dec_server m_sl hask_m s1 hempty hstep_dec
      have hstep_ent := decoder_step_head_enter s.decoder s1 hst.head_at.state hstep_dec
      let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
        { s with decoder := d', segment := some { held with «at» := i },
                 reading := { s.reading with
                   started := b3,
                   again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
      cases hstep_ent.client_event hI.dec_server with
      | none hev =>
        have hmid_inv : ClientInvFull ctx s_mid log := {
          is_client := hI.is_client, cfg := hI.cfg
          dec_server := hm.server.trans hI.dec_server
          dec_config := hm.config.trans hI.dec_config
          dec_hb := hm.head_bounds.trans hI.dec_hb
          rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
          exch := hI.exch, seg_bound := hseg'
          again_started := fun _ _ ha => by simp [s_mid, hev, core.option.Option.is_some] at ha
          again_seg := fun _ _ ha => by simp [s_mid, hev, core.option.Option.is_some] at ha
          meth_len := hI.meth_len, closed_log := fun h => hI.closed_log (h.of_eq rfl rfl)
          no_switch := hI.no_switch
          close_due_ok := fun hnc hdue =>
            let ⟨hd⟩ := hI.close_due_ok hnc hdue
            ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
               read_body := hd.read_body, close_after := hd.close_after }⟩
          head_ok := fun _ _ => {
            not_closed := hhd_ok.not_closed, not_close_due := hhd_ok.not_close_due
            not_again := by simp [s_mid, hev, core.option.Option.is_some]
            started_head := fun hst_b3 => by
              by_cases hmore : (Http1BridgeLinesFacts.ref (Http1Rfc.cltB (serverLim config.decoder.limits))
                  (hst.q ++ Http1Bridge.sb s1)).out = Http1BridgeLinesFacts.Out.more
              · have hha_ask : Http1Rfc.HeadAt ctx.scan d' (hst.q ++ Http1Bridge.sb s1) ∧
                    d'.asked = s.decoder.asked := by
                  have hm := hstep_hd.1 hmore
                  revert hm
                  simp only [and_imp]
                  intro _ _ _ hha _ hask
                  exact ⟨hha, hask⟩
                exact ⟨{ info := hst.info, m := hst.m, row0 := hst.row0, head_meth := hst.head_meth,
                         pend_pos := hst.pend_pos, asked_eq := hha_ask.2.trans hst.asked_eq,
                         q := hst.q ++ Http1Bridge.sb s1, head_at := hha_ask.1 }⟩
              · exfalso
                rcases (hstep_hd.2 hmore).1 with h1 | ⟨_, h1⟩ <;> (rw [hev] at h1; cases h1)
          }
          body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
        }
        cases hdisp with
        | noneStay _ _ eq =>
          subst eq
          exact ⟨[], { no_send := by simp, inv := by rw [List.append_nil]; exact (hmid_inv).of_sameCore_below (by constructor <;> rfl),
                       user_push := ClientReadPush.of_noResp (Pushed.refl _) (by simp) }⟩
        | noneGaveUp _ _ hgu =>
          have hrej := gave_up_client_head_effect aR aM cB hH kK cC s_mid s' hI.is_client hhd hgu
          obtain ⟨evs, hrp⟩ := client_rejected_step aR aM cB hH kK cC hmid_inv none hrej
          obtain ⟨es, hp, hb⟩ := hrp.user_push
          exact ⟨evs, { no_send := noSendEv_of_close_or_nil hrp.evs_eq, inv := hrp.inv,
                        user_push := ClientReadPush.of_noResp hp hb }⟩
        | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
      | responseHead hev =>
        cases hdisp with
        | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
        | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
        | someEvent ev hev' hdec =>
          rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
          have hrh := decoded_resp_head_effect aR aM cB hH kK cC s_mid s' held.at hdec
          obtain ⟨hrd⟩ := step_resp_head_data hst.head_at hI.dec_server hmsb hask_m hempty hstep_dec hev
          have hhe := hstep_ent.on_resp hev
          have hpre : ClientHeadPre ctx
              { s_mid with head_at := held.at, visible_fields := none } log hst.info hst.m := {
            is_client := hI.is_client, cfg := hI.cfg
            dec_server := hm.server.trans hI.dec_server
            dec_config := hm.config.trans hI.dec_config
            dec_hb := hm.head_bounds.trans hI.dec_hb
            rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
            exch := hI.exch hlive, seg_bound := hseg', again_seg := fun _ => by simp [s_mid]
            meth_len := hI.meth_len, live := hlive, read_head := hhd
            not_closed := hhd_ok.not_closed, no_switch := hnsw, not_close_due := hhd_ok.not_close_due
            row0 := hst.row0, head_meth := hst.head_meth, pend_pos := hst.pend_pos
          }
          obtain ⟨evs, hrp⟩ := client_response_head_step aR aM cB hH kK cC hpre hrd.reads hrd.framing
            (fun hk => by
              have hne0 := hhe.no_body_stops (by
                rcases hk with h | h
                · exact h ▸ .none
                · exact h ▸ .zero)
              cases hst0 : step.stop with
              | none => exact absurd hst0 hne0
              | some _ => dsimp only [s_mid]; rw [hb3_eq, hst0]; exact ⟨rfl, by simp [core.option.Option.is_none]⟩)
            (fun hk => by
              obtain ⟨hsn, hnh, hnst⟩ := hhe.has_body_runs hk
              exact ⟨by dsimp only [s_mid]; rw [hb3_eq, hsn]; rfl, hnh, hnst⟩)
            hhe.has_body_waits
            hrh
          obtain ⟨up⟩ := hrp.user_push
          exact ⟨evs, { no_send := hrp.no_send, inv := hrp.inv,
                        user_push := ⟨{ es := up.es, pushed := up.pushed,
                                        on_resp := up.on_resp, on_interim := up.on_interim }⟩ }⟩
      | rejectedResponse err hev =>
        cases hdisp with
        | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
        | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
        | someEvent ev hev' hdec =>
          rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
          obtain ⟨framing, hrej⟩ := decoded_rej_resp_effect aR aM cB hH kK cC s_mid s' err held.at hdec
          obtain ⟨hr⟩ := client_rejected_effect aR aM cB hH kK cC _ s' framing hrej
          obtain ⟨es1, hp1, hb1⟩ := hr.pre.user_push
          obtain ⟨evs, hcp⟩ := client_close_raw aR aM cB hH kK cC
            (hr.pre.core.server.trans hI.is_client) (hr.pre.core.config.trans hI.cfg)
            (by rw [hr.pre.core.decoder]; exact hm.server.trans hI.dec_server)
            (by rw [hr.pre.core.decoder]; exact hm.config.trans hI.dec_config)
            (by rw [hr.pre.core.decoder]; exact hm.head_bounds.trans hI.dec_hb)
            (by rw [hr.pre.core.rules]; exact hI.rules_inv) hI.trace_ok
            (by rw [hr.pre.core.segment]; exact hseg') hI.meth_len hr.pre.close
          obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
          exact ⟨evs, {
            no_send := noSendEv_of_close_or_nil hcp.evs_eq, inv := hcp.inv
            user_push := ClientReadPush.of_noResp (hp1.trans hp2) (fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact hb1 e h1
              · exact noRespEvt_of_quiet (hb2 e h2))
          }⟩
  · have hbd_ok := hI.body_ok rd hlive hbd
    have hbsp := decoder_step_body s.decoder s1 hbd_ok.not_head hbd_ok.not_stopped hstep_dec
    let s_mid : Http1 B H K C HEAD LINES PENDING USER WIRE :=
      { s with decoder := d', segment := some { held with «at» := i },
               reading := { s.reading with
                 started := b3,
                 again := (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) } }
    have hmid_body : step.stop = none → ClientInvFull ctx s_mid log := by
      intro hsn
      have hb3t : b3 = true := by rw [hb3_eq, hsn]; rfl
      exact {
        is_client := hI.is_client, cfg := hI.cfg
        dec_server := hm.server.trans hI.dec_server
        dec_config := hm.config.trans hI.dec_config
        dec_hb := hm.head_bounds.trans hI.dec_hb
        rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
        exch := hI.exch, seg_bound := hseg'
        again_started := fun _ _ _ => hb3t, again_seg := fun _ _ _ => by simp [s_mid]
        meth_len := hI.meth_len, closed_log := fun h => hI.closed_log (h.of_eq rfl rfl)
        no_switch := hI.no_switch
        close_due_ok := fun hnc hdue =>
          let ⟨hd⟩ := hI.close_due_ok hnc hdue
          ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
             read_body := hd.read_body, close_after := hd.close_after }⟩
        head_ok := fun _ hhd => by rw [hbd] at hhd; cases hhd
        body_ok := fun rd' _ hbd' => by
          rw [hbd] at hbd'; cases hbd'
          exact { not_closed := hbd_ok.not_closed, not_head := hbsp.not_head, started := hb3t,
                  not_stopped := hbsp.out.unstopped_live hsn, to_close_after := hbd_ok.to_close_after,
                  waits := body_waits hbd_ok.waits.1 hbd_ok.not_head hbd_ok.not_stopped hstep_dec hsn }
      }
    refine hbsp.out.body_event.elim ?_ fun other => other.elim ?_ fun last => last.elim ?_ ?_
    · intro hev
      cases hdisp with
      | noneStay _ hnc eq =>
        have hsn : step.stop = none := by
          cases hst0 : step.stop with
          | none => rfl
          | some a => exact absurd (hbsp.out.none_stop_close hev (by rw [hst0]; simp)) hnc
        subst eq
        exact ⟨[], { no_send := by simp, inv := by rw [List.append_nil]; exact (hmid_body hsn).of_sameCore_below (by constructor <;> rfl),
                     user_push := ClientReadPush.of_noResp (Pushed.refl _) (by simp) }⟩
      | noneGaveUp _ _ hgu =>
        have hfb := gave_up_client_body_effect aR aM cB hH kK cC s_mid s' hI.is_client rd hbd hgu
        obtain ⟨evs, hfp⟩ := client_fail_body_raw aR aM cB hH kK cC (s := s_mid)
          hI.is_client hI.cfg (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok hseg' hI.meth_len _ _ _ hfb
        obtain ⟨es, hp, hb⟩ := hfp.user_push
        exact ⟨evs, { no_send := noSendEv_of_close_or_nil hfp.evs_eq, inv := hfp.inv,
                      user_push := ClientReadPush.of_noResp hp hb }⟩
      | someEvent _ hev' _ => rw [hev] at hev'; cases hev'
    · rintro ⟨span, hev⟩
      have hsn := hbsp.out.content_unstopped span hev
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨c, b_rd, hrd⟩ := decoded_content_effect aR aM cB hH kK cC s_mid s' rd hbd span held.at hdec
        have hmid' := (hmid_body hsn).of_sameCore_carry (s' := { s_mid with read := .Body rd, carry := some c })
          { server := rfl, config := rfl, rules := rfl, read := hbd.symm, write := rfl,
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl,
            carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl }
        obtain ⟨hI', es, hp, hb⟩ := client_receive_data_step aR aM cB hH kK cC hmid' rd b_rd hrd
        exact ⟨[], { no_send := by simp, inv := by simpa using hI',
                     user_push := ClientReadPush.of_noResp hp hb }⟩
    · intro hev
      have hstop_ne := hbsp.out.end_stops hev
      have hst_f : b3 = false := by
        cases hst0 : step.stop with
        | none => exact absurd hst0 hstop_ne
        | some _ => rw [hb3_eq, hst0]; rfl
      have hag_f : (core.option.Option.is_some step.event && core.option.Option.is_none step.stop) = false := by
        cases hst0 : step.stop with
        | none => exact absurd hst0 hstop_ne
        | some _ => simp [core.option.Option.is_none]
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨s_a, tr, hact, hfr⟩ := decoded_end_body_effect aR aM cB hH kK cC s_mid s' rd hbd held.at hdec
        obtain ⟨sc_a, hu_a⟩ := active_core aR aM cB hH kK cC _ s_a hact
        have hpre : ClientFinishRecvPre ctx s_a log rd := {
          is_client := sc_a.server.trans hI.is_client, cfg := sc_a.config.trans hI.cfg
          dec_server := by rw [sc_a.decoder]; exact hm.server.trans hI.dec_server
          dec_config := by rw [sc_a.decoder]; exact hm.config.trans hI.dec_config
          dec_hb := by rw [sc_a.decoder]; exact hm.head_bounds.trans hI.dec_hb
          rules_inv := sc_a.rules ▸ hI.rules_inv, trace_ok := hI.trace_ok
          exch := by rw [sc_a.exchanges, sc_a.oldest, sc_a.rules]; exact hI.exch hlive
          seg_bound := by rw [sc_a.segment]; exact hseg'
          meth_len := hI.meth_len, live := sc_a.connection ▸ hlive, no_switch := hI.no_switch
          close_implies_ca := fun hc => absurd hc hbd_ok.not_closed
          due_implies_ca := fun hnc0 hdue => by
            obtain ⟨hd⟩ := hI.close_due_ok hnc0 hdue
            have hrd' := hd.read_body; rw [hbd] at hrd'; cases hrd'; exact hd.close_after
          read_stopped := fun _ => by rw [sc_a.reading]; exact ⟨hst_f, hag_f⟩
        }
        obtain ⟨evs, hfr_p⟩ := client_finish_receive_raw aR aM cB hH kK cC hpre tr hfr
        obtain ⟨es, hp, hb⟩ := hfr_p.user_push
        exact ⟨evs, { no_send := noSendEv_of_close_or_nil hfr_p.evs_eq, inv := hfr_p.inv,
                      user_push := ClientReadPush.of_noResp (hu_a ▸ hp) hb }⟩
    · rintro ⟨err, hev⟩
      cases hdisp with
      | noneStay hev' _ _ => rw [hev] at hev'; cases hev'
      | noneGaveUp hev' _ _ => rw [hev] at hev'; cases hev'
      | someEvent ev hev' hdec =>
        rw [hev] at hev'; simp only [Option.some.injEq] at hev'; subst hev'
        obtain ⟨reason, st_e, hfb⟩ := decoded_broken_body_client_effect aR aM cB hH kK cC s_mid s' rd hbd err held.at hdec
        obtain ⟨evs, hfp⟩ := client_fail_body_raw aR aM cB hH kK cC (s := { s_mid with read := .Body rd })
          hI.is_client hI.cfg (hm.server.trans hI.dec_server) (hm.config.trans hI.dec_config)
          (hm.head_bounds.trans hI.dec_hb) hI.rules_inv hI.trace_ok hseg' hI.meth_len rd reason st_e hfb
        obtain ⟨es, hp, hb⟩ := hfp.user_push
        exact ⟨evs, { no_send := noSendEv_of_close_or_nil hfp.evs_eq, inv := hfp.inv,
                      user_push := ClientReadPush.of_noResp hp hb }⟩

/-- Intermediate invariant between phase 1 (`Decoder.end` + `decoded`) and phase 2 of client `end_of_stream`. -/
structure ClientEosMidInv {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (log evs1 : List ClientEvent) : Prop where
  no_send : ∀ e ∈ evs1, NoSendEv e
  is_client : s1.server = false
  cfg : s1.config = config
  dec_server : s1.decoder.server = false
  dec_config : s1.decoder.config = config.decoder
  dec_hb : s1.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.ClientInv config.failed_pipeline ch s1.rules (log ++ evs1)
  trace_ok : ClientTraceOk ch config.failed_pipeline true (log ++ evs1)
  exch : s1.connection.live = true → ExchangesOk false s1.exchanges s1.oldest s1.rules
  seg_bound : ∀ held, s1.segment = some held → olen held.bytes ≤ config.stream_segment.val
  meth_len : ∀ m ∈ outstandingMethods (log ++ evs1), m.length ≤ Usize.max
  closed_log : ClientClosedReason s1 → ClientEvent.close ∈ log ++ evs1
  user_push : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoRespEvt e

private theorem client_eos_wrap {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log evs1 evs2 : List ClientEvent}
    (mid : ClientEosMidInv ctx s s1 log evs1)
    (hns2 : ∀ e ∈ evs2, NoSendEv e)
    (hI' : ClientInvFull ctx s' ((log ++ evs1) ++ evs2))
    {es2 : List (Event B)} (hp2 : Pushed s1.user s'.user es2) (hb2 : ∀ e ∈ es2, NoRespEvt e) :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  obtain ⟨es1, hp1, hb1⟩ := mid.user_push
  exact ⟨evs1 ++ evs2, {
    no_send := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact mid.no_send e h1
      · exact hns2 e h2
    inv := by simpa [List.append_assoc] using hI'
    user_push := ClientReadPush.of_noResp (hp1.trans hp2) (fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hb1 e h1
      · exact hb2 e h2)
  }⟩

theorem client_end_of_stream_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hbody_no_again : ∀ rd, s.read = .Body rd → s.reading.again = false) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  cases end_of_stream_client_effect aR aM cB hH kK cC s s' b h with
  | noop eq =>
    subst eq
    exact ⟨[], { no_send := by simp, inv := by simpa using hI,
                 user_push := ClientReadPush.of_noResp (Pushed.refl _) (by simp) }⟩
  | ran ending s1 hdec htail =>
    have hmid : ∃ evs1, ClientEosMidInv ctx s s1 log evs1 := by
      cases hdec with
      | skipped _ eq =>
        subst eq
        exact ⟨[], {
          no_send := by simp, is_client := hI.is_client, cfg := hI.cfg
          dec_server := hI.dec_server, dec_config := hI.dec_config, dec_hb := hI.dec_hb
          rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
          exch := hI.exch, seg_bound := hI.seg_bound, meth_len := by simpa using hI.meth_len
          closed_log := fun h => by simpa using hI.closed_log (h.of_eq rfl rfl)
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | decNone _ step d' hend _ eq =>
        subst eq
        have hdm := decoder_end_meta s.decoder hend
        exact ⟨[], {
          no_send := by simp, is_client := hI.is_client, cfg := hI.cfg
          dec_server := hdm.dmeta.server.trans hI.dec_server
          dec_config := hdm.dmeta.config.trans hI.dec_config
          dec_hb := hdm.dmeta.head_bounds.trans hI.dec_hb
          rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
          exch := hI.exch, seg_bound := hI.seg_bound, meth_len := by simpa using hI.meth_len
          closed_log := fun h => by simpa using hI.closed_log (h.of_eq rfl rfl)
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | decEvent _ step d' hend ev hev hdec =>
        have hdm := decoder_end_meta s.decoder hend
        let s_e : Http1 B H K C HEAD LINES PENDING USER WIRE :=
          { s with decoder := d', reading := { s.reading with started := false, settled := true } }
        rcases hdm.client_event hI.dec_server with h0 | h0
        · rw [hev] at h0; cases h0
        · rw [hev] at h0; simp only [Option.some.injEq] at h0; subst h0
          cases hsr : s.read with
          | Body rd =>
            obtain ⟨s_a, tr, hact, hfr⟩ := decoded_end_body_effect aR aM cB hH kK cC s_e s1 rd hsr 0#usize hdec
            obtain ⟨sc_a, hu_a⟩ := active_core aR aM cB hH kK cC _ s_a hact
            have hbd_ok := hI.body_ok rd hlive hsr
            have hpre : ClientFinishRecvPre ctx s_a log rd := {
              is_client := sc_a.server.trans hI.is_client, cfg := sc_a.config.trans hI.cfg
              dec_server := by rw [sc_a.decoder]; exact hdm.dmeta.server.trans hI.dec_server
              dec_config := by rw [sc_a.decoder]; exact hdm.dmeta.config.trans hI.dec_config
              dec_hb := by rw [sc_a.decoder]; exact hdm.dmeta.head_bounds.trans hI.dec_hb
              rules_inv := sc_a.rules ▸ hI.rules_inv, trace_ok := hI.trace_ok
              exch := by rw [sc_a.exchanges, sc_a.oldest, sc_a.rules]; exact hI.exch hlive
              seg_bound := by rw [sc_a.segment]; exact hI.seg_bound
              meth_len := hI.meth_len, live := sc_a.connection ▸ hlive, no_switch := hI.no_switch
              close_implies_ca := fun hc => absurd hc hbd_ok.not_closed
              due_implies_ca := fun hnc0 hdue => by
                obtain ⟨hd⟩ := hI.close_due_ok hnc0 hdue
                have hrd' := hd.read_body; rw [hsr] at hrd'; cases hrd'; exact hd.close_after
              read_stopped := fun _ => by rw [sc_a.reading]; exact ⟨rfl, hbody_no_again rd hsr⟩
            }
            obtain ⟨evs1, hfr_p⟩ := client_finish_receive_raw aR aM cB hH kK cC hpre tr hfr
            obtain ⟨es1, hp1, hb1⟩ := hfr_p.user_push
            exact ⟨evs1, {
              no_send := noSendEv_of_close_or_nil hfr_p.evs_eq
              is_client := hfr_p.inv.is_client, cfg := hfr_p.inv.cfg
              dec_server := hfr_p.inv.dec_server, dec_config := hfr_p.inv.dec_config
              dec_hb := hfr_p.inv.dec_hb, rules_inv := hfr_p.inv.rules_inv
              trace_ok := hfr_p.inv.trace_ok, exch := hfr_p.inv.exch
              seg_bound := hfr_p.inv.seg_bound, meth_len := hfr_p.inv.meth_len
              closed_log := hfr_p.inv.closed_log, user_push := ⟨es1, hu_a ▸ hp1, hb1⟩
            }⟩
          | Head | Paused | Discard | Ended =>
            have heq := decoded_nonbody_client_end_effect aR aM cB hH kK cC s_e s1
              (fun _ hc => by rw [hsr] at hc; cases hc) 0#usize hdec
            subst heq
            exact ⟨[], {
              no_send := by simp, is_client := hI.is_client, cfg := hI.cfg
              dec_server := hdm.dmeta.server.trans hI.dec_server
              dec_config := hdm.dmeta.config.trans hI.dec_config
              dec_hb := hdm.dmeta.head_bounds.trans hI.dec_hb
              rules_inv := by simpa using hI.rules_inv, trace_ok := by simpa using hI.trace_ok
              exch := hI.exch, seg_bound := hI.seg_bound, meth_len := by simpa using hI.meth_len
              closed_log := fun h => by simpa using hI.closed_log (h.of_eq rfl rfl)
              user_push := ⟨[], Pushed.refl _, by simp⟩
            }⟩
    obtain ⟨evs1, mid⟩ := hmid
    cases htail mid.is_client with
    | headEof _ heof =>
      obtain ⟨he⟩ := client_eof_effect aR aM cB hH kK cC s1 s' heof
      obtain ⟨es_e, hp_e, hb_e⟩ := he.user_push
      obtain ⟨evs2, hcp⟩ := client_close_raw aR aM cB hH kK cC
        (he.core.server.trans mid.is_client) (he.core.config.trans mid.cfg)
        (by rw [he.core.decoder]; exact mid.dec_server) (by rw [he.core.decoder]; exact mid.dec_config)
        (by rw [he.core.decoder]; exact mid.dec_hb) (he.core.rules ▸ mid.rules_inv) mid.trace_ok
        (by rw [he.core.segment]; exact mid.seg_bound) mid.meth_len he.close
      obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
      exact client_eos_wrap mid (noSendEv_of_close_or_nil hcp.evs_eq) hcp.inv (hp_e.trans hp2)
        (fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · obtain ⟨_, rfl⟩ := hb_e e h1; trivial
          · exact noRespEvt_of_quiet (hb2 e h2))
    | closeBodyClean _ _ s_e sc_e hcl hpush_e =>
      obtain ⟨es_e, hp_e, hb_e⟩ := hpush_e
      obtain ⟨evs2, hcp⟩ := client_close_raw aR aM cB hH kK cC
        (sc_e.server.trans mid.is_client) (sc_e.config.trans mid.cfg)
        (by rw [sc_e.decoder]; exact mid.dec_server) (by rw [sc_e.decoder]; exact mid.dec_config)
        (by rw [sc_e.decoder]; exact mid.dec_hb) (sc_e.rules ▸ mid.rules_inv) mid.trace_ok
        (by rw [sc_e.segment]; exact mid.seg_bound) mid.meth_len hcl
      obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
      exact client_eos_wrap mid (noSendEv_of_close_or_nil hcp.evs_eq) hcp.inv (hp_e.trans hp2)
        (fun e he => by rcases List.mem_append.mp he with h1 | h2; exact hb_e e h1; exact noRespEvt_of_quiet (hb2 e h2))
    | closeBodyBroken _ _ hfb =>
      obtain ⟨evs2, hfp⟩ := client_fail_body_raw aR aM cB hH kK cC
        (s := { s1 with connection := { s1.connection with peer_ended := true } })
        mid.is_client mid.cfg mid.dec_server mid.dec_config mid.dec_hb
        mid.rules_inv mid.trace_ok mid.seg_bound mid.meth_len _ _ _ hfb
      obtain ⟨es2, hp2, hb2⟩ := hfp.user_push
      exact client_eos_wrap mid (noSendEv_of_close_or_nil hfp.evs_eq) hfp.inv hp2 hb2
    | bodyIncomplete _ _ s_f hfb eq =>
      subst eq
      obtain ⟨evs2, hfp⟩ := client_fail_body_raw aR aM cB hH kK cC
        mid.is_client mid.cfg mid.dec_server mid.dec_config mid.dec_hb
        mid.rules_inv mid.trace_ok mid.seg_bound mid.meth_len _ _ _ hfb
      obtain ⟨hfb_e⟩ := client_fail_body_effect aR aM cB hH kK cC s1 s_f mid.is_client _ _ _ hfb
      have hcin_f : ClientEvent.close ∈ (log ++ evs1) ++ evs2 :=
        hfp.inv.closed_log (.dead (close_core aR aM cB hH kK cC hfb_e.mid s_f hfb_e.close).not_live)
      have hI'' : ClientInvFull ctx { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } }
          ((log ++ evs1) ++ evs2) :=
        client_closed_inv hfp.inv.is_client hfp.inv.cfg hfp.inv.dec_server hfp.inv.dec_config hfp.inv.dec_hb
          hfp.inv.rules_inv hfp.inv.trace_ok (fun hl => hfp.inv.exch hl) hfp.inv.seg_bound
          hfp.inv.meth_len hcin_f (Or.inr ⟨by simp, fun _ h0 => by cases h0⟩)
      obtain ⟨es2, hp2, hb2⟩ := hfp.user_push
      exact client_eos_wrap mid (noSendEv_of_close_or_nil hfp.evs_eq) hI'' hp2 hb2
    | pausedEof hr1 r_er her eq =>
      subst eq
      have hri2 := Http1EngineRules.client_end_requests_spec ch config.failed_pipeline mid.rules_inv r_er her
      rw [Http1EngineRules.rules_end_requests_eq] at her; simp only [ok_eq_ok] at her; subst her
      have hI' : ClientInvFull ctx
          { s1 with rules := { s1.rules with stop_requests := true }, read := .Ended,
                    connection := { s1.connection with peer_ended := true } } (log ++ evs1) :=
        client_closed_inv mid.is_client mid.cfg mid.dec_server mid.dec_config mid.dec_hb hri2 mid.trace_ok
          (fun hl => (mid.exch hl).of_rules_eq rfl rfl .refl) mid.seg_bound mid.meth_len
          (mid.closed_log (.paused hr1)) (Or.inr ⟨by simp, fun _ h0 => by cases h0⟩)
      exact client_eos_wrap (evs2 := []) mid (by simp) (by simpa using hI') (Pushed.refl _) (by simp)
    | discardEof hr1 hfc =>
      have hcin1 := mid.closed_log (.discard hr1)
      rcases finish_closure_core aR aM cB hH kK cC
          { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } s' hfc with rfl | hcl
      · have hI' : ClientInvFull ctx
            { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } (log ++ evs1) :=
          client_closed_inv mid.is_client mid.cfg mid.dec_server mid.dec_config mid.dec_hb mid.rules_inv mid.trace_ok
            (fun hl => mid.exch hl) mid.seg_bound mid.meth_len hcin1 (Or.inr ⟨by simp, fun _ h0 => by cases h0⟩)
        exact client_eos_wrap (evs2 := []) mid (by simp) (by simpa using hI') (Pushed.refl _) (by simp)
      · have hri2 := Http1EngineRules.client_close_spec ch config.failed_pipeline mid.rules_inv s'.rules hcl.rules
        have hI' : ClientInvFull ctx s' (log ++ evs1) :=
          client_closed_inv (hcl.server.trans mid.is_client) (hcl.config.trans mid.cfg)
            (by rw [hcl.decoder]; exact mid.dec_server) (by rw [hcl.decoder]; exact mid.dec_config)
            (by rw [hcl.decoder]; exact mid.dec_hb) hri2 mid.trace_ok
            (fun hl => by rw [hcl.not_live] at hl; cases hl)
            (by rw [hcl.segment]; exact mid.seg_bound) mid.meth_len hcin1 (Or.inl hcl.not_live)
        obtain ⟨es2, hp2, hb2⟩ := hcl.user_quiet
        exact client_eos_wrap (evs2 := []) mid (by simp) (by simpa using hI') hp2 (fun e he => noRespEvt_of_quiet (hb2 e he))
    | endedEof hr1 eq =>
      subst eq
      have hI' : ClientInvFull ctx s' (log ++ evs1) :=
        client_closed_inv mid.is_client mid.cfg mid.dec_server mid.dec_config mid.dec_hb mid.rules_inv mid.trace_ok
          (fun hl => mid.exch hl) mid.seg_bound mid.meth_len
          (mid.closed_log (.ended hr1))
          (Or.inr ⟨by rw [hr1]; simp, fun _ h0 => by rw [hr1] at h0; cases h0⟩)
      exact client_eos_wrap (evs2 := []) mid (by simp) (by simpa using hI') (Pushed.refl _) (by simp)

theorem client_read_message_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (hread : s.read = .Head ∨ ∃ rd, s.read = .Body rd) (b : Bool)
    (h : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  cases read_message_client_effect aR aM cB hH kK cC s s' hI.is_client b h with
  | eos hseg heos =>
    exact client_end_of_stream_step aR aM cB hH kK cC hI hlive
      (fun rd hr => by
        cases ha : s.reading.again
        · rfl
        · exact absurd hseg (hI.again_seg hlive (Or.inr ⟨rd, hr⟩) ha))
      b heos
  | released reason hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel (fun _ _ => reason)
    exact ⟨[], { no_send := by simp, inv := by simpa using hI',
                 user_push := ClientReadPush.of_noResp (by rw [hu']; exact Pushed.refl s.user : Pushed s.user s'.user []) (by simp) }⟩
  | extra hsf hcl =>
    have hhd : s.read = .Head := by
      rcases hread with h0 | ⟨rd, h0⟩
      · exact h0
      · have hst := (hI.body_ok rd hlive h0).started; rw [hsf] at hst; cases hst
    have hhd_ok := hI.head_ok hlive hhd
    have hnsw := hI.no_switch hhd_ok.not_closed
    obtain ⟨hstep_u, hri_u⟩ := Http1EngineRules.unsolicited_spec ch config.failed_pipeline
      hI.rules_inv hhd_ok.not_closed hnsw hhd_ok.not_close_due
    have htr_u := clientTraceOk_snoc_of hI.trace_ok hstep_u
    have hml_u := meth_len_snoc_unsolicited hI.meth_len
    obtain ⟨evs2, hcp⟩ := client_close_raw aR aM cB hH kK cC
      hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
      hri_u htr_u hI.seg_bound hml_u hcl
    obtain ⟨es, hp, hb⟩ := hcp.user_quiet
    exact ⟨[.recvUnsolicited] ++ evs2, {
      no_send := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · simp at h1; subst h1; exact trivial
        · exact noSendEv_of_close_or_nil hcp.evs_eq e h2
      inv := by simpa [List.append_assoc] using hcp.inv
      user_push := ClientReadPush.of_noResp hp (fun e he => noRespEvt_of_quiet (hb e he))
    }⟩
  | stepped hst held bs s1 step d' i b3 hrp =>
    exact client_step_dispatch aR aM cB hH kK cC hI hlive hread hst
      hrp.seg_eq hrp.dec_step hrp.b3_eq hrp.disp
  | startedStepped hsf held exchange ho d_resp hd_resp bs s1 step d' i b3 hrp =>
    have hhd : s.read = .Head := by
      rcases hread with h0 | ⟨rd, h0⟩
      · exact h0
      · have hst := (hI.body_ok rd hlive h0).started; rw [hsf] at hst; cases hst
    have hhd_ok := hI.head_ok hlive hhd
    have hnsw := hI.no_switch hhd_ok.not_closed
    obtain ⟨hpos, -, hrow0⟩ := crowAt_of_oldest s.rules exchange ho
    have hL := hI.rules_inv.live hhd_ok.not_closed hnsw
    obtain ⟨hrowk⟩ := hL.rows 0 hpos
    let m_bytes := hrowk.m
    have hm_head : (outstandingMethods log).head? = some m_bytes := by
      rw [List.head?_eq_getElem?]; exact hrowk.mem
    obtain ⟨hq0, hds0, hdc0, hask0⟩ := Http1Rfc.response_headAt ctx.scan s.decoder d_resp exchange.asked hI.dec_hb hd_resp
    have hI_resp : ClientInvFull ctx
        { s with decoder := d_resp, reading := { s.reading with started := true } } log := {
      is_client := hI.is_client, cfg := hI.cfg
      dec_server := hds0.trans hI.dec_server, dec_config := hdc0.trans hI.dec_config
      dec_hb := hq0.bounds, rules_inv := hI.rules_inv, trace_ok := hI.trace_ok
      exch := hI.exch, seg_bound := hI.seg_bound, again_started := fun _ _ _ => rfl
      again_seg := hI.again_seg, meth_len := hI.meth_len
      closed_log := fun h => hI.closed_log (h.of_eq rfl rfl)
      no_switch := hI.no_switch
      close_due_ok := fun hnc hdue =>
        let ⟨hd⟩ := hI.close_due_ok hnc hdue
        ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
           read_body := hd.read_body, close_after := hd.close_after }⟩
      head_ok := fun _ _ => {
        not_closed := hhd_ok.not_closed, not_close_due := hhd_ok.not_close_due
        not_again := hhd_ok.not_again
        started_head := fun _ => ⟨{
          info := exchange, m := m_bytes, row0 := hrow0, head_meth := hm_head
          pend_pos := hpos, asked_eq := hask0, q := [], head_at := hq0
        }⟩
      }
      body_ok := fun _ _ hr => by rw [hhd] at hr; cases hr
    }
    obtain ⟨evs, hsp⟩ := client_step_dispatch aR aM cB hH kK cC hI_resp hlive hread rfl
      hrp.seg_eq hrp.dec_step hrp.b3_eq hrp.disp
    obtain ⟨up⟩ := hsp.user_push
    exact ⟨evs, { no_send := hsp.no_send, inv := hsp.inv,
                  user_push := ⟨{ es := up.es, pushed := up.pushed,
                                  on_resp := up.on_resp, on_interim := up.on_interim }⟩ }⟩

theorem client_receive_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  cases receive_client_effect aR aM cB hH kK cC s s' b h with
  | noop eq =>
    subst eq
    exact ⟨[], { no_send := by simp, inv := by simpa using hI,
                 user_push := ClientReadPush.of_noResp (Pushed.refl _) (by simp) }⟩
  | readHead hr hrm =>
    exact client_read_message_step aR aM cB hH kK cC hI hlive (Or.inl hr) b hrm
  | readBody rd hr hrm =>
    exact client_read_message_step aR aM cB hH kK cC hI hlive (Or.inr ⟨rd, hr⟩) b hrm
  | receiveData rd _ hrd =>
    obtain ⟨hI', es, hp, hb⟩ := client_receive_data_step aR aM cB hH kK cC hI rd b hrd
    exact ⟨[], { no_send := by simp, inv := by simpa using hI',
                 user_push := ClientReadPush.of_noResp hp hb }⟩
  | pausedEos hr heos =>
    exact client_end_of_stream_step aR aM cB hH kK cC hI hlive
      (fun _ hc => by rw [hr] at hc; cases hc) b heos
  | discardEos hr _ heos =>
    exact client_end_of_stream_step aR aM cB hH kK cC hI hlive
      (fun _ hc => by rw [hr] at hc; cases hc) b heos
  | discardDrop hr seg' hseg_b sc hu =>
    have hcin := hI.closed_log (.discard hr)
    have hI1 : ClientInvFull ctx {
        s with
        segment := seg', carry := none
        reading := { s.reading with again := false }
      } log :=
      client_closed_inv hI.is_client hI.cfg hI.dec_server hI.dec_config hI.dec_hb
        hI.rules_inv hI.trace_ok hI.exch
        (fun held' h' => by obtain ⟨held, hsg, hbytes⟩ := hseg_b held' h'; rw [hbytes]; exact hI.seg_bound held hsg)
        hI.meth_len hcin (Or.inr ⟨by rw [hr]; simp, fun _ h0 => by rw [hr] at h0; cases h0⟩)
    exact ⟨[], { no_send := by simp, inv := by simpa using hI1.of_sameCore sc,
                 user_push := ClientReadPush.of_noResp (by rw [hu]; exact Pushed.refl s.user : Pushed s.user s'.user []) (by simp) }⟩
  | released reason hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel (by rintro - ⟨_, body⟩; simp [body] at reason)
    exact ⟨[], { no_send := by simp, inv := by simpa using hI',
                 user_push := ClientReadPush.of_noResp (by rw [hu']; exact Pushed.refl s.user : Pushed s.user s'.user []) (by simp) }⟩

end ClientReadDispatch

end Http1EngineRuns
