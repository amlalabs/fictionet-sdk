import Http1Engine.Effect.Fields.MethodFacts
import Http1Engine.Effect.Rules.InterimReceived
import Http1Engine.Effect.Rules.FinalReceived
import Http1Engine.Effect.Rules.Switched
import Http1Engine.Effect.Rules.EmptyBody
import Http1Engine.Effect.Rules.ResponseError
import Http1Engine.Lemmas.Runs.Client.Inv

/-! # Client head- and body-read step preservation

Proves `ClientInvFull` preservation for `fail_body`, `finish_receive`,
`client_rejected`, `response_head`, and `receive_data`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientReadHead

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Postcondition of a client step that may close and pushes only `NoRespEvt` user events. -/
structure ClientNoRespStepPost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ClientEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  inv : ClientInvFull ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e

/-- Witness that an emitted `Event.ResponseHead num st eff` matches a logged final response. -/
structure RespHeadLoggedData (evs : List ClientEvent) (st : U16) where
  m : Bytes
  v : Version
  fs : List Field
  t : Bool
  mem : ClientEvent.recvResponse m st.val v fs t ∈ evs
  not_info : isInformational st.val = false

abbrev RespHeadLogged (evs : List ClientEvent) (st : U16) : Prop :=
  Nonempty (RespHeadLoggedData evs st)

/-- Witness that an emitted `Event.Interim num st eff` matches a logged interim response. -/
structure InterimLoggedData (evs : List ClientEvent) (st : U16) where
  m : Bytes
  v : Version
  fs : List Field
  mem : ClientEvent.recvResponse m st.val v fs false ∈ evs
  is_info : isInformational st.val = true

abbrev InterimLogged (evs : List ClientEvent) (st : U16) : Prop :=
  Nonempty (InterimLoggedData evs st)

/-- User-event push predicate for client read / advance steps. -/
structure ClientReadPushData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (evs : List ClientEvent) where
  es : List (Event B)
  pushed : Pushed s.user s'.user es
  on_resp : ∀ num st eff, Event.ResponseHead num st eff ∈ es → RespHeadLogged evs st
  on_interim : ∀ num st eff, Event.Interim num st eff ∈ es → InterimLogged evs st

abbrev ClientReadPush (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (evs : List ClientEvent) : Prop :=
  Nonempty (ClientReadPushData s s' evs)

/-- Postcondition of client read / dispatch / EOF / receive steps. -/
structure ClientReadStepPost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ClientEvent) : Prop where
  no_send : ∀ e ∈ evs, NoSendEv e
  inv : ClientInvFull ctx s' (log ++ evs)
  user_push : ClientReadPush s s' evs

theorem ClientReadPush.of_noResp {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {evs : List ClientEvent} {es : List (Event B)}
    (hp : Pushed s.user s'.user es) (hb : ∀ e ∈ es, NoRespEvt e) :
    ClientReadPush s s' evs :=
  ⟨{ es := es, pushed := hp,
     on_resp := fun _ _ _ hm => False.elim (hb _ hm),
     on_interim := fun _ _ _ hm => False.elim (hb _ hm) }⟩

theorem client_fail_body_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hclient : s.server = false) (hcfg : s.config = config)
    (hds : s.decoder.server = false) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log)
    (htr : ClientTraceOk ch config.failed_pipeline true log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hml : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max)
    (rd : Receiving) (reason : fictionet_engine_http1.Error) (status : U16)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    ∃ evs, ClientNoRespStepPost ctx s s' log evs := by
  obtain ⟨hf⟩ := client_fail_body_effect aR aM cB hH kK cC s s' hclient rd reason status h
  obtain ⟨es1, hp1, hb1⟩ := hf.user_push
  obtain ⟨evs, hcp⟩ := client_close_raw aR aM cB hH kK cC
    (hf.core.server.trans hclient) (hf.core.config.trans hcfg)
    (by rw [hf.core.decoder]; exact hds) (by rw [hf.core.decoder]; exact hdc)
    (by rw [hf.core.decoder]; exact hdhb) (hf.core.rules ▸ hri) htr
    (by rw [hf.core.segment]; exact hseg) hml hf.close
  obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
  refine ⟨evs, { evs_eq := hcp.evs_eq, inv := hcp.inv,
                 user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩ }⟩
  rcases List.mem_append.mp he with h1 | h2
  · exact hb1 e h1
  · exact noRespEvt_of_quiet (hb2 e h2)

/-- Bundled preconditions for `client_finish_receive_raw`. -/
structure ClientFinishRecvPre {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log : List ClientEvent) (rd : Receiving) : Prop where
  is_client : s.server = false
  cfg : s.config = config
  dec_server : s.decoder.server = false
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log
  trace_ok : ClientTraceOk ch config.failed_pipeline true log
  exch : ExchangesOk false s.exchanges s.oldest s.rules
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  meth_len : ∀ m ∈ outstandingMethods log, m.length ≤ Usize.max
  live : s.connection.live = true
  no_switch : ClientEvent.close ∉ log → ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e
  close_implies_ca : ClientEvent.close ∈ log → rd.after.close_after = true
  due_implies_ca : ClientEvent.close ∉ log → ClientEvent.closeDue ch log → rd.after.close_after = true
  read_stopped : rd.after.close_after = false → s.reading.started = false ∧ s.reading.again = false

theorem client_finish_receive_raw {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent} {rd : Receiving}
    (pre : ClientFinishRecvPre ctx s log rd) (trailers : Usize)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    ∃ evs, ClientNoRespStepPost ctx s s' log evs := by
  cases client_finish_receive_effect aR aM cB hH kK cC s s' pre.is_client rd trailers h with
  | closed _ s1 sc1 hcl hpush1 =>
    obtain ⟨es1, hp1, hb1⟩ := hpush1
    obtain ⟨evs, hcp⟩ := client_close_raw aR aM cB hH kK cC
      (sc1.server.trans pre.is_client) (sc1.config.trans pre.cfg)
      (by rw [sc1.decoder]; exact pre.dec_server) (by rw [sc1.decoder]; exact pre.dec_config)
      (by rw [sc1.decoder]; exact pre.dec_hb) (sc1.rules ▸ pre.rules_inv) pre.trace_ok
      (by rw [sc1.segment]; exact pre.seg_bound) pre.meth_len hcl
    obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
    refine ⟨evs, { evs_eq := hcp.evs_eq, inv := hcp.inv,
                   user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩ }⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact hb1 e h1
    · exact noRespEvt_of_quiet (hb2 e h2)
  | toHead hca sc1 hpush1 =>
    have hnc : ClientEvent.close ∉ log := fun hc => by rw [pre.close_implies_ca hc] at hca; cases hca
    have hndue : ¬ ClientEvent.closeDue ch log := fun hd => by rw [pre.due_implies_ca hnc hd] at hca; cases hca
    obtain ⟨hst_f, hag_f⟩ := pre.read_stopped hca
    exact ⟨[], {
      evs_eq := Or.inl rfl
      inv := {
        is_client := sc1.server.trans pre.is_client, cfg := sc1.config.trans pre.cfg
        dec_server := by rw [sc1.decoder]; exact pre.dec_server
        dec_config := by rw [sc1.decoder]; exact pre.dec_config
        dec_hb := by rw [sc1.decoder]; exact pre.dec_hb
        rules_inv := by simpa [sc1.rules] using pre.rules_inv, trace_ok := by simpa using pre.trace_ok
        exch := fun _ => by rw [sc1.exchanges, sc1.oldest, sc1.rules]; exact pre.exch
        seg_bound := by rw [sc1.segment]; exact pre.seg_bound
        again_started := fun _ _ ha => by rw [sc1.reading, hag_f] at ha; cases ha
        again_seg := fun _ _ ha => by rw [sc1.reading, hag_f] at ha; cases ha
        meth_len := by simpa using pre.meth_len
        closed_log := fun hor => by
          cases hor with
          | dead hl => rw [sc1.connection, pre.live] at hl; cases hl
          | paused hr => rw [sc1.read] at hr; cases hr
          | discard hr => rw [sc1.read] at hr; cases hr
          | ended hr => rw [sc1.read] at hr; cases hr
        no_switch := by simpa using pre.no_switch
        close_due_ok := fun _ hdue => absurd (by simpa using hdue) hndue
        head_ok := fun _ _ => {
          not_closed := by simpa using hnc, not_close_due := by simpa using hndue
          not_again := by rw [sc1.reading]; exact hag_f
          started_head := fun hs => by rw [sc1.reading, hst_f] at hs; cases hs
        }
        body_ok := fun _ _ hbd => by rw [sc1.read] at hbd; cases hbd
      }
      user_push := hpush1
    }⟩

theorem client_rejected_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    (framing : Option fictionet_proto_http1.http1.head.FramingError)
    (h : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s') :
    ∃ evs, ClientNoRespStepPost ctx s s' log evs := by
  obtain ⟨hr⟩ := client_rejected_effect aR aM cB hH kK cC s s' framing h
  obtain ⟨es1, hp1, hb1⟩ := hr.pre.user_push
  obtain ⟨evs, hcp⟩ := client_close_step aR aM cB hH kK cC (hI.of_sameCore hr.pre.core) hr.pre.close
  obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
  refine ⟨evs, { evs_eq := hcp.evs_eq, inv := hcp.inv,
                 user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩ }⟩
  rcases List.mem_append.mp he with h1 | h2
  · exact hb1 e h1
  · exact noRespEvt_of_quiet (hb2 e h2)

/-- Bundled preconditions for `client_response_head_step`. -/
structure ClientHeadPre {ch : Choices} {config : Config} (ctx : ClientCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent)
    (info : connection.Info) (m : Bytes) : Prop where
  is_client : s.server = false
  cfg : s.config = config
  dec_server : s.decoder.server = false
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.ClientInv config.failed_pipeline ch s.rules log
  trace_ok : ClientTraceOk ch config.failed_pipeline true log
  exch : ExchangesOk false s.exchanges s.oldest s.rules
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_seg : s.reading.again = true → s.segment ≠ none
  meth_len : ∀ m' ∈ outstandingMethods log, m'.length ≤ Usize.max
  live : s.connection.live = true
  read_head : s.read = .Head
  not_closed : ClientEvent.close ∉ log
  no_switch : ¬ ∃ e ∈ log, Http1EngineRules.ClientEvent.switches e
  not_close_due : ¬ ClientEvent.closeDue ch log
  row0 : Http1EngineRules.crowAt s.rules 0 = some info
  head_meth : (outstandingMethods log).head? = some m
  pend_pos : 0 < s.rules.pending.val

private theorem client_head_push_combine {s0 s1 s2 s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {evs : List ClientEvent} {respSt interimSt : Option U16}
    (hp12 : ClientHeadPush s1 s2 respSt interimSt)
    (hu01 : s1.user = s0.user)
    {es2 : List (Event B)} (hp2' : Pushed s2.user s'.user es2) (hb2 : ∀ e ∈ es2, NoRespEvt e)
    (hresp : ∀ st, respSt = some st → RespHeadLogged evs st)
    (hint : ∀ st, interimSt = some st → InterimLogged evs st) :
    ClientReadPush s0 s' evs :=
  ⟨{
    es := hp12.es ++ es2
    pushed := (hu01 ▸ hp12.pushed).trans hp2'
    on_resp := fun num st eff hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact hresp st (hp12.on_resp num st eff h1)
      · exact False.elim (hb2 _ h2)
    on_interim := fun num st eff hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact hint st (hp12.on_interim num st eff h1)
      · exact False.elim (hb2 _ h2)
  }⟩

theorem client_response_head_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    {info : connection.Info} {m : Bytes}
    (pre : ClientHeadPre ctx s log info m)
    {oc : Slice U8} {rows : Slice fictionet_proto_http1.http1.lines.Row}
    {sl : StatusLine} {fs : List Field} {kind : BodyKind}
    (hR : Http1Rfc.ResponseHeadReads ch oc s.decoder.response rows sl fs kind)
    (hf : framingF ch ⟨false, m, sl.code, fs⟩ = .ok kind)
    (hstop_emp : (s.decoder.response.kind = .None ∨ s.decoder.response.kind = .Length 0#u64) →
      s.reading.started = false ∧ s.reading.again = false)
    (hstop_body : KindHasBody s.decoder.response.kind →
      s.reading.started = true ∧ s.decoder.state ≠ .Head ∧
        ∀ a, s.decoder.state ≠ .Stopped a)
    (hwaits : KindHasBody s.decoder.response.kind → Unfinished s.decoder)
    (h : rules.Http1.response_head aR aM cB hH kK cC s = ok s') :
    ∃ evs, ClientReadStepPost ctx s s' log evs := by
  have hL := pre.rules_inv.live pre.not_closed pre.no_switch
  have hold := oldest_of_crowAt s.rules info (Nat.ne_of_gt pre.pend_pos) pre.rules_inv.start pre.row0
  cases client_response_head_effect aR aM cB hH kK cC s s' info hold h with
  | upgrade hu =>
    have hcode101 : sl.code = 101 := by rw [← hR.status, hu.status_101]; rfl
    obtain ⟨hstep, hri_sw⟩ := Http1EngineRules.switch_received_spec ch config.failed_pipeline
      pre.rules_inv pre.not_closed pre.no_switch pre.not_close_due
      m pre.head_meth sl.code (Or.inl hcode101) sl.version fs false hu.r_sw hu.switched
    have htr_sw := clientTraceOk_snoc_of pre.trace_ok hstep
    have hsm := rules_switched_meta s.rules hu.r_sw pre.rules_inv.start pre.pend_pos hu.switched
    have hnc_sw : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs false] := by
      simp [pre.not_closed]
    obtain ⟨hstep_cl, hri_cl⟩ := Http1EngineRules.client_close_event ch config.failed_pipeline
      hri_sw hsm.stop_requests hnc_sw
    have htr_cl := clientTraceOk_snoc_of htr_sw hstep_cl
    have hml_cl : ∀ m' ∈ outstandingMethods ((log ++ [.recvResponse m sl.code sl.version fs false]) ++ [.close]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_close (meth_len_snoc_switch pre.meth_len)
    have hd := exchanges_drop_oldest aR aM cB hH kK cC { s with rules := hu.r_sw } s.rules
      pre.exch pre.pend_pos hsm.pending hsm.first (Http1EngineRules.switched_fewer hu.switched)
      hu.s1 hu.drop
    have hint101 : ∀ st, some 101#u16 = some st →
        InterimLogged [.recvResponse m sl.code sl.version fs false, .close] st := by
      intro st heq; cases heq
      exact ⟨{ m := m, v := sl.version, fs := fs, mem := by simp [hcode101], is_info := by decide }⟩
    cases hu.tail with
    | handOver hand hho =>
      obtain ⟨evs2, hcp⟩ := client_hand_over_raw aR aM cB hH kK cC (s := { hu.s2 with read := .Paused })
        (hu.core12.server.trans (hd.server.trans pre.is_client))
        (hu.core12.config.trans (hd.config.trans pre.cfg))
        (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_server)
        (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_config)
        (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_hb)
        (by rw [hu.core12.rules, hd.rules]; exact hri_cl) htr_cl
        (by rw [hu.core12.segment, hd.segment]; exact pre.seg_bound) hml_cl hand hho
      have hevs2_nil : evs2 = [] := by
        rcases hcp.evs_eq with rfl | rfl
        · rfl
        · exfalso
          have := hcp.inv.trace_ok (log ++ [.recvResponse m sl.code sl.version fs false, .close]) .close []
            (by simp [List.append_assoc])
          exact this.1 (by simp)
      subst hevs2_nil
      obtain ⟨es3, hp3, hb3⟩ := hcp.user_quiet
      exact ⟨[.recvResponse m sl.code sl.version fs false, .close], {
        no_send := by simp [NoSendEv], inv := by simpa [List.append_assoc] using hcp.inv
        user_push := client_head_push_combine hu.push12 hd.user hp3
          (fun e he => noRespEvt_of_quiet (hb3 e he)) (fun _ hc => by cases hc) hint101
      }⟩
    | pending hand eq =>
      have hI' : ClientInvFull ctx { hu.s2 with read := .Paused, pending_handoff := some hand }
          ((log ++ [.recvResponse m sl.code sl.version fs false]) ++ [.close]) :=
        client_closed_inv (hu.core12.server.trans (hd.server.trans pre.is_client))
          (hu.core12.config.trans (hd.config.trans pre.cfg))
          (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_server)
          (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_config)
          (by rw [hu.core12.decoder, hd.decoder]; exact pre.dec_hb)
          (by rw [hu.core12.rules, hd.rules]; exact hri_cl) htr_cl
          (fun _ => by rw [hu.core12.exchanges, hu.core12.oldest, hu.core12.rules, hd.rules]; exact hd.exchanges)
          (by rw [hu.core12.segment, hd.segment]; exact pre.seg_bound)
          hml_cl (by simp) (Or.inr ⟨by simp, fun _ h0 => by cases h0⟩)
      exact ⟨[.recvResponse m sl.code sl.version fs false, .close], {
        no_send := by simp [NoSendEv], inv := by rw [eq]; simpa [List.append_assoc] using hI'
        user_push := by
          rw [eq]
          exact client_head_push_combine hu.push12 hd.user (Pushed.refl _)
            (by simp) (fun _ hc => by cases hc) hint101
      }⟩
  | invalidUpgrade _ s1 sc1 hcl hpush1 =>
    obtain ⟨es1, hp1, hb1⟩ := hpush1
    obtain ⟨evs, hcp⟩ := client_close_raw aR aM cB hH kK cC
      (sc1.server.trans pre.is_client) (sc1.config.trans pre.cfg)
      (by rw [sc1.decoder]; exact pre.dec_server) (by rw [sc1.decoder]; exact pre.dec_config)
      (by rw [sc1.decoder]; exact pre.dec_hb) (sc1.rules ▸ pre.rules_inv) pre.trace_ok
      (by rw [sc1.segment]; exact pre.seg_bound) pre.meth_len hcl
    obtain ⟨es2, hp2, hb2⟩ := hcp.user_quiet
    exact ⟨evs, {
      no_send := noSendEv_of_close_or_nil hcp.evs_eq, inv := hcp.inv
      user_push := ClientReadPush.of_noResp (hp1.trans hp2) (fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact (hb1 e h1).1
        · exact noRespEvt_of_quiet (hb2 e h2))
    }⟩
  | interim hi =>
    have hcode_ne101 : sl.code ≠ 101 := fun hc => hi.status_ne_101 (UScalar.eq_of_val_eq (hR.status.trans hc))
    have h1xx : isInformational sl.code = true := by
      unfold isInformational; rw [← hR.status]; simp [hi.status_1xx]
    have hk_none : kind = .none := framingF_interim_none hf h1xx hcode_ne101
    have hdk_none : s.decoder.response.kind = .None := by
      have hag := hR.body; rw [hk_none] at hag
      cases e : s.decoder.response.kind <;> rw [e] at hag <;> simp [Http1Bridge.Head.KindAgrees] at hag
    have hstops : responseEnds ch sl.version fs false →
        ((s.decoder.response.connection_close || hi.ends) || hi.faulty) = true := by
      intro hre
      cases interim_stops hR hk_none hre with
      | connClose hcl => simp [hcl]
      | afterClose haf => simp [hi.ends_iff.mpr haf]
      | faulty hft1 hft2 => simp [hi.faulty_iff.mpr ⟨hft1, hft2⟩]
    obtain ⟨hstep, hri_int⟩ := Http1EngineRules.interim_received_spec ch config.failed_pipeline
      pre.rules_inv pre.not_closed pre.no_switch pre.not_close_due
      m pre.head_meth sl.code h1xx hcode_ne101 sl.version fs _ hstops hi.r_int hi.interim_recv
    have htr_int := clientTraceOk_snoc_of pre.trace_ok hstep
    have hml_int : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs false]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_interim h1xx pre.meth_len
    have hnsw_int : ¬ ∃ e ∈ log ++ [.recvResponse m sl.code sl.version fs false],
        Http1EngineRules.ClientEvent.switches e :=
      client_noSwitch_snoc_interim h1xx hcode_ne101 pre.no_switch
    have hr_int_eq : hi.r_int.pending = s.rules.pending ∧ hi.r_int.first = s.rules.first := by
      have h0 := hi.interim_recv
      rw [Http1EngineRules.rules_interim_received_eq] at h0; simp only [ok_eq_ok] at h0
      rw [← h0]; exact ⟨rfl, rfl⟩
    cases hfc : hi.faulty || s.decoder.response.connection_close with
    | true =>
      obtain ⟨hc⟩ := hi.on_close hfc
      obtain ⟨es4, hp4, hb4⟩ := hc.user_push
      obtain ⟨evs2, hcp⟩ := client_close_raw aR aM cB hH kK cC
        (hc.core.server.trans (hi.core_s3.server.trans pre.is_client))
        (hc.core.config.trans (hi.core_s3.config.trans pre.cfg))
        (by rw [hc.core.decoder, hi.core_s3.decoder]; exact pre.dec_server)
        (by rw [hc.core.decoder, hi.core_s3.decoder]; exact pre.dec_config)
        (by rw [hc.core.decoder, hi.core_s3.decoder]; exact pre.dec_hb)
        (by rw [hc.core.rules, hi.core_s3.rules]; exact hri_int) htr_int
        (by rw [hc.core.segment, hi.core_s3.segment]; exact pre.seg_bound) hml_int hc.close
      obtain ⟨es5, hp5, hb5⟩ := hcp.user_quiet
      exact ⟨[.recvResponse m sl.code sl.version fs false] ++ evs2, {
        no_send := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · simp at h1; subst h1; exact trivial
          · exact noSendEv_of_close_or_nil hcp.evs_eq e h2
        inv := by simpa [List.append_assoc] using hcp.inv
        user_push := client_head_push_combine hi.push_s3 rfl (hp4.trans hp5)
          (fun e he => by
            rcases List.mem_append.mp he with h1 | h2
            · exact hb4 e h1
            · exact noRespEvt_of_quiet (hb5 e h2))
          (fun _ hc => by cases hc)
          (fun st heq => by
            cases heq
            exact ⟨{ m := m, v := sl.version, fs := fs, mem := by simp [hR.status],
                     is_info := by rw [hR.status]; exact h1xx }⟩)
      }⟩
    | false =>
      have heq3 := hi.on_stay hfc; rw [heq3]
      have hnf : hi.faulty = false ∧ s.decoder.response.connection_close = false := by
        simpa [Bool.or_eq_false_iff] using hfc
      have hndue_int : ¬ ClientEvent.closeDue ch (log ++ [.recvResponse m sl.code sl.version fs false]) := by
        rw [client_closeDue_snoc_recv_iff]
        rintro (hrc | ⟨-, hfi, -⟩)
        · rcases hrc with hc | hcc | hfr | ⟨hfi, -⟩
          · cases hc
          · have := hR.connection_close.mpr hcc; rw [hnf.2] at this; cases this
          · have := hi.faulty_iff.mpr (faulty_of_reuse hR hfr); rw [hnf.1] at this; cases this
          · rw [h1xx] at hfi; cases hfi
        · rw [h1xx] at hfi; cases hfi
      obtain ⟨hst_f, hag_f⟩ := hstop_emp (Or.inl hdk_none)
      have hnc_int : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs false] := by
        simp [pre.not_closed]
      exact ⟨[.recvResponse m sl.code sl.version fs false], {
        no_send := by simp [NoSendEv]
        inv := {
          is_client := hi.core_s3.server.trans pre.is_client, cfg := hi.core_s3.config.trans pre.cfg
          dec_server := by rw [hi.core_s3.decoder]; exact pre.dec_server
          dec_config := by rw [hi.core_s3.decoder]; exact pre.dec_config
          dec_hb := by rw [hi.core_s3.decoder]; exact pre.dec_hb
          rules_inv := by rw [hi.core_s3.rules]; exact hri_int, trace_ok := htr_int
          exch := fun _ => by
            rw [hi.core_s3.exchanges, hi.core_s3.oldest, hi.core_s3.rules]
            exact pre.exch.of_rules_eq hr_int_eq.2 hr_int_eq.1
              (Http1EngineRules.interim_received_fewer hi.interim_recv)
          seg_bound := by rw [hi.core_s3.segment]; exact pre.seg_bound
          again_started := fun _ _ ha => by rw [hi.core_s3.reading, hag_f] at ha; cases ha
          again_seg := fun _ _ ha => by rw [hi.core_s3.reading, hag_f] at ha; cases ha
          meth_len := hml_int
          closed_log := fun hor => by
            cases hor with
            | dead hl => rw [hi.core_s3.connection] at hl; dsimp only at hl; rw [pre.live] at hl; cases hl
            | paused hr => rw [hi.core_s3.read, pre.read_head] at hr; cases hr
            | discard hr => rw [hi.core_s3.read, pre.read_head] at hr; cases hr
            | ended hr => rw [hi.core_s3.read, pre.read_head] at hr; cases hr
          no_switch := fun _ => hnsw_int
          close_due_ok := fun _ hd => absurd hd hndue_int
          head_ok := fun _ _ => {
            not_closed := hnc_int, not_close_due := hndue_int
            not_again := by rw [hi.core_s3.reading]; exact hag_f
            started_head := fun hs => by rw [hi.core_s3.reading, hst_f] at hs; cases hs
          }
          body_ok := fun _ _ hbd => by rw [hi.core_s3.read, pre.read_head] at hbd; cases hbd
        }
        user_push := client_head_push_combine hi.push_s3 rfl (Pushed.refl _) (by simp)
          (fun _ hc => by cases hc)
          (fun st heq => by
            cases heq
            exact ⟨{ m := m, v := sl.version, fs := fs, mem := by simp [hR.status],
                     is_info := by rw [hR.status]; exact h1xx }⟩)
      }⟩
  | tunnel ht =>
    have hcode_ne101 : sl.code ≠ 101 := fun hc => ht.status_ne_101 (UScalar.eq_of_val_eq (hR.status.trans hc))
    have hfin : isInformational sl.code = false := by
      unfold isInformational; rw [← hR.status]; have := ht.not_1xx; simp; omega
    have hk_tun : kind = .tunnel := by
      have hag := hR.body; rw [ht.kind_tunnel] at hag
      cases kind <;> simp [Http1Bridge.Head.KindAgrees] at hag; rfl
    have hconn_succ := (framingF_tunnel_iff hf hcode_ne101).mp hk_tun
    obtain ⟨hstep, hri_sw⟩ := Http1EngineRules.switch_received_spec ch config.failed_pipeline
      pre.rules_inv pre.not_closed pre.no_switch pre.not_close_due
      m pre.head_meth sl.code (Or.inr hconn_succ) sl.version fs false ht.r_sw ht.switched
    have htr_sw := clientTraceOk_snoc_of pre.trace_ok hstep
    have hml_sw : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs false]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_switch pre.meth_len
    have hsm := rules_switched_meta s.rules ht.r_sw pre.rules_inv.start pre.pend_pos ht.switched
    have hd := exchanges_drop_oldest aR aM cB hH kK cC { s with rules := ht.r_sw } s.rules
      pre.exch pre.pend_pos hsm.pending hsm.first (Http1EngineRules.switched_fewer ht.switched)
      ht.s1 ht.drop
    obtain ⟨evs2, hcp⟩ := client_hand_over_raw aR aM cB hH kK cC
      (ht.core12.server.trans (hd.server.trans pre.is_client))
      (ht.core12.config.trans (hd.config.trans pre.cfg))
      (by rw [ht.core12.decoder, hd.decoder]; exact pre.dec_server)
      (by rw [ht.core12.decoder, hd.decoder]; exact pre.dec_config)
      (by rw [ht.core12.decoder, hd.decoder]; exact pre.dec_hb)
      (by rw [ht.core12.rules, hd.rules]; exact hri_sw) htr_sw
      (by rw [ht.core12.segment, hd.segment]; exact pre.seg_bound) hml_sw ht.hand ht.hand_over
    obtain ⟨es3, hp3, hb3⟩ := hcp.user_quiet
    exact ⟨[.recvResponse m sl.code sl.version fs false] ++ evs2, {
      no_send := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · simp at h1; subst h1; exact trivial
        · exact noSendEv_of_close_or_nil hcp.evs_eq e h2
      inv := by simpa [List.append_assoc] using hcp.inv
      user_push := client_head_push_combine ht.push12 hd.user hp3
        (fun e he => noRespEvt_of_quiet (hb3 e he))
        (fun st heq => by
          cases heq
          exact ⟨{ m := m, v := sl.version, fs := fs, t := false, mem := by simp [hR.status],
                   not_info := by rw [hR.status]; exact hfin }⟩)
        (fun _ hc => by cases hc)
    }⟩
  | final hfn =>
    have hcode_ne101 : sl.code ≠ 101 := fun hc => hfn.status_ne_101 (UScalar.eq_of_val_eq (hR.status.trans hc))
    have hfin : isInformational sl.code = false := by
      unfold isInformational; rw [← hR.status]; have := hfn.not_1xx; simp; omega
    have hk_ntun : kind ≠ .tunnel := by
      intro hk; subst hk; have hag := hR.body
      cases e : s.decoder.response.kind <;> rw [e] at hag <;> simp [Http1Bridge.Head.KindAgrees] at hag
      exact hfn.kind_ne_tunnel e
    have hk_nsw : kind ≠ .switched := framingF_ne_switched hf hcode_ne101
    have hdk_nsw : s.decoder.response.kind ≠ .Switched := by
      intro hsw; have hag := hR.body; rw [hsw] at hag
      cases kind <;> simp [Http1Bridge.Head.KindAgrees] at hag
      exact hk_nsw rfl
    have hconn_not : ¬ (m = str "CONNECT" ∧ isSuccessful sl.code = true) :=
      fun hc => hk_ntun ((framingF_tunnel_iff hf hcode_ne101).mpr hc)
    have hto_cl_eq : hfn.to_cl = toClose kind := by
      rw [hfn.to_cl_eq]
      have hag := hR.body
      cases hk : s.decoder.response.kind <;> rw [hk] at hag <;> cases kind <;>
        simp [Http1Bridge.Head.KindAgrees, toClose] at hag ⊢
    have hcloses_spec : responseEnds ch sl.version fs hfn.to_cl →
        ((info.close || ((hfn.after_close || s.decoder.response.connection_close) || hfn.faulty)) || hfn.to_cl) = true := by
      intro hre; rw [hto_cl_eq] at hre
      cases final_closes hR hk_ntun hk_nsw hre with
      | afterClose haf => simp [hfn.after_close_iff.mpr haf]
      | connClose hcc => simp [hcc]
      | faulty hft1 hft2 => simp [hfn.faulty_iff.mpr ⟨hft1, hft2⟩]
    have hreq_spec : (∃ m', ClientEvent.sendRequest m' true ∈ log) → sends log = finals log + 1 →
        ((info.close || ((hfn.after_close || s.decoder.response.connection_close) || hfn.faulty)) || hfn.to_cl) = true := by
      intro hex_cl hsf
      obtain ⟨info_last, hlast, hcl_last⟩ := hL.closeLast _ hex_cl.choose_spec pre.pend_pos
      have hp1 : s.rules.pending.val = 1 := by have := hL.count; omega
      rw [hp1] at hlast; simp only [Nat.sub_self] at hlast
      rw [pre.row0] at hlast; cases hlast
      simp [hcl_last]
    obtain ⟨hstep, hri_fin⟩ := Http1EngineRules.final_received_spec ch config.failed_pipeline
      pre.rules_inv pre.not_closed pre.no_switch pre.not_close_due
      m pre.head_meth sl.code hfin hconn_not sl.version fs hfn.to_cl _ hcloses_spec hreq_spec
      hfn.r_fin hfn.final_recv
    have htr_fin := clientTraceOk_snoc_of pre.trace_ok hstep
    have hml_fin : ∀ m' ∈ outstandingMethods (log ++ [.recvResponse m sl.code sl.version fs hfn.to_cl]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_final hfin pre.meth_len
    have hnsw_fin : ¬ ∃ e ∈ log ++ [.recvResponse m sl.code sl.version fs hfn.to_cl],
        Http1EngineRules.ClientEvent.switches e :=
      client_noSwitch_snoc_final hfin hconn_not pre.no_switch
    have hfm := rules_final_received_meta s.rules hfn.r_fin _ pre.rules_inv.start pre.pend_pos hfn.final_recv
    have hd := exchanges_drop_oldest aR aM cB hH kK cC { s with rules := hfn.r_fin } s.rules
      pre.exch pre.pend_pos hfm.pending hfm.first
      (Http1EngineRules.final_received_fewer hfn.final_recv) hfn.s1 hfn.drop
    have hdue_ca : ClientEvent.closeDue ch (log ++ [.recvResponse m sl.code sl.version fs hfn.to_cl]) →
        ((info.close || ((hfn.after_close || s.decoder.response.connection_close) || hfn.faulty)) || hfn.to_cl) = true := by
      rw [client_closeDue_snoc_recv_iff]
      rintro (hrc | ⟨hex_cl, -, hsf⟩)
      · exact hcloses_spec hrc.ends
      · exact hreq_spec hex_cl hsf
    have hkind_cases := empty_body_response_kind s.decoder.response.kind hfn.kind_ne_tunnel hdk_nsw hfn.empty_body
    have hnc_fin : ClientEvent.close ∉ log ++ [.recvResponse m sl.code sl.version fs hfn.to_cl] := by
      simp [pre.not_closed]
    have hs5_live : hfn.s5.connection.live = true := by
      rw [hfn.core15.connection]; dsimp only; rw [hd.connection]; exact pre.live
    rcases hkind_cases with ⟨hemp_t, hk_emp⟩ | ⟨hemp_f, hk_bd⟩
    · obtain ⟨he⟩ := hfn.on_empty hemp_t
      have hpre_fr : ClientFinishRecvPre ctx hfn.s5 (log ++ [.recvResponse m sl.code sl.version fs hfn.to_cl]) he.rd := {
        is_client := hfn.core15.server.trans (hd.server.trans pre.is_client)
        cfg := hfn.core15.config.trans (hd.config.trans pre.cfg)
        dec_server := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_server
        dec_config := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_config
        dec_hb := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_hb
        rules_inv := by rw [hfn.core15.rules, hd.rules]; exact hri_fin, trace_ok := htr_fin
        exch := by rw [hfn.core15.exchanges, hfn.core15.oldest, hfn.core15.rules, hd.rules]; exact hd.exchanges
        seg_bound := by rw [hfn.core15.segment, hd.segment]; exact pre.seg_bound
        meth_len := hml_fin, live := hs5_live, no_switch := fun _ => hnsw_fin
        close_implies_ca := fun hc => absurd hc hnc_fin
        due_implies_ca := fun _ hd0 => he.close_after_eq.trans (hdue_ca hd0)
        read_stopped := fun _ => by rw [hfn.core15.reading, hd.reading]; exact hstop_emp hk_emp
      }
      obtain ⟨evs2, hfr_p⟩ := client_finish_receive_raw aR aM cB hH kK cC hpre_fr 0#usize he.finish
      obtain ⟨es6, hp6, hb6⟩ := hfr_p.user_push
      exact ⟨[.recvResponse m sl.code sl.version fs hfn.to_cl] ++ evs2, {
        no_send := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · simp at h1; subst h1; exact trivial
          · exact noSendEv_of_close_or_nil hfr_p.evs_eq e h2
        inv := by simpa [List.append_assoc] using hfr_p.inv
        user_push := client_head_push_combine hfn.push15 hd.user hp6 hb6
          (fun st heq => by
            cases heq
            exact ⟨{ m := m, v := sl.version, fs := fs, t := hfn.to_cl, mem := by simp [hR.status],
                     not_info := by rw [hR.status]; exact hfin }⟩)
          (fun _ hc => by cases hc)
      }⟩
    · obtain ⟨hb⟩ := hfn.on_body hemp_f
      rw [hb.eq]
      obtain ⟨hst_t, hnh, hnst⟩ := hstop_body hk_bd
      exact ⟨[.recvResponse m sl.code sl.version fs hfn.to_cl], {
        no_send := by simp [NoSendEv]
        inv := {
          is_client := hfn.core15.server.trans (hd.server.trans pre.is_client)
          cfg := hfn.core15.config.trans (hd.config.trans pre.cfg)
          dec_server := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_server
          dec_config := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_config
          dec_hb := by rw [hfn.core15.decoder, hd.decoder]; exact pre.dec_hb
          rules_inv := by rw [hfn.core15.rules, hd.rules]; exact hri_fin, trace_ok := htr_fin
          exch := fun _ => by rw [hfn.core15.exchanges, hfn.core15.oldest, hfn.core15.rules, hd.rules]; exact hd.exchanges
          seg_bound := by rw [hfn.core15.segment, hd.segment]; exact pre.seg_bound
          again_started := fun _ _ _ => by rw [hfn.core15.reading, hd.reading]; exact hst_t
          again_seg := fun _ _ ha => by
            rw [hfn.core15.reading, hd.reading] at ha
            rw [hfn.core15.segment, hd.segment]; exact pre.again_seg ha
          meth_len := hml_fin
          closed_log := fun hor => by
            cases hor with
            | dead hl => rw [hs5_live] at hl; cases hl
            | paused hr => cases hr
            | discard hr => cases hr
            | ended hr => cases hr
          no_switch := fun _ => hnsw_fin
          close_due_ok := fun _ hd0 => ⟨{
            live := hs5_live
            stop_requests := by rw [hfn.core15.rules, hd.rules]; exact hfm.stop_on_close (hdue_ca hd0)
            rd := hb.rd, read_body := rfl, close_after := hb.close_after_eq.trans (hdue_ca hd0)
          }⟩
          head_ok := fun _ hhd => by cases hhd
          body_ok := fun rd' _ hbd => by
            cases hbd
            exact {
              not_closed := hnc_fin
              not_head := by rw [hfn.core15.decoder, hd.decoder]; exact hnh
              started := by rw [hfn.core15.reading, hd.reading]; exact hst_t
              not_stopped := by rw [hfn.core15.decoder, hd.decoder]; exact hnst
              to_close_after := fun htc => by rw [hb.close_after_eq]; rw [hb.to_close_eq] at htc; simp [htc]
              waits := by
                rw [hfn.core15.decoder, hd.decoder]
                exact ⟨(hwaits hk_bd).1, fun done => absurd done (hwaits hk_bd).2⟩
            }
        }
        user_push := client_head_push_combine hfn.push15 hd.user (Pushed.refl _) (by simp)
          (fun st heq => by
            cases heq
            exact ⟨{ m := m, v := sl.version, fs := fs, t := hfn.to_cl, mem := by simp [hR.status],
                     not_info := by rw [hR.status]; exact hfin }⟩)
          (fun _ hc => by cases hc)
      }⟩

theorem client_receive_data_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (rd : Receiving) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ClientInvFull ctx s' log ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e := by
  obtain ⟨sc, hpush⟩ := receive_data_client_effect aR aM cB hH kK cC s s' hI.is_client rd b h
  exact ⟨hI.of_sameCore_carry sc, hpush⟩

end ClientReadHead

end Http1EngineRuns
