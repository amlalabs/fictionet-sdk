import Http1Engine.Lemmas.Runs.Client.ReadDispatch
import Http1Engine.Effect.Http1.Pull
import Http1Engine.Effect.Http1.SourceDown

/-! # Top-level client step preservation (`drive`, `request`, `advance`, `command`, lifecycle)

Proves `ClientInvFull` preservation for `drive`, `client_request`, `time`,
`take_below`, `give_down`, `pull`, `advance`, and `command` using the
`Effect/Http1/ClientWrite` and `Effect/Http1/ServerLifecycle` effect lemmas. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientDrive

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Postcondition of `client_drive_step`. -/
structure ClientDriveStepPost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ClientEvent) : Prop where
  no_send : ∀ e ∈ evs, NoSendEv e
  inv : ClientInvFull ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoRespEvt e

theorem client_drive_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ClientDriveStepPost ctx s s' log evs := by
  cases drive_client_effect aR aM cB hH kK cC s s' hI.is_client b h with
  | noop eq =>
    subst eq
    exact ⟨[], { no_send := by simp, inv := by simpa using hI,
                 user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | tick wb _ hem =>
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s' hem
    have hI' : ClientInvFull ctx s' log := hI.of_sameCore_write
      { server := sc.server, config := sc.config, rules := sc.rules, read := sc.read, write := rfl
        connection := sc.connection, decoder := sc.decoder, reading := sc.reading
        segment := sc.segment, carry := sc.carry, below := sc.below
        exchanges := sc.exchanges, oldest := sc.oldest, handoff := sc.handoff }
    refine ⟨[], { no_send := by simp, inv := by simpa using hI', user_push := ?_ }⟩
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact ⟨[Event.BodyMayProceed wb.number], hp, by simp [NoRespEvt]⟩
    · exact ⟨[], hp, by simp⟩
  | timeout hstop =>
    obtain ⟨run⟩ := stop_effect aR aM cB hH kK cC s s' hstop
    obtain ⟨sc_a, es_a, hp_a, h_a⟩ := abandon_response_core aR aM cB hH kK cC s run.s_ab run.abandon
    have hb_a : ∀ e ∈ es_a, NoRespEvt e := fun e he => by
      rcases h_a with rfl | ⟨_, _, rfl⟩
      · cases he
      · simp at he; subst he; simp [NoRespEvt]
    have hI_a := hI.of_sameCore sc_a
    obtain ⟨evs, hcp⟩ := client_half_close_finish_raw aR aM cB hH kK cC
      hI_a.is_client hI_a.cfg hI_a.dec_server hI_a.dec_config hI_a.dec_hb
      hI_a.rules_inv hI_a.trace_ok hI_a.exch hI_a.seg_bound hI_a.meth_len
      run.half_close run.finish_closure
    obtain ⟨es_b, hp_b, hb_b⟩ := hcp.user_quiet
    exact ⟨evs, {
      no_send := noSendEv_of_close_or_nil hcp.evs_eq, inv := hcp.inv
      user_push := ⟨es_a ++ es_b, hp_a.trans hp_b, fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hb_a e h1
        · exact noRespEvt_of_quiet (hb_b e h2)⟩
    }⟩

/-- Witness that a committed `client_request` logged `ClientEvent.sendRequest`. -/
structure ClientReqSentData (head : H) (method : fictionet_codec.parse.Span) (evs : List ClientEvent) where
  oc : Slice U8
  meth : Slice U8
  close : Bool
  octets_eq : hH.octets head = ok oc
  method_part : fields.part oc method.start method.end = ok meth
  mem : ClientEvent.sendRequest (Http1Bridge.sb meth) close ∈ evs

abbrev ClientReqSent (head : H) (method : fictionet_codec.parse.Span) (evs : List ClientEvent) : Prop :=
  Nonempty (ClientReqSentData hH head method evs)

/-- Postcondition of `client_request_step`. -/
structure ClientRequestStepPost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ClientEvent) (head : H) (method : fictionet_codec.parse.Span) (done : Bool) : Prop where
  inv : ClientInvFull ctx s' (log ++ evs)
  on_false : done = false → evs = [] ∧ s'.user = s.user
  on_true : done = true → ClientReqSent hH head method evs

theorem client_request_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (hlive : s.connection.live = true)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
    (rctx : RequestContext) (done : Bool)
    (h : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait rctx = ok (done, s')) :
    ∃ evs, ClientRequestStepPost hH ctx s s' log evs head line.method done := by
  cases client_request_effect aR aM cB hH kK cC s s' hI.is_client head line room kind wait rctx done h with
  | refused hd sc hu =>
    subst hd
    exact ⟨[], { inv := by simpa using hI.of_sameCore sc,
                 on_false := fun _ => ⟨rfl, hu⟩, on_true := fun hc => by cases hc }⟩
  | afterSendReq d =>
    have hI1 := hI.of_sameCore d.core1
    have hallow1 : connection.Rules.request_allowed d.s1.rules = ok true := d.core1.rules ▸ d.allow
    obtain ⟨hstop0, -, -, hpend_lt⟩ := Http1EngineRules.request_allowed_true hallow1
    obtain ⟨hcl0, hsw0, -, -⟩ := hI1.rules_inv.open_ hstop0
    have hL1 := hI1.rules_inv.live hcl0 hsw0
    have hmf' := method_facts_client d.enc.meth
    have hmf := d.enc_some.method_facts
    rw [hmf'.eq] at hmf; simp only [ok_eq_ok, Prod.mk.injEq] at hmf
    obtain ⟨hask_eq, hsafe_eq, hidem_eq⟩ := hmf
    have hrow : Http1EngineRules.ClientRow (Http1Bridge.sb d.enc.meth) d.info :=
      ⟨by rw [d.info_asked, ← hask_eq]; exact hmf'.asked_of,
       by rw [d.info_traits, d.enc_some.idem_eq, ← hidem_eq]; exact hmf'.idem_eq⟩
    obtain ⟨ho1_eq, hstep, hri2⟩ := Http1EngineRules.send_request_spec ch config.failed_pipeline
      hI1.rules_inv hallow1 (Http1Bridge.sb d.enc.meth) d.info.close d.info hrow rfl (d.o1, d.r2) d.send_req
    dsimp only at ho1_eq
    obtain ⟨-, r_ins, hins_r, hr2_eq⟩ := Http1EngineRules.send_request_ok hI1.rules_inv.start hpend_lt d.send_req
    dsimp only at hr2_eq
    have hsr_pf : d.r2.first = d.s1.rules.first ∧ d.r2.pending.val = d.s1.rules.pending.val + 1 ∧
        (∀ k < d.s1.rules.pending.val, Http1EngineRules.crowAt d.r2 k = Http1EngineRules.crowAt d.s1.rules k) := by
      rw [hr2_eq]
      refine ⟨hins_r.first, hins_r.pending, fun k hk => ?_⟩
      have hci := Http1EngineRules.crow_insert hins_r hI1.rules_inv.start hpend_lt k (by omega)
      simp [Nat.ne_of_lt hk] at hci; exact hci
    have hnext_mod : d.s1.rules.next_number.val = (d.s1.rules.first.val + d.s1.rules.pending.val) % 2 ^ 64 := by
      rw [hL1.next, hL1.first, hL1.count]; simp [Nat.add_mod]
    obtain ⟨kept, ⟨htail⟩⟩ := d.on_some d.s1.rules.next_number ho1_eq
    have hip := http1_insert_ok aR aM cB hH kK cC (s := { d.s1 with rules := d.r2 }) (r_old := d.s1.rules)
      (hI1.exch (d.core1.connection ▸ hlive))
      (Http1EngineRules.send_took hI1.rules_inv.start hpend_lt hnext_mod d.send_req).2
      htail.insert_call
    have ⟨hd_t, hsc2⟩ : done = true ∧ SameCore { htail.s2 with write := s'.write } s' := by
      rcases htail.after with ⟨hn, -⟩ | ⟨-, hd_t, hsc2, -⟩
      · exact absurd hn hip.is_some
      · exact ⟨hd_t, hsc2⟩
    have htr2 := clientTraceOk_snoc_of hI1.trace_ok hstep
    have hml2 : ∀ m' ∈ outstandingMethods (log ++ [.sendRequest (Http1Bridge.sb d.enc.meth) d.info.close]),
        m'.length ≤ Usize.max :=
      meth_len_snoc_send hI1.meth_len (by unfold Http1Bridge.sb; simp)
    have hnsw2 : ¬ ∃ e ∈ log ++ [.sendRequest (Http1Bridge.sb d.enc.meth) d.info.close],
        Http1EngineRules.ClientEvent.switches e :=
      client_noSwitch_snoc_send hsw0
    have hndue2 : ¬ ClientEvent.closeDue ch (log ++ [.sendRequest (Http1Bridge.sb d.enc.meth) d.info.close]) :=
      client_closeDue_snoc_send
    have hnc2 : ClientEvent.close ∉ log ++ [.sendRequest (Http1Bridge.sb d.enc.meth) d.info.close] := by
      simp [hcl0]
    exact ⟨[.sendRequest (Http1Bridge.sb d.enc.meth) d.info.close], {
      inv := {
        is_client := hsc2.server.trans (hip.server.trans hI1.is_client)
        cfg := hsc2.config.trans (hip.config.trans hI1.cfg)
        dec_server := by rw [hsc2.decoder, hip.decoder]; exact hI1.dec_server
        dec_config := by rw [hsc2.decoder, hip.decoder]; exact hI1.dec_config
        dec_hb := by rw [hsc2.decoder, hip.decoder]; exact hI1.dec_hb
        rules_inv := by rw [hsc2.rules, hip.rules]; exact hri2, trace_ok := htr2
        exch := fun _ => by rw [hsc2.exchanges, hsc2.oldest, hsc2.rules, hip.rules]; exact hip.exchanges
        seg_bound := by rw [hsc2.segment, hip.segment]; exact hI1.seg_bound
        again_started := fun hl hr0 => by
          rw [hsc2.reading, hip.reading]
          exact hI1.again_started (hip.connection ▸ hsc2.connection ▸ hl) (hip.read ▸ hsc2.read ▸ hr0)
        again_seg := fun hl hr0 => by
          rw [hsc2.reading, hip.reading, hsc2.segment, hip.segment]
          exact hI1.again_seg (hip.connection ▸ hsc2.connection ▸ hl) (hip.read ▸ hsc2.read ▸ hr0)
        meth_len := hml2
        closed_log := fun hor => by
          cases hor with
          | dead hl => rw [hsc2.connection, hip.connection, d.core1.connection, hlive] at hl; cases hl
          | paused hr => exact absurd (hI1.closed_log (.paused (hip.read ▸ hsc2.read ▸ hr))) hcl0
          | discard hr => exact absurd (hI1.closed_log (.discard (hip.read ▸ hsc2.read ▸ hr))) hcl0
          | ended hr => exact absurd (hI1.closed_log (.ended (hip.read ▸ hsc2.read ▸ hr))) hcl0
        no_switch := fun _ => hnsw2
        close_due_ok := fun _ hd0 => absurd hd0 hndue2
        head_ok := fun _ hhd => by
          have h0 := hI1.head_ok (d.core1.connection ▸ hlive) (hip.read ▸ hsc2.read ▸ hhd)
          refine { not_closed := hnc2, not_close_due := hndue2,
                   not_again := by rw [hsc2.reading, hip.reading]; exact h0.not_again,
                   started_head := fun hs => ?_ }
          obtain ⟨hs0⟩ := h0.started_head (by rw [← hip.reading, ← hsc2.reading]; exact hs)
          exact ⟨{
            info := hs0.info, m := hs0.m
            row0 := by rw [hsc2.rules, hip.rules, hsr_pf.2.2 0 hs0.pend_pos]; exact hs0.row0
            head_meth := by
              rw [Http1EngineRules.om_send,
                  List.head?_append_of_ne_nil _ (by intro he; have hm0 := hs0.head_meth; rw [he] at hm0; cases hm0)]
              exact hs0.head_meth
            pend_pos := by rw [hsc2.rules, hip.rules, hsr_pf.2.1]; omega
            asked_eq := by rw [hsc2.decoder, hip.decoder]; exact hs0.asked_eq
            q := hs0.q, head_at := by rw [hsc2.decoder, hip.decoder]; exact hs0.head_at
          }⟩
        body_ok := fun rd _ hbd => by
          have h0 := hI1.body_ok rd (d.core1.connection ▸ hlive) (hip.read ▸ hsc2.read ▸ hbd)
          exact { not_closed := hnc2, not_head := by rw [hsc2.decoder, hip.decoder]; exact h0.not_head,
                  started := by rw [hsc2.reading, hip.reading]; exact h0.started,
                  not_stopped := by rw [hsc2.decoder, hip.decoder]; exact h0.not_stopped,
                  to_close_after := h0.to_close_after,
                  waits := by rw [hsc2.decoder, hip.decoder, hsc2.reading, hip.reading]; exact h0.waits }
      }
      on_false := fun hf => by rw [hd_t] at hf; cases hf
      on_true := fun _ => ⟨{ oc := d.enc.octets, meth := d.enc.meth, close := d.info.close,
                             octets_eq := d.enc_some.octets_eq, method_part := d.enc_some.method_part,
                             mem := by simp }⟩
    }⟩

/-! ## The six engine step theorems (client) -/

theorem client_time_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    ClientInvFull ctx s' log :=
  hI.of_sameCore (http1_time_core aR aM cB hH kK cC s s' now h).1

theorem client_take_below_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (ev : fictionet_interface_byte_stream.Event B)
    (h : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok s') :
    ClientInvFull ctx s' log := by
  cases http1_take_below_effect aR aM cB hH kK cC s s' ev h with
  | sameCore sc _ => exact hI.of_sameCore_below sc
  | loaded held _ hle eq =>
    subst eq
    exact {
      is_client := hI.is_client, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch
      seg_bound := fun held' hh => by cases hh; rw [← hI.cfg]; exact hle
      again_started := hI.again_started, again_seg := fun _ _ _ => by simp
      meth_len := hI.meth_len, closed_log := fun h => hI.closed_log (h.of_eq rfl rfl), no_switch := hI.no_switch
      close_due_ok := fun hnc hdue =>
        let ⟨hd⟩ := hI.close_due_ok hnc hdue
        ⟨{ live := hd.live, stop_requests := hd.stop_requests, rd := hd.rd,
           read_body := hd.read_body, close_after := hd.close_after }⟩
      head_ok := fun hl hhd =>
        let h0 := hI.head_ok hl hhd
        { not_closed := h0.not_closed, not_close_due := h0.not_close_due,
          not_again := h0.not_again,
          started_head := fun hs =>
            let ⟨hs0⟩ := h0.started_head hs
            ⟨{ info := hs0.info, m := hs0.m, row0 := hs0.row0, head_meth := hs0.head_meth,
               pend_pos := hs0.pend_pos, asked_eq := hs0.asked_eq, q := hs0.q, head_at := hs0.head_at }⟩ }
      body_ok := fun rd hl hbd =>
        let h0 := hI.body_ok rd hl hbd
        { not_closed := h0.not_closed, not_head := h0.not_head, started := h0.started,
          not_stopped := h0.not_stopped, to_close_after := h0.to_close_after,
          waits := h0.waits }
    }

theorem client_give_down_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    {r : Option (fictionet_interface_byte_stream.Command B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.give_below aR aM cB hH kK cC s = ok r) :
    ClientInvFull ctx r.2 log :=
  hI.of_sameCore (http1_give_down_core aR aM cB hH kK cC s h).1

theorem client_pull_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log)
    {r : Option (Event B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.give_above aR aM cB hH kK cC s = ok r) :
    ClientInvFull ctx r.2 log :=
  hI.of_sameCore (http1_pull_core aR aM cB hH kK cC s h)

private theorem respHeadLogged_to_exists {evs : List ClientEvent} {st : U16}
    (h : RespHeadLogged evs st) :
    ∃ m' v' fs' t', ClientEvent.recvResponse m' st.val v' fs' t' ∈ evs ∧
      isInformational st.val = false := by
  obtain ⟨h⟩ := h
  refine ⟨h.m, h.v, h.fs, ?_⟩
  exact ⟨h.t, h.mem, h.not_info⟩

/-- Postcondition of `rules.Http1.advance` on a client engine. -/
structure ClientAdvanceData {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) where
  evs : List ClientEvent
  no_send : ∀ e ∈ evs, NoSendEv e
  inv : ClientInvFull ctx s' (log ++ evs)
  push : ClientReadPush s s' evs

abbrev ClientAdvancePost {ch : Choices} {config : Config}
    (ctx : ClientCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ClientEvent) : Prop :=
  Nonempty (ClientAdvanceData ctx s s' log)

theorem client_advance_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (b : Bool)
    (h : rules.Http1.advance aR aM cB hH kK cC s = ok (b, s')) :
    ClientAdvancePost ctx s s' log := by
  cases http1_advance_effect aR aM cB hH kK cC s s' b h with
  | noop eq _ =>
    subst eq
    exact ⟨{
      evs := [], no_send := by simp, inv := by simpa using hI
      push := ClientReadPush.of_noResp (Pushed.refl _) (by simp)
    }⟩
  | transportFailed _ _ _ htf =>
    obtain ⟨s2, q, hab, hcl⟩ := http1_transport_failed_effect aR aM cB hH kK cC s s' htf
    obtain ⟨sc2, es2, hp2, h2⟩ := abandon_response_core aR aM cB hH kK cC s s2 hab
    have hb2 : ∀ e ∈ es2, NoRespEvt e := fun e he => by
      rcases h2 with rfl | ⟨_, _, rfl⟩
      · cases he
      · simp at he; subst he; simp [NoRespEvt]
    have hI2 := hI.of_sameCore sc2
    obtain ⟨evs, hcp⟩ := client_close_raw aR aM cB hH kK cC
      (s := { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
                      reading := { s2.reading with settled := true } })
      hI2.is_client hI2.cfg hI2.dec_server hI2.dec_config hI2.dec_hb
      hI2.rules_inv hI2.trace_ok hI2.seg_bound hI2.meth_len hcl
    obtain ⟨es3, hp3, hb3⟩ := hcp.user_quiet
    exact ⟨{
      evs := evs, no_send := noSendEv_of_close_or_nil hcp.evs_eq, inv := hcp.inv
      push := ClientReadPush.of_noResp (hp2.trans hp3) (fun e he => by
        rcases List.mem_append.mp he with h1' | h2'
        · exact hb2 e h1'
        · exact noRespEvt_of_quiet (hb3 e h2'))
    }⟩
  | drove _ _ hdr =>
    obtain ⟨evs, hdr_p⟩ := client_drive_step aR aM cB hH kK cC hI true hdr
    obtain ⟨es, hp, hb⟩ := hdr_p.user_push
    exact ⟨{
      evs := evs, no_send := hdr_p.no_send, inv := hdr_p.inv
      push := ClientReadPush.of_noResp hp hb
    }⟩
  | received hlive _ _ hrec =>
    obtain ⟨evs, hrec_p⟩ := client_receive_step aR aM cB hH kK cC hI hlive b hrec
    exact ⟨{
      evs := evs, no_send := hrec_p.no_send, inv := hrec_p.inv, push := hrec_p.user_push
    }⟩
  | deadReleased dead hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel (by simp [dead])
    exact ⟨{
      evs := [], no_send := by simp, inv := by simpa using hI'
      push := ClientReadPush.of_noResp (by rw [hu']; exact Pushed.refl s.user : Pushed s.user s'.user []) (by simp)
    }⟩

private theorem clientReqSent_to_exists {head : H} {method : fictionet_codec.parse.Span} {evs : List ClientEvent}
    (h : ClientReqSent hH head method evs) :
    ∃ oc meth c, hH.octets head = ok oc ∧
      fields.part oc method.start method.end = ok meth ∧
      ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs := by
  obtain ⟨h⟩ := h
  exists h.oc, h.meth, h.close
  exact ⟨h.octets_eq, h.method_part, h.mem⟩

theorem client_command_step {ch : Choices} {config : Config}
    {ctx : ClientCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ClientEvent}
    (hI : ClientInvFull ctx s log) (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List ClientEvent, ClientInvFull ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) ∨
        match cmd with
        | .Request head _ method _ _ _ _ _ =>
          ∃ oc meth c, hH.octets head = ok oc ∧
            fields.part oc method.start method.end = ok meth ∧
            ClientEvent.sendRequest (Http1Bridge.sb meth) c ∈ evs
        | _ => True) := by
  have href : ∀ (s0 : Http1 B H K C HEAD LINES PENDING USER WIRE) (ref : Refusal),
      s0.user = s.user → ClientInvFull ctx s0 log →
      rules.Http1.emit aR aM cB hH kK cC s0 (Event.Refused ref) = ok s' →
      ClientInvFull ctx s' log ∧
        (s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
    intro s0 ref hu0 hI0 hem
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s0 (Event.Refused ref) s' hem
    refine ⟨hI0.of_sameCore sc, fun hroom => ?_⟩
    rw [← hu0] at hroom ⊢
    rcases hp with ⟨-, hp⟩ | ⟨hfull, -⟩
    · refine ⟨by simpa using hp.len, ref, ?_⟩
      have hs0 := hp.slots 0 (by simp)
      simpa [Http1EngineLengthBody.qpos] using hs0
    · omega
  cases http1_command_effect aR aM cB hH kK cC s s' cmd h with
  | dead hem =>
    obtain ⟨hI', href'⟩ := href s Refusal.Closed rfl hI hem
    exact ⟨[], by simpa using hI', Or.inl href'⟩
  | live hlive done1 s1 disp after =>
    have hcancel : s1.user = s.user → ClientInvFull ctx s1 log → done1 = false →
        ClientInvFull ctx s' log ∧
          (s.user.len.val + 1 ≤ USER.val → s'.user.len.val = s.user.len.val + 1 ∧
            ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
              then s.user.head.val + s.user.len.val
              else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
      intro hu hI1 hdf
      rcases after with ⟨ht, _⟩ | ⟨-, htail⟩
      · rw [hdf] at ht; cases ht
      · obtain ⟨e1, hem⟩ := htail.enc_emit
        exact href { s1 with encoder := e1 } Refusal.Invalid hu
          (hI1.of_sameCore {
            server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl
            carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl
          }) hem
    have hdone : done1 = true → s' = s1 := fun ht => by
      rcases after with ⟨-, heq⟩ | ⟨hf, -⟩
      · exact heq
      · rw [ht] at hf; cases hf
    cases disp with
    | request head context method target version room kind wait line hmeth hcmd hcr =>
      obtain ⟨evs, hreq_p⟩ := client_request_step aR aM cB hH kK cC hI hlive head line room kind wait context done1 hcr
      cases done1 with
      | false =>
        obtain ⟨rfl, hu2⟩ := hreq_p.on_false rfl
        obtain ⟨hI', href'⟩ := hcancel hu2 (by simpa using hreq_p.inv) rfl
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      | true =>
        have heq := hdone rfl; subst heq
        have hs := hreq_p.on_true rfl
        rw [hmeth] at hs; subst hcmd
        exact ⟨evs, hreq_p.inv, Or.inr (clientReqSent_to_exists hH hs)⟩
    | response head context version status reason room kind drain resp _ _ hresp =>
      obtain ⟨hdf, rfl⟩ := respond_client_noop aR aM cB hH kK cC s s1 hI.is_client head resp room drain done1 hresp
      obtain ⟨hI', href'⟩ := hcancel rfl hI hdf
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | content bytes hcmd hsd =>
      cases send_data_core aR aM cB hH kK cC s bytes (done1, s1) hsd with
      | idle hf sc2 hu2 =>
        obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      | keep ht _ _ hk =>
        have heq := hdone ht; subst heq
        have hI' := hI.of_sameCore_write
          { server := hk.base.server, config := hk.base.config, rules := hk.rules, read := hk.read
            write := rfl, connection := hk.connection, decoder := hk.base.decoder
            reading := hk.base.reading, segment := hk.base.segment, carry := hk.base.carry
            below := hk.base.below, exchanges := hk.exchanges
            oldest := hk.oldest, handoff := hk.handoff }
        subst hcmd; exact ⟨[], by simpa using hI', Or.inr trivial⟩
      | finish ht _ _ _ s_pre hfs hm =>
        have heq := hdone ht; subst heq
        have hI_pre := hI.of_sameCore_write
          { server := hm.server, config := hm.config, rules := hm.rules, read := hm.read, write := rfl
            connection := hm.connection, decoder := hm.decoder, reading := hm.reading
            segment := hm.segment, carry := hm.carry, below := hm.below
            exchanges := hm.exchanges, oldest := hm.oldest, handoff := hm.handoff }
        obtain ⟨evs, hcp⟩ := client_finish_sending_step aR aM cB hH kK cC hI_pre _ hfs
        subst hcmd; exact ⟨evs, hcp.inv, Or.inr trivial⟩
    | finishCloseDelim _ hscde =>
      obtain ⟨hdf, rfl⟩ := send_close_delimited_end_client_noop aR aM cB hH kK cC s s1 hI.is_client done1 hscde
      obtain ⟨hI', href'⟩ := hcancel rfl hI hdf
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | finishBody hcmd hse =>
      rcases send_end_core aR aM cB hH kK cC s none (done1, s1) hse with
        ⟨hf, sc2, hu2⟩ | ⟨ht, w', s_pre, hsef⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        obtain ⟨evs, hcp⟩ := client_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore hsef.core) w' hsef.finish
        subst hcmd; exact ⟨evs, hcp.inv, Or.inr trivial⟩
    | finishWith trailers room hcmd hse =>
      rcases send_end_core aR aM cB hH kK cC s (some (trailers, room)) (done1, s1) hse with
        ⟨hf, sc2, hu2⟩ | ⟨ht, w', s_pre, hsef⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        obtain ⟨evs, hcp⟩ := client_finish_sending_step aR aM cB hH kK cC (hI.of_sameCore hsef.core) w' hsef.finish
        subst hcmd; exact ⟨evs, hcp.inv, Or.inr trivial⟩
    | process number _ hp =>
      obtain ⟨hdf, rfl⟩ := process_client_noop aR aM cB hH kK cC s s1 hI.is_client number done1 hp
      obtain ⟨hI', href'⟩ := hcancel rfl hI hdf
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | processed number _ hp =>
      obtain ⟨hdf, rfl⟩ := processed_client_noop aR aM cB hH kK cC s s1 hI.is_client number done1 hp
      obtain ⟨hI', href'⟩ := hcancel rfl hI hdf
      exact ⟨[], by simpa using hI', Or.inl href'⟩
    | close hcmd hac =>
      obtain ⟨ht, hstop⟩ :=
        application_close_client_effect aR aM cB hH kK cC s s1 hI.is_client done1 hac
      have heq := hdone ht; subst heq
      obtain ⟨run⟩ := stop_effect aR aM cB hH kK cC s _ hstop
      obtain ⟨sc_a, -⟩ := abandon_response_core aR aM cB hH kK cC s run.s_ab run.abandon
      have hI_a := hI.of_sameCore sc_a
      obtain ⟨evs, hcp⟩ := client_half_close_finish_raw aR aM cB hH kK cC
        hI_a.is_client hI_a.cfg hI_a.dec_server hI_a.dec_config hI_a.dec_hb
        hI_a.rules_inv hI_a.trace_ok hI_a.exch hI_a.seg_bound hI_a.meth_len
        run.half_close run.finish_closure
      subst hcmd; exact ⟨evs, hcp.inv, Or.inr trivial⟩

end ClientDrive

end Http1EngineRuns
