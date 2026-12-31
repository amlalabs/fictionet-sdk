import Http1Engine.Lemmas.Runs.Server.Write
import Http1Engine.Effect.Refusal.Reports
import Http1Engine.Effect.Refusal.Reply

/-! # Server head- and body-read step preservation

Proves `ServerInv` preservation for `fail_body`, `finish_receive`,
`server_head`, `server_rejected`, and `receive_data`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)
open Http1EngineRules (finalCount recvCount)
open Http1Reports

namespace Http1EngineRuns

set_option autoImplicit false

section ServerReadHead

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

theorem server_fail_body_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (rd : Receiving) (hrd : s.read = .Body rd)
    (reason : fictionet_engine_http1.Error) (status : U16)
    (hst : isInformational status.val = false)
    (h : rules.Http1.fail_body aR aM cB hH kK cC s rd reason status = ok s') :
    ServerInv ctx s' log ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Ordinary e := by
  obtain ⟨r, hcf, hem⟩ := fail_body_server_effect aR aM cB hH kK cC s s' hI.is_server rd reason status h
  have hbd := hI.body_ok rd hlive hrd
  have hri' := Http1EngineRules.content_failed_spec ch hI.rules_inv hbd.open_proc hbd.recv_pos
    rd.number hbd.number_eq reason status r hcf
  have cm := rowAt_error_of_content_failed s.rules r rd.number reason status hst
    hI.rules_inv.start hI.rules_inv.pend hcf hI.errors_final
  obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC { s with read := .Discard, rules := r }
    (Event.Error rd.number reason) s' hem
  have hI1 : ServerInv ctx { s with read := .Discard, rules := r } log := {
    is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server, dec_config := hI.dec_config
    dec_hb := hI.dec_hb, rules_inv := hri', trace_ok := hI.trace_ok
    exch := fun hl => (hI.exch hl).of_rules_eq cm.first cm.pending
      (Http1EngineRules.content_failed_fewer hcf)
    no_handoff := hI.no_handoff, seg_bound := hI.seg_bound
    again_started := hI.again_started, again_seg := hI.again_seg
    stop_shape := fun _ hsp0 => by rw [cm.stop_processing, hbd.open_proc] at hsp0; cases hsp0
    closed_log := hI.closed_log
    head_ok := fun _ hr => by cases hr
    paused_ok := fun _ hr => by cases hr
    body_ok := fun _ _ hr => by cases hr
    discard_ok := fun _ _ => cm.stop_requests
    order := fun _ _ => (cm.order (hI.order hlive hbd.open_proc)).waiting (by simp)
    errors_final := cm.errors_final
  }
  refine ⟨hI1.of_sameCore sc, ?_⟩
  rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
  · exact ⟨[Event.Error rd.number reason], hp, by simp [Ordinary]⟩
  · exact ⟨[], hp, by simp⟩

/-- Preconditions for `server_finish_receive_step` (right after `EndBody` + `active`). -/
structure FinishReceivePre {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) (rd : Receiving) : Prop where
  is_server : s.server = true
  cfg : s.config = config
  dec_server : s.decoder.server = true
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.RulesInv ch s.rules log
  trace_ok : ServerTraceOk ch true (fun _ => false) log
  exch : s.connection.live = true → ExchangesOk true s.exchanges s.oldest s.rules
  no_handoff : s.connection.live = true → s.pending_handoff = none
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  not_started : s.reading.started = false
  not_again : s.reading.again = false
  live : s.connection.live = true
  open_proc : s.rules.stop_processing = false
  recv_pos : 0 < Http1EngineRules.recvCount log
  number_eq : rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64
  close_stops : rd.close = true → s.rules.stop_requests = true
  write_not_ended : s.write ≠ .Ended
  order : ReadOrder s.rules s.read
  errors_final : ErrorsFinal s.rules

/-- Postcondition of `server_finish_receive_step`. -/
structure FinishReceiveStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  inv : ServerInv ctx s' (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)])
  connection : s'.connection = s.connection
  reading : s'.reading = s.reading
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Ordinary e

theorem server_finish_receive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent} {rd : Receiving}
    (pre : FinishReceivePre ctx s log rd) (trailers : Usize)
    (h : rules.Http1.finish_receive aR aM cB hH kK cC s rd trailers = ok s') :
    FinishReceiveStepPost ctx s s' log := by
  obtain ⟨r2, r3, hfr⟩ := finish_receive_server_effect aR aM cB hH kK cC s s' pre.is_server rd
    pre.close_stops trailers pre.rules_inv.start pre.rules_inv.pend h
  have sm := rowAt_error_of_content_end s.rules r2 rd.number pre.rules_inv.start pre.rules_inv.pend hfr.content_end
  obtain ⟨hstep, hri'⟩ := Http1EngineRules.content_end_spec ch pre.rules_inv pre.open_proc pre.recv_pos
    rd.number pre.number_eq r2 hfr.content_end
  have htr' := serverTraceOk_snoc_of pre.trace_ok hstep
  have hc_not : ServerEvent.close ∉ log := (pre.rules_inv.opened pre.open_proc).1
  have hnd' := content_end_clears_specDue pre.rules_inv hc_not pre.recv_pos
  have hI0 : ServerInv ctx { s with read := r3, rules := r2 }
      (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) := {
    is_server := pre.is_server, cfg := pre.cfg, dec_server := pre.dec_server
    dec_config := pre.dec_config, dec_hb := pre.dec_hb, rules_inv := hri', trace_ok := htr'
    exch := fun hl => (pre.exch hl).of_rules_eq sm.first sm.pending
      (Http1EngineRules.content_end_fewer hfr.content_end)
    no_handoff := pre.no_handoff, seg_bound := pre.seg_bound
    again_started := fun _ h => by rw [pre.not_again] at h; cases h
    again_seg := fun _ h => by rw [pre.not_again] at h; cases h
    stop_shape := fun _ h => by rw [sm.stop_processing, pre.open_proc] at h; cases h
    closed_log := fun hor => by
      rcases hor with hl | hw
      · rw [pre.live] at hl; cases hl
      · exact absurd hw pre.write_not_ended
    head_ok := fun _ hhd => by
      cases hfr.read_cases with
      | discard h1 _ => rw [h1] at hhd; cases hhd
      | head _ hsr' =>
        exact { open_req := hsr', not_again := pre.not_again, no_due := sm.pending ▸ hnd'
                started_head := fun hs => by rw [pre.not_started] at hs; cases hs }
      | paused h1 => rw [h1] at hhd; cases hhd
    paused_ok := fun _ _ => { not_started := pre.not_started, not_again := pre.not_again,
                              no_due := sm.pending ▸ hnd' }
    body_ok := fun _ _ hbd => by
      cases hfr.read_cases with
      | discard h1 _ | head h1 _ | paused h1 => rw [h1] at hbd; cases hbd
    discard_ok := fun _ hdi => by
      cases hfr.read_cases with
      | discard _ hsr' => exact hsr'
      | head h1 _ | paused h1 => rcases hdi with hdi | hdi <;> (rw [h1] at hdi; cases hdi)
    order := fun _ _ => pre.order.finish pre.rules_inv pre.open_proc pre.number_eq hfr.content_end
    errors_final := sm.errors_final pre.errors_final
  }
  obtain ⟨es, hp, hes⟩ := hfr.user_push
  exact {
    inv := hI0.of_sameCore hfr.core
    connection := hfr.core.connection
    reading := hfr.core.reading
    user_push := ⟨es, hp, fun e he => by rcases hes with rfl | rfl <;> simp [Ordinary] at he ⊢; subst he; trivial⟩
  }

/-- Shared preconditions for `server_head_step` and `server_rejected_step`. -/
structure ServerHeadPre {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) : Prop where
  is_server : s.server = true
  cfg : s.config = config
  dec_server : s.decoder.server = true
  dec_config : s.decoder.config = config.decoder
  dec_hb : s.decoder.head_bounds = ctx.hb
  rules_inv : Http1EngineRules.RulesInv ch s.rules log
  trace_ok : ServerTraceOk ch true (fun _ => false) log
  exch : ExchangesOk true s.exchanges s.oldest s.rules
  no_handoff : s.pending_handoff = none
  seg_bound : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val
  again_started : s.reading.again = true → s.reading.started = true
  again_seg : s.reading.again = true → s.segment ≠ none
  live : s.connection.live = true
  open_req : s.rules.stop_requests = false
  pend_lt : s.rules.pending.val < PENDING.val
  no_due : ∀ k < s.rules.pending.val, ¬ Http1EngineRules.specDue ch log (finalCount log + k)
  write_not_ended : s.write ≠ .Ended
  order : ReadOrder s.rules .Head
  errors_final : ErrorsFinal s.rules

theorem ServerHeadPre.open_proc {ch : Choices} {config : Config} {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (pre : ServerHeadPre ctx s log) : s.rules.stop_processing = false := by
  cases e : s.rules.stop_processing
  · rfl
  · have h1 := pre.rules_inv.procReq e; rw [pre.open_req] at h1; cases h1

/-- Witness that an emitted `RequestHead num` event matches a logged `recvRequest`. -/
structure ReqHeadLoggedData (evs : List ServerEvent) (num : U64) where
  k : Nat
  m : Bytes
  v : Version
  fs : List Field
  mem : ServerEvent.recvRequest k m v fs ∈ evs
  num_eq : k % 2 ^ 64 = num.val

abbrev ReqHeadLogged (evs : List ServerEvent) (num : U64) : Prop :=
  Nonempty (ReqHeadLoggedData evs num)

/-- Postcondition of `server_head_step`. -/
structure ServerHeadStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) (rl : RequestLine) (fs : List Field) : Prop where
  evs_eq : evs = [] ∨ evs = [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]
  inv : ServerInv ctx s' (log ++ evs)
  report : Reports s s' (ok none)
  user_push : ∃ es, Pushed s.user s'.user es ∧
    ∀ num, Event.RequestHead num ∈ es → ReqHeadLogged evs num

theorem server_head_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (pre : ServerHeadPre ctx s log)
    {bytes : Slice U8} {rows : Slice fictionet_proto_http1.http1.lines.Row}
    {rl : RequestLine} {fs : List Field} {kind : BodyKind}
    (hbytes : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (hR : Http1Rfc.RequestHeadReads ch bytes s.decoder.request rows rl fs kind)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (hstop_emp : (s.decoder.request.kind = .None ∨ s.decoder.request.kind = .Length 0#u64) →
      s.reading.started = false ∧ s.reading.again = false)
    (hstop_body : (s.decoder.request.kind = .Chunked ∨ ∃ n, s.decoder.request.kind = .Length n ∧ n ≠ 0#u64) →
      s.reading.started = true ∧ s.decoder.state ≠ .Head ∧ ∀ a, s.decoder.state ≠ .Stopped a)
    (h : rules.Http1.server_head aR aM cB hH kK cC s = ok s') :
    ∃ evs, ServerHeadStepPost ctx s s' log evs rl fs := by
  have hsp0 := pre.open_proc
  obtain ⟨d, hd⟩ := server_head_full_effect aR aM cB hH kK cC s s' h
  have hoc := hd.octets; rw [hbytes] at hoc; simp only [ok_eq_ok] at hoc; subst hoc
  obtain ⟨m, hm, hsb⟩ := method_sb hR
  have hs1 := hd.method_part; rw [hm] at hs1; simp only [ok_eq_ok] at hs1; subst hs1
  have hmf' := method_facts_spec d.s1
  have hmf := hd.method_facts; rw [hmf'.eq] at hmf; simp only [ok_eq_ok, Prod.mk.injEq] at hmf
  obtain ⟨hask_eq, hsafe_eq, -⟩ := hmf
  have hmod := hd.at_least_11; rw [at_least_11_spec] at hmod; simp only [ok_eq_ok] at hmod
  obtain ⟨e_emp, he_emp, hee⟩ := empty_body_iff ctx.strict hf _ hR.body
  have hempty := hd.empty_body; rw [he_emp] at hempty; simp only [ok_eq_ok] at hempty
  have hAcc : Http1EngineRules.Accepted ch rl.method rl.version fs d.info :=
    accepted_of_reads hR hf hsb (by rw [← hempty]; exact hee) d.info
      (hd.asked_eq.trans (hask_eq.symm.trans hmf'.asked_eq))
      (hd.safe_eq.trans (hsafe_eq.symm.trans hmf'.safe_eq))
      (hd.modern_eq.trans hmod.symm)
      hd.close_eq hd.error_eq hd.work_eq hd.sent100_eq hd.expects_eq hd.upgrade_eq hd.due_iff
  have hspec := Http1EngineRules.receive_request_spec ch pre.rules_inv (Or.inl hAcc) pre.no_due
    (d.o, d.rr) hd.receive_req
  have herr' := rowAt_error_of_receive_request s.rules d.rr d.info d.o
    pre.rules_inv.start pre.rules_inv.pend hd.receive_req
    (fun _ _ he => by rw [hd.error_eq] at he; cases he) pre.errors_final
  have hrr_flags : d.rr.stop_processing = s.rules.stop_processing ∧
      (d.o ≠ none → d.rr.pending.val = s.rules.pending.val + 1 ∧
        d.rr.first = s.rules.first ∧ d.rr.stop_requests = s.decoder.request.close) := by
    rcases Http1EngineRules.receive_request_ok s.rules d.info (d.o, d.rr)
        pre.rules_inv.start pre.rules_inv.pend hd.receive_req with ⟨h1, h2⟩ | ⟨r1, hp⟩
    · dsimp only at h1 h2; exact ⟨by rw [h2], fun hne => absurd h1 hne⟩
    · exact ⟨hp.stop_processing, fun _ =>
        ⟨by rw [hp.pending, hp.inserted.pending], hp.first.trans hp.inserted.first,
         hp.stop_requests.trans hd.close_eq⟩⟩
  cases ho : d.o with
  | none =>
    exact absurd (ho ▸ hd.receive_req)
      (rules_receive_request_ne_none s.rules d.rr d.info pre.rules_inv.start pre.rules_inv.pend
        pre.open_req pre.pend_lt)
  | some number =>
    rw [ho] at hspec
    rcases hspec with ⟨h0, -⟩ | ⟨hnum_eq, hstep, hri'⟩
    · cases h0
    · simp only [Option.some.injEq] at hnum_eq
      subst hnum_eq
      obtain ⟨hrp', hrf', hrsr'⟩ := hrr_flags.2 (by rw [ho]; simp)
      have htr' := serverTraceOk_snoc_of pre.trace_ok hstep
      have hL := pre.rules_inv.live (pre.rules_inv.opened hsp0).1
      have hnum_val : s.rules.next_number.val = Http1EngineRules.recvCount log % 2 ^ 64 := hL.next
      have hrc' : Http1EngineRules.recvCount (log ++ [.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs]) =
          Http1EngineRules.recvCount log + 1 := by rw [Http1EngineRules.recvCount_append]; rfl
      have hnext_mod : s.rules.next_number.val = (s.rules.first.val + s.rules.pending.val) % 2 ^ 64 := by
        rw [hL.next, hL.first, hL.count]; simp [Nat.add_mod]
      obtain ⟨ht⟩ := hd.rules_after_eq.2 s.rules.next_number ho
      have took := (Http1EngineRules.receive_took pre.rules_inv.start pre.pend_lt hnext_mod
        pre.open_req hd.receive_req).2
      have hip := http1_insert_ok aR aM cB hH kK cC (s := { s with rules := d.rr }) (r_old := s.rules)
        pre.exch took ht.insert_call
      obtain ⟨row, hrow⟩ : ∃ row, ht.o1 = some row := by
        cases h0 : ht.o1 with
        | none => have := hip.is_some; rw [h0] at this; simp at this
        | some r0 => exact ⟨r0, rfl⟩
      obtain ⟨ha⟩ := ht.on_some row hrow
      have hex_upd : ExchangesOk true ha.t_upd ht.s_ins.oldest d.rr := by
        rw [ha.t_upd_eq]
        exact http1_record_ok aR aM cB hH kK cC (s := { s with rules := d.rr }) pre.exch took
          (hrow ▸ ht.insert_call) ha.get_mut fun _ => {
            modern := fun waits => by
              rw [Modern, ha.version_eq, hd.at_least_11, ← hd.modern_eq, (hd.due_iff.mp waits).1]
            asked := fun _ => by rw [ha.method_eq, method_facts_asked hd.method_facts, hd.asked_eq] }
      have hkind_cases := empty_body_request_kind ctx.strict hf _ hR.body hd.empty_body
      have hp_es : Pushed s.user s'.user (ha.es1 ++ ha.es2) := ha.push1.trans ha.push2
      have hnum_es : ∀ num, Event.RequestHead num ∈ ha.es1 ++ ha.es2 → num = s.rules.next_number := by
        intro num hm
        rcases List.mem_append.mp hm with h1 | h2
        · rcases ha.es1_cases with ⟨-, heq⟩ | ⟨-, heq⟩
          · rw [heq] at h1; simp at h1; exact h1
          · rw [heq] at h1; simp at h1
        · rcases ha.es2_cases with ⟨-, ⟨-, heq⟩ | ⟨-, heq⟩⟩ | ⟨-, heq⟩ <;> rw [heq] at h2 <;> simp at h2
      refine ⟨[.recvRequest (Http1EngineRules.recvCount log) rl.method rl.version fs], {
        evs_eq := Or.inr rfl
        inv := {
          is_server := ha.server.trans pre.is_server, cfg := ha.config.trans pre.cfg
          dec_server := by rw [ha.decoder]; exact pre.dec_server
          dec_config := by rw [ha.decoder]; exact pre.dec_config
          dec_hb := by rw [ha.decoder]; exact pre.dec_hb
          rules_inv := by rw [ha.rules]; exact hri', trace_ok := htr'
          exch := fun _ => by rw [ha.exchanges_eq, ha.oldest_eq, ha.rules]; exact hex_upd
          no_handoff := fun _ => ha.handoff.trans pre.no_handoff
          seg_bound := by rw [ha.segment]; exact pre.seg_bound
          again_started := fun _ => by rw [ha.reading]; exact pre.again_started
          again_seg := fun _ => by rw [ha.reading, ha.segment]; exact pre.again_seg
          stop_shape := fun _ hsp => by rw [ha.rules, hrr_flags.1, hsp0] at hsp; cases hsp
          closed_log := fun hor => by
            rcases hor with hl | hw
            · rw [ha.connection] at hl; dsimp only at hl; rw [pre.live] at hl; cases hl
            · exact absurd (ha.write ▸ hw) pre.write_not_ended
          head_ok := fun _ hhd => by
            rcases hkind_cases with ⟨he_t, hk_emp⟩ | ⟨he_f, -⟩
            · cases ha.read_empty he_t with
              | discard _ hr => rw [hr] at hhd; cases hhd
              | paused _ _ hr => rw [hr] at hhd; cases hhd
              | head hcl_f _ _ =>
                obtain ⟨hst_f, hag_f⟩ := hstop_emp hk_emp
                exact {
                  open_req := by rw [ha.rules, hrsr', hcl_f]
                  not_again := by rw [ha.reading]; exact hag_f
                  no_due := by
                    rw [ha.rules, hrp']
                    exact recv_empty_noDue ctx.strict hf (hee.mp (hempty.trans he_t)) pre.rules_inv pre.no_due
                      (pre.rules_inv.opened hsp0).1
                  started_head := fun hs => by rw [ha.reading, hst_f] at hs; cases hs
                }
            · obtain ⟨hbr⟩ := ha.read_body he_f; rw [hbr.read_eq] at hhd; cases hhd
          paused_ok := fun _ hpa => by
            rcases hkind_cases with ⟨he_t, hk_emp⟩ | ⟨he_f, -⟩
            · obtain ⟨hst_f, hag_f⟩ := hstop_emp hk_emp
              exact {
                not_started := by rw [ha.reading]; exact hst_f
                not_again := by rw [ha.reading]; exact hag_f
                no_due := by
                  rw [ha.rules, hrp']
                  exact recv_empty_noDue ctx.strict hf (hee.mp (hempty.trans he_t)) pre.rules_inv pre.no_due
                    (pre.rules_inv.opened hsp0).1
              }
            · obtain ⟨hbr⟩ := ha.read_body he_f; rw [hbr.read_eq] at hpa; cases hpa
          body_ok := fun rd _ hbd => by
            rcases hkind_cases with ⟨he_t, -⟩ | ⟨he_f, hk_bd⟩
            · cases ha.read_empty he_t with
              | discard _ hr | paused _ _ hr | head _ _ hr => rw [hr] at hbd; cases hbd
            · obtain ⟨hbr⟩ := ha.read_body he_f
              rw [hbr.read_eq] at hbd; cases hbd
              obtain ⟨hst_t, hnh, hnst⟩ := hstop_body hk_bd
              exact {
                open_proc := by rw [ha.rules, hrr_flags.1, hsp0]
                recv_pos := by rw [hrc']; omega
                number_eq := by rw [hbr.number_eq, hrc']; simpa using hnum_val
                not_to_close := hbr.to_close_eq
                close_stops := fun hc => by rw [ha.rules, hrsr', ← hbr.close_eq, hc]
                started := by rw [ha.reading]; exact hst_t
                not_head := by rw [ha.decoder]; exact hnh
                not_stopped := by rw [ha.decoder]; exact hnst
              }
          discard_ok := fun _ hdi => by
            rcases hkind_cases with ⟨he_t, -⟩ | ⟨he_f, -⟩
            · cases ha.read_empty he_t with
              | discard hcl_t _ => rw [ha.rules, hrsr', hcl_t]
              | paused _ _ hr | head _ _ hr =>
                rcases hdi with hdi | hdi <;> (rw [hr] at hdi; cases hdi)
            · obtain ⟨hbr⟩ := ha.read_body he_f
              rcases hdi with hdi | hdi <;> (rw [hbr.read_eq] at hdi; cases hdi)
          order := fun _ _ => by
            rw [ha.rules]
            apply pre.order.insert pre.rules_inv.start pre.rules_inv.pend hd.receive_req
            intro inc
            obtain ⟨body⟩ := ha.read_body (hd.received_eq.symm.trans inc)
            simp [body.read_eq]
          errors_final := by rw [ha.rules]; exact herr'
        }
        report := Reports.quiet hp_es (by
          rw [refusals_append]
          rcases ha.es1_cases with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
            rcases ha.es2_cases with ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ | ⟨-, h2⟩ <;>
            rw [h1, h2] <;> rfl)
        user_push := ⟨ha.es1 ++ ha.es2, hp_es, fun num hm =>
          ⟨{ k := Http1EngineRules.recvCount log, m := rl.method, v := rl.version, fs := fs,
             mem := by simp, num_eq := (hnum_es num hm) ▸ hnum_val.symm }⟩⟩
      }⟩

/-- Postcondition of `server_rejected_step`. -/
structure ServerRejectedStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) (err : fictionet_proto_http1.http1.head.RequestError) : Prop where
  evs_eq : evs = [] ∨ evs = [.recvRequest (Http1EngineRules.recvCount log) [] http11 []]
  inv : ServerInv ctx s' (log ++ evs)
  connection : s'.connection = s.connection
  reading : s'.reading = s.reading
  report : s.user.len.val + 6 ≤ USER.val → Reports s s' (ok (some err))
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e

theorem server_rejected_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (pre : ServerHeadPre ctx s log)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s') :
    ∃ evs, ServerRejectedStepPost ctx s s' log evs err := by
  have hsp0 := pre.open_proc
  obtain ⟨d, hd⟩ := server_rejected_full_effect aR aM cB hH kK cC s s' err h
  have hst_fin := error_status_not_info d.reason d.status hd.err_status
  have href : Http1EngineRules.Refused d.info := {
    error := by rw [hd.info_error]; rfl, work := hd.info_work, sent100 := hd.info_sent100
    close := hd.info_close, due := hd.info_due
  }
  have hspec := Http1EngineRules.receive_request_spec (m := []) (v := http11) ch pre.rules_inv
    (Or.inr ⟨href, rfl⟩) pre.no_due (d.o, d.rr) hd.receive_req
  have herr' := rowAt_error_of_receive_request s.rules d.rr d.info d.o
    pre.rules_inv.start pre.rules_inv.pend hd.receive_req
    (fun _ st' he => by rw [hd.info_error] at he; simp at he; rw [← he.2]; exact hst_fin)
    pre.errors_final
  have hrr_flags : d.rr.stop_processing = s.rules.stop_processing ∧
      (d.o ≠ none → d.rr.pending.val = s.rules.pending.val + 1 ∧
        d.rr.first = s.rules.first ∧ d.rr.stop_requests = true) := by
    rcases Http1EngineRules.receive_request_ok s.rules d.info (d.o, d.rr)
        pre.rules_inv.start pre.rules_inv.pend hd.receive_req with ⟨h1, h2⟩ | ⟨r1, hp⟩
    · dsimp only at h1 h2; exact ⟨by rw [h2], fun hne => absurd h1 hne⟩
    · exact ⟨hp.stop_processing, fun _ =>
        ⟨by rw [hp.pending, hp.inserted.pending], hp.first.trans hp.inserted.first,
         hp.stop_requests.trans href.close⟩⟩
  cases ho : d.o with
  | none =>
    exact absurd (ho ▸ hd.receive_req)
      (rules_receive_request_ne_none s.rules d.rr d.info pre.rules_inv.start pre.rules_inv.pend
        pre.open_req pre.pend_lt)
  | some number =>
    rw [ho] at hspec
    rcases hspec with ⟨h0, -⟩ | ⟨hnum_eq, hstep, hri'⟩
    · cases h0
    · simp only [Option.some.injEq] at hnum_eq
      subst hnum_eq
      obtain ⟨hrp', hrf', hrsr'⟩ := hrr_flags.2 (by rw [ho]; simp)
      have htr' := serverTraceOk_snoc_of pre.trace_ok hstep
      have hL := pre.rules_inv.live (pre.rules_inv.opened hsp0).1
      have hnext_mod : s.rules.next_number.val = (s.rules.first.val + s.rules.pending.val) % 2 ^ 64 := by
        rw [hL.next, hL.first, hL.count]; simp [Nat.add_mod]
      obtain ⟨ht⟩ := hd.on_some s.rules.next_number ho
      have took := (Http1EngineRules.receive_took pre.rules_inv.start pre.pend_lt hnext_mod
        pre.open_req hd.receive_req).2
      have hip := http1_insert_ok aR aM cB hH kK cC (s := { s with rules := d.rr }) (r_old := s.rules)
        pre.exch took ht.insert_call
      obtain ⟨row, hrow⟩ : ∃ row, ht.o1 = some row := by
        cases h0 : ht.o1 with
        | none => have := hip.is_some; rw [h0] at this; simp at this
        | some r0 => exact ⟨r0, rfl⟩
      obtain ⟨hgm⟩ := ht.on_some row hrow
      have hex_upd : ExchangesOk true (hgm.o2.elim (hgm.gmb none)
          fun ex => hgm.gmb (some { ex with request := hgm.req })) ht.s_ins.oldest d.rr :=
        http1_record_ok aR aM cB hH kK cC (s := { s with rules := d.rr }) pre.exch took
          (hrow ▸ ht.insert_call) hgm.get_mut fun _ => {
            modern := fun waits => by rw [hd.info_due] at waits; cases waits
            asked := fun _ => have ⟨_, _, facts⟩ := hgm.asks; method_facts_asked facts }
      obtain ⟨sc, es, hp, hes⟩ := ht.emitted aR aM cB hH kK cC
      have hu : ht.s_before.user = s.user := by rw [hgm.eq]; exact hip.user
      let recv := ServerEvent.recvRequest (Http1EngineRules.recvCount log) [] http11 []
      have hmid : ServerInv ctx { ht.s_before with read := .Discard } (log ++ [recv]) := by
        rw [hgm.eq]
        exact {
          is_server := hip.server.trans pre.is_server, cfg := hip.config.trans pre.cfg
          dec_server := by rw [hip.decoder]; exact pre.dec_server
          dec_config := by rw [hip.decoder]; exact pre.dec_config
          dec_hb := by rw [hip.decoder]; exact pre.dec_hb
          rules_inv := by rw [hip.rules]; exact hri', trace_ok := htr'
          exch := fun _ => by rw [hip.rules]; exact hex_upd
          no_handoff := fun _ => hip.handoff.trans pre.no_handoff
          seg_bound := by rw [hip.segment]; exact pre.seg_bound
          again_started := fun _ => by rw [hip.reading]; exact pre.again_started
          again_seg := fun _ => by rw [hip.reading, hip.segment]; exact pre.again_seg
          stop_shape := fun _ hsp => by rw [hip.rules, hrr_flags.1, hsp0] at hsp; cases hsp
          closed_log := fun hor => by
            rcases hor with hl | hw
            · rw [hip.connection, pre.live] at hl; cases hl
            · exact absurd (hip.write ▸ hw) pre.write_not_ended
          head_ok := fun _ hr => by cases hr
          paused_ok := fun _ hr => by cases hr
          body_ok := fun _ _ hr => by cases hr
          discard_ok := fun _ _ => by rw [hip.rules]; exact hrsr'
          order := fun _ _ => by
            rw [hip.rules]
            exact pre.order.insert pre.rules_inv.start pre.rules_inv.pend hd.receive_req
              (by simp [hd.received_eq])
          errors_final := by rw [hip.rules]; exact herr'
        }
      exact ⟨[recv], {
        evs_eq := Or.inr rfl
        inv := hmid.of_sameCore sc
        connection := sc.connection.trans (by rw [hgm.eq]; exact hip.connection)
        reading := sc.reading.trans (by rw [hgm.eq]; exact hip.reading)
        report := by
          intro free
          have room : ht.s_before.user.len.val < USER.val := by rw [hu]; omega
          have push := ((emit_core aR aM cB hH kK cC _ _ _ ht.emit_call).2.resolve_right
            (fun full => Nat.not_le_of_gt room full.1)).2
          rw [hu] at push
          rw [ht.eq]
          have reason := Result.ok_injective (hd.reason.symm.trans (reply_agrees err).1)
          have status := Result.ok_injective (hd.err_status.symm.trans (by
            rw [reason]; exact (reply_agrees err).2))
          refine ⟨_, push, .inr ⟨err, rfl, ?_⟩⟩
          rw [reason, status]
          rfl
        user_push := ⟨es, hu ▸ hp, by rcases hes with rfl | rfl <;> simp [NoReqHead]⟩
      }⟩

/-- Postcondition of `server_receive_data_step`. -/
structure ReceiveDataStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.recvContent (Http1EngineRules.recvCount log - 1)]
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Ordinary e

theorem server_receive_data_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (rd : Receiving) (hrd : s.read = .Body rd) (b : Bool)
    (h : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s')) :
    ∃ evs, ReceiveDataStepPost ctx s s' log evs := by
  cases receive_data_server_effect aR aM cB hH kK cC s s' hI.is_server rd b h with
  | noop eq =>
    subst eq
    exact ⟨[], { evs_eq := Or.inl rfl, inv := by simpa using hI,
                 user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | content r1 hcont sc hpush =>
    have hbd := hI.body_ok rd hlive hrd
    obtain ⟨hstep, hri'⟩ := Http1EngineRules.content_spec ch hI.rules_inv hbd.open_proc hbd.recv_pos
      rd.number hbd.number_eq r1 hcont
    have sm := rowAt_error_of_content s.rules r1 rd.number hI.rules_inv.start hI.rules_inv.pend hcont
    have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
    have hrc' : Http1EngineRules.recvCount (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) =
        Http1EngineRules.recvCount log := by rw [Http1EngineRules.recvCount_append]; rfl
    have hI_r1 : ServerInv ctx { s with rules := r1, carry := s'.carry }
        (log ++ [.recvContent (Http1EngineRules.recvCount log - 1)]) := {
      is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hri', trace_ok := htr'
      exch := fun hl => (hI.exch hl).of_rules_eq sm.first sm.pending
        (Http1EngineRules.content_fewer hcont)
      no_handoff := hI.no_handoff, seg_bound := hI.seg_bound
      again_started := hI.again_started, again_seg := hI.again_seg
      stop_shape := fun _ hsp0 => by rw [sm.stop_processing, hbd.open_proc] at hsp0; cases hsp0
      closed_log := fun hor => List.mem_append_left _ (hI.closed_log hor)
      head_ok := fun _ hr => by rw [hrd] at hr; cases hr
      paused_ok := fun _ hr => by rw [hrd] at hr; cases hr
      body_ok := fun rd' _ hbd' => by
        rw [hrd] at hbd'; cases hbd'
        exact { open_proc := sm.stop_processing.trans hbd.open_proc
                recv_pos := by rw [hrc']; exact hbd.recv_pos
                number_eq := by rw [hrc']; exact hbd.number_eq
                not_to_close := hbd.not_to_close
                close_stops := fun hc => sm.stop_requests.trans (hbd.close_stops hc)
                started := hbd.started, not_head := hbd.not_head, not_stopped := hbd.not_stopped }
      discard_ok := fun _ hr => by rcases hr with hr | hr <;> (rw [hrd] at hr; cases hr)
      order := fun _ _ => (hI.order hlive hbd.open_proc).content
        hI.rules_inv.start hI.rules_inv.pend hcont
      errors_final := sm.errors_final hI.errors_final
    }
    obtain ⟨es, hp, hes⟩ := hpush
    exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)], {
      evs_eq := Or.inr rfl
      inv := hI_r1.of_sameCore sc
      user_push := ⟨es, hp, fun e he => by
        rcases hes with rfl | ⟨bytes, rfl⟩ <;> simp [Ordinary] at he ⊢; subst he; trivial⟩
    }⟩

end ServerReadHead

end Http1EngineRuns
