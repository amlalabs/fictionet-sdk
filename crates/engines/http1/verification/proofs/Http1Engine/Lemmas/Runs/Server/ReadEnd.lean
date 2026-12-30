import Http1Engine.Lemmas.Runs.Server.ReadDispatch

/-! # Server invariants through stream end -/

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

/-- Postcondition of `server_end_of_stream_step`. -/
structure ServerEosStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) (answer : Answer) : Prop where
  report : Reports s s' answer
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, NoReqHead e

/-- Body invariant carried between phase 1 (`Decoder.end`) and phase 2 (`*_eof`) of `end_of_stream`. -/
structure EosBodyMid (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log : List ServerEvent) (rd : Receiving) : Prop where
  open_proc : s1.rules.stop_processing = false
  recv_pos : 0 < Http1EngineRules.recvCount log
  number_eq : rd.number.val = (Http1EngineRules.recvCount log - 1) % 2 ^ 64
  not_to_close : rd.to_close = false

/-- Intermediate invariant between phase 1 (`Decoder.end` + `decoded`) and phase 2 of `end_of_stream`. -/
structure EosMidInv {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (log evs1 : List ServerEvent)
    (answer : Answer) : Prop where
  report : Reports s s1 answer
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
  order : s1.rules.stop_processing = false → ReadOrder s1.rules .Ended
  errors_final : ErrorsFinal s1.rules
  user_push : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoReqHead e

private theorem eos_mid_of_serverInv {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE} {log evs1 : List ServerEvent}
    {answer : Answer}
    (hI1 : ServerInv ctx s1 (log ++ evs1)) (hlive1 : s1.connection.live = true)
    (hst : s1.reading.started = false) (hag : s1.reading.again = false)
    (hpush : ∃ es1, Pushed s.user s1.user es1 ∧ ∀ e ∈ es1, NoReqHead e) (report : Reports s s1 answer) :
    EosMidInv ctx s s1 log evs1 answer where
  report := report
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
  order := fun hp => (hI1.order hlive1 hp).waiting (by simp)
  errors_final := hI1.errors_final
  user_push := hpush

private theorem eos_mid_of_end_requests {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE} {log evs1 : List ServerEvent}
    {answer : Answer}
    (mid : EosMidInv ctx s s1 log evs1 answer) (r2 : connection.Rules PENDING)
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
    order := fun _ => mid.order
    errors_final := mid.errors_final.of_rows rfl rfl rfl
  }

theorem server_end_of_stream_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (seg : s.read = .Head → s.segment = none)
    (free : s.read = .Head → s.user.len.val + 6 ≤ USER.val)
    (hag_f : s.reading.again = false) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ServerEosStepPost ctx s s' log evs (reading aR s) := by
  cases end_of_stream_server_effect aR aM cB hH kK cC s s' b h with
  | noop skip eq =>
    subst s'
    have off : reading aR s = ok none := by
      unfold reading
      cases hr : s.read <;> try rfl
      simp only [atHead, inspect, seg hr]
      rcases skip with h | h | h
      · rw [h]
      · rw [h]
      · cases s.below <;> simp [h]
    exact ⟨[], { inv := by simpa using hI, report := by rw [off]; exact .same rfl,
                 user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | ran ending ended fresh s1 hdec htail =>
    have hmid : ∃ evs1, EosMidInv ctx s s1 log evs1 (reading aR s) := by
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
          order := fun hp => (hI.order hlive hp).waiting (by simp)
          discard_ok := hI.discard_ok hlive, errors_final := hI.errors_final
          report := by
            suffices reading aR s = ok none by rw [this]; exact .same rfl
            unfold reading
            cases hr : s.read <;> try rfl
            simp [atHead, inspect, seg hr, ended, fresh, hsf]
          user_push := ⟨[], Pushed.refl _, by simp⟩
        }⟩
      | decNone hst step d' hend hev eq =>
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
          order := fun hp => (hI.order hlive hp).waiting (by simp)
          discard_ok := hI.discard_ok hlive, errors_final := hI.errors_final
          report := by
            suffices reading aR s = ok none by rw [this]; exact .same rfl
            unfold reading
            cases hr : s.read <;> try rfl
            simp [atHead, inspect, seg hr, ended, fresh, hst, hend, bind_ok, uncurry_apply_pair, hev, rejected]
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
          have hsp0 := processing_at_head hI hlive hread
          have hwe : s.write ≠ .Ended :=
            fun hw => (hI.rules_inv.opened hsp0).1 (hI.closed_log (Or.inr hw))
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
              order := by rw [← hread]; exact hI.order hlive hsp0
              no_due := hhd_ok.no_due, write_not_ended := hwe, errors_final := hI.errors_final
            }
            obtain ⟨evs1, hsr_p⟩ := server_rejected_step aR aM cB hH kK cC hpre err hsr
            exact ⟨evs1, eos_mid_of_serverInv hsr_p.inv (hsr_p.connection ▸ hlive)
              (by rw [hsr_p.reading]) (by rw [hsr_p.reading]; exact hag_ra)
              hsr_p.user_push (by
                simp [reading, hread, atHead, inspect, seg hread, ended, fresh, hst_t, hend,
                  bind_ok, uncurry_apply_pair, hev, rejected]
                exact (hsr_p.report (free hread)).change_source rfl rfl)⟩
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
              order := by rw [sc_act.rules, sc_act.read]; exact hI.order hlive hbd_ok.open_proc
              errors_final := by rw [sc_act.rules]; exact hI.errors_final
            }
            have hfr_p := server_finish_receive_step aR aM cB hH kK cC hpre tr hfr
            obtain ⟨es1, hp1, hno1⟩ := hfr_p.user_push
            exact ⟨[.recvContent (Http1EngineRules.recvCount log - 1)],
              eos_mid_of_serverInv hfr_p.inv (by rw [hfr_p.connection, sc_act.connection]; exact hlive)
                (by rw [hfr_p.reading, sc_act.reading])
                (by rw [hfr_p.reading, sc_act.reading]; exact hag_ra)
                ⟨es1, hu_act ▸ hp1, fun e he => by
                  have event := hno1 e he
                  cases e <;> simp [Ordinary, NoReqHead] at event ⊢⟩
                (by rw [reading, hread]; exact .quiet (hu_act ▸ hp1) (ordinary hno1))⟩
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
                order := by rw [sc.rules]; exact fun hp => (hI.order hlive hp).waiting (by simp)
                errors_final := by rw [sc.rules]; exact hI.errors_final
                report := by rw [reading, hread]; exact .same hu1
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
                order := fun hp => (hI.order hlive hp).waiting (by simp)
                discard_ok := fun _ => hsr1, errors_final := hI.errors_final
                report := by rw [reading, hread]; exact .same rfl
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
                order := by rw [sc.rules]; exact fun hp => (hI.order hlive hp).waiting (by simp)
                errors_final := by rw [sc.rules]; exact hI.errors_final
                report := by rw [reading, hread]; exact .same hu1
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
                order := fun hp => (hI.order hlive hp).waiting (by simp)
                discard_ok := fun _ => hsr1, errors_final := hI.errors_final
                report := by rw [reading, hread]; exact .same rfl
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
        report := mid.report.after (.same rfl)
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
      have emitted := emit_core aR aM cB hH kK cC { s1 with read := .Discard, rules := r2 }
        (Event.Error rd.number Error.Incomplete) s_f hem
      have sc := emitted.left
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
        order := fun _ _ => by rw [sc.rules]; exact cm.order (mid.order hb.open_proc)
        errors_final := by rw [sc.rules]; exact cm.errors_final
      }
      refine ⟨evs1, { inv := hI2, report := ?_, user_push := ?_ }⟩
      · apply mid.report.after
        rcases emitted.right with ⟨-, hp2⟩ | ⟨-, hp2⟩ <;> exact .quiet hp2 rfl
      rcases emitted.right with ⟨-, hp2⟩ | ⟨-, hp2⟩
      · refine ⟨es1 ++ [Event.Error rd.number Error.Incomplete], hp1.trans hp2, fun e he => ?_⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact hno1 e h1
        · simp at h2; subst h2; trivial
      · exact ⟨es1, by simpa using hp1.trans hp2, hno1⟩
    | pausedEof _ r2 her eq =>
      subst eq
      exact ⟨evs1, {
        inv := eos_mid_of_end_requests mid r2 her
        report := mid.report.after (.same rfl)
        user_push := ⟨es1, hp1, hno1⟩ }⟩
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
            order := fun _ => mid.order
            errors_final := mid.errors_final
          }
          report := mid.report.after (.same rfl)
          user_push := ⟨es1, hp1, hno1⟩
        }⟩
      · have hcl := hfp.rules
        have hri2 := Http1EngineRules.close_spec ch mid.rules_inv s'.rules hcl
        rw [Http1EngineRules.rules_close_eq] at hcl; simp only [ok_eq_ok] at hcl
        have hsp2 : s'.rules.stop_processing = true := by rw [← hcl]
        have herr2 : ErrorsFinal s'.rules := mid.errors_final.of_rows (by rw [← hcl]) (by rw [← hcl]) (by rw [← hcl])
        obtain ⟨evs2, hce⟩ := close_evs_of_stopped hri2 mid.trace_ok hsp2
        obtain ⟨es2, hp2, hq2⟩ := hfp.user_quiet
        refine ⟨evs1 ++ evs2, {
          report := mid.report.after (.benign hp2 (fun e he => (hq2 e he).1)),
          inv := ?_, user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩ }⟩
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
          order := fun _ => by rw [hr]; exact mid.order
          errors_final := mid.errors_final
        }
        report := mid.report.after (.same rfl)
        user_push := ⟨es1, hp1, hno1⟩
      }⟩

end ServerReadDispatch

end Http1EngineRuns
