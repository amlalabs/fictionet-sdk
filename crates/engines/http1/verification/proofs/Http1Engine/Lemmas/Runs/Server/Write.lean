import Http1Engine.Lemmas.Runs.Server.Inv

/-! # Server write-path step preservation

Proves `ServerInv` preservation for `half_close` + `finish_closure`, `close`,
`finish_sending`, `start_response`, `server_final_commit`, `continue_now`,
`send_error`, `server_switch_commit`, and `respond`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)
open Http1EngineRules (finalCount recvCount)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerWrite

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Postcondition of appending `.close` iff not already in `log`. -/
structure CloseEvsPost {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log evs : List ServerEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  mem_close : ServerEvent.close ∈ log ++ evs
  trace_ok : ServerTraceOk ch true (fun _ => false) (log ++ evs)
  rules_inv : Http1EngineRules.RulesInv ch r (log ++ evs)

theorem close_evs_of_stopped {P : Usize} {ch : Choices} {r : connection.Rules P}
    {log : List ServerEvent}
    (hri : Http1EngineRules.RulesInv ch r log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hsp : r.stop_processing = true) :
    ∃ evs, CloseEvsPost ch r log evs := by
  by_cases hc : ServerEvent.close ∈ log
  · exact ⟨[], { evs_eq := Or.inl rfl, mem_close := by simpa using hc,
                 trace_ok := by simpa using htr, rules_inv := by simpa using hri }⟩
  · obtain ⟨hst, hri'⟩ := Http1EngineRules.close_event ch hri hsp hc
    exact ⟨[.close], { evs_eq := Or.inr rfl, mem_close := by simp,
                       trace_ok := serverTraceOk_snoc_of htr hst, rules_inv := hri' }⟩

/-- Shared postcondition of a close-producing server step. -/
structure CloseStepPost {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  mem_close : ServerEvent.close ∈ log ++ evs
  inv : ServerInv ctx s' (log ++ evs)
  user_benign : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e

/-- Raw transition for `half_close` followed by `finish_closure` (does not need `stop_shape`). -/
theorem server_half_close_finish_raw {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hex : s.connection.live = true → ExchangesOk true s.exchanges s.oldest s.rules)
    (hph : s.connection.live = true → s.pending_handoff = none)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (hags : s.connection.live = true → s.reading.again = true → s.reading.started = true)
    (hagseg : s.connection.live = true → s.reading.again = true → s.segment ≠ none)
    (herr : ErrorsFinal s.rules)
    (h1 : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    {waited : Bool} (h2 : rules.Http1.finish_closure aR aM cB hH kK cC s1 waited = ok s') :
    ∃ evs, CloseStepPost ctx s s' log evs := by
  have hc := half_close_core aR aM cB hH kK cC s s1 h1
  have hri1 : Http1EngineRules.RulesInv ch s1.rules log :=
    Http1EngineRules.half_close_spec ch hri s1.rules hc.rules
  have hhc_eq : s1.rules = { s.rules with stop_requests := true, stop_processing := true } := by
    have h := hc.rules; rw [Http1EngineRules.rules_half_close_eq, ok_eq_ok] at h; exact h.symm
  obtain ⟨evs, hce⟩ := close_evs_of_stopped hri1 htr (by rw [hhc_eq])
  rcases finish_closure_core aR aM cB hH kK cC s1 s' h2 with rfl | hfc
  · refine ⟨evs, {
      evs_eq := hce.evs_eq, mem_close := hce.mem_close
      inv := {
        is_server := hc.server.trans hsrv, cfg := hc.config.trans hcfg
        dec_server := by rw [hc.decoder]; exact hds
        dec_config := by rw [hc.decoder]; exact hdc
        dec_hb := by rw [hc.decoder]; exact hdhb
        rules_inv := hce.rules_inv, trace_ok := hce.trace_ok
        exch := fun hl => by
          rw [hc.exchanges, hc.oldest]
          exact (hex (hc.connection ▸ hl)).of_rules_eq (by rw [hhc_eq]) (by rw [hhc_eq])
            (by rw [hhc_eq]; exact .refl)
        no_handoff := fun hl => hc.handoff.trans (hph (hc.connection ▸ hl))
        seg_bound := by rw [hc.segment]; exact hseg
        again_started := fun hl => by rw [hc.reading]; exact hags (hc.connection ▸ hl)
        again_seg := fun hl => by rw [hc.reading, hc.segment]; exact hagseg (hc.connection ▸ hl)
        stop_shape := fun _ _ => ⟨Or.inl hc.write, hc.read⟩
        closed_log := fun _ => hce.mem_close
        head_ok := fun _ hr => by rcases hc.read with h | h <;> (rw [h] at hr; cases hr)
        paused_ok := fun _ hr => by rcases hc.read with h | h <;> (rw [h] at hr; cases hr)
        body_ok := fun _ _ hr => by rcases hc.read with h | h <;> (rw [h] at hr; cases hr)
        discard_ok := fun _ _ => by rw [hhc_eq]
        order := fun _ hp => by rw [hhc_eq] at hp; cases hp
        errors_final := herr.of_rows (by rw [hhc_eq]) (by rw [hhc_eq]) (by rw [hhc_eq])
      }
      user_benign := ⟨[], hc.user ▸ Pushed.refl _, by simp⟩
    }⟩
  · have hri2 := Http1EngineRules.close_spec ch hce.rules_inv s'.rules hfc.rules
    have hcl_eq : s'.rules = { s1.rules with stop_requests := true, stop_processing := true } := by
      have h := hfc.rules; rw [Http1EngineRules.rules_close_eq, ok_eq_ok] at h; exact h.symm
    obtain ⟨es, hp, hb⟩ := hfc.user_quiet
    exact ⟨evs, {
      evs_eq := hce.evs_eq, mem_close := hce.mem_close
      inv := ServerInv.of_dead (hfc.server.trans (hc.server.trans hsrv))
        (hfc.config.trans (hc.config.trans hcfg))
        (by rw [hfc.decoder, hc.decoder]; exact hds)
        (by rw [hfc.decoder, hc.decoder]; exact hdc)
        (by rw [hfc.decoder, hc.decoder]; exact hdhb)
        hri2 hce.trace_ok (by rw [hfc.segment, hc.segment]; exact hseg)
        hfc.not_live hce.mem_close
        (herr.of_rows (by rw [hcl_eq, hhc_eq]) (by rw [hcl_eq, hhc_eq]) (by rw [hcl_eq, hhc_eq]))
      user_benign := ⟨es, hc.user ▸ hp, fun e he => (hb e he).1⟩
    }⟩

/-- Transition for `half_close` followed by `finish_closure` on a server state. -/
theorem server_half_close_finish {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    (h1 : rules.Http1.half_close aR aM cB hH kK cC s = ok s1)
    {waited : Bool} (h2 : rules.Http1.finish_closure aR aM cB hH kK cC s1 waited = ok s') :
    ∃ evs, CloseStepPost ctx s s' log evs :=
  server_half_close_finish_raw aR aM cB hH kK cC hI.is_server hI.cfg hI.dec_server hI.dec_config
    hI.dec_hb hI.rules_inv hI.trace_ok hI.exch hI.no_handoff hI.seg_bound hI.again_started
    hI.again_seg hI.errors_final h1 h2

theorem server_close_raw {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hsrv : s.server = true) (hcfg : s.config = config)
    (hds : s.decoder.server = true) (hdc : s.decoder.config = config.decoder)
    (hdhb : s.decoder.head_bounds = ctx.hb)
    (hri : Http1EngineRules.RulesInv ch s.rules log)
    (htr : ServerTraceOk ch true (fun _ => false) log)
    (hseg : ∀ held, s.segment = some held → olen held.bytes ≤ config.stream_segment.val)
    (herr : ErrorsFinal s.rules)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs, CloseStepPost ctx s s' log evs := by
  have hc := close_core aR aM cB hH kK cC s s' h
  have hri1 := Http1EngineRules.close_spec ch hri s'.rules hc.rules
  have hcl_eq : s'.rules = { s.rules with stop_requests := true, stop_processing := true } := by
    have h0 := hc.rules; rw [Http1EngineRules.rules_close_eq, ok_eq_ok] at h0; exact h0.symm
  obtain ⟨evs, hce⟩ := close_evs_of_stopped hri1 htr (by rw [hcl_eq])
  obtain ⟨es, hp, hb⟩ := hc.user_quiet
  exact ⟨evs, {
    evs_eq := hce.evs_eq, mem_close := hce.mem_close
    inv := ServerInv.of_dead (hc.server.trans hsrv) (hc.config.trans hcfg)
      (by rw [hc.decoder]; exact hds) (by rw [hc.decoder]; exact hdc)
      (by rw [hc.decoder]; exact hdhb) hce.rules_inv hce.trace_ok
      (by rw [hc.segment]; exact hseg) hc.not_live hce.mem_close
      (herr.of_rows (by rw [hcl_eq]) (by rw [hcl_eq]) (by rw [hcl_eq]))
    user_benign := ⟨es, hp, fun e he => (hb e he).1⟩
  }⟩

theorem server_close_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    (h : rules.Http1.close aR aM cB hH kK cC s = ok s') :
    ∃ evs, CloseStepPost ctx s s' log evs :=
  server_close_raw aR aM cB hH kK cC hI.is_server hI.cfg hI.dec_server hI.dec_config hI.dec_hb
    hI.rules_inv hI.trace_ok hI.seg_bound hI.errors_final h

/-- Postcondition of `server_finish_sending_step`, `server_start_response_step`, and `server_final_commit`. -/
structure FinishSendingStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  evs_eq : evs = [] ∨ evs = [.close]
  inv : ServerInv ctx s' (log ++ evs)
  user_benign : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e

theorem server_finish_sending_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (w : Sending)
    (hw : s.write = .Body w)
    (h : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok s') :
    ∃ evs, FinishSendingStepPost ctx s s' log evs := by
  obtain ⟨r1, hfs⟩ := finish_sending_core aR aM cB hH kK cC s w s' h
  have hr1 := hfs.rules_req
  rw [hI.is_server] at hr1; simp only [↓reduceIte, ok_eq_ok] at hr1; subst hr1
  have b := hfs.base
  cases hfs.outcome with
  | halfClosed _ hs =>
    have hri1 := Http1EngineRules.half_close_spec ch hI.rules_inv s'.rules hs.rules
    have hhc_eq : s'.rules = { s.rules with stop_requests := true, stop_processing := true } := by
      have h0 := hs.rules; rw [Http1EngineRules.rules_half_close_eq, ok_eq_ok] at h0; exact h0.symm
    obtain ⟨evs, hce⟩ := close_evs_of_stopped hri1 hI.trace_ok (by rw [hhc_eq])
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := {
        is_server := b.server.trans hI.is_server, cfg := b.config.trans hI.cfg
        dec_server := by rw [b.decoder]; exact hI.dec_server
        dec_config := by rw [b.decoder]; exact hI.dec_config
        dec_hb := by rw [b.decoder]; exact hI.dec_hb
        rules_inv := hce.rules_inv, trace_ok := hce.trace_ok
        exch := fun hl => by
          rw [hs.exchanges, hs.oldest]
          exact (hI.exch (hs.connection ▸ hl)).of_rules_eq (by rw [hhc_eq]) (by rw [hhc_eq])
            (by rw [hhc_eq]; exact .refl)
        no_handoff := fun hl => hs.handoff.trans (hI.no_handoff (hs.connection ▸ hl))
        seg_bound := by rw [b.segment]; exact hI.seg_bound
        again_started := fun hl => by rw [b.reading]; exact hI.again_started (hs.connection ▸ hl)
        again_seg := fun hl => by rw [b.reading, b.segment]; exact hI.again_seg (hs.connection ▸ hl)
        stop_shape := fun _ _ => ⟨Or.inl hs.write, hs.read⟩
        closed_log := fun _ => hce.mem_close
        head_ok := fun _ hr => by rcases hs.read with h | h <;> (rw [h] at hr; cases hr)
        paused_ok := fun _ hr => by rcases hs.read with h | h <;> (rw [h] at hr; cases hr)
        body_ok := fun _ _ hr => by rcases hs.read with h | h <;> (rw [h] at hr; cases hr)
        discard_ok := fun _ _ => by rw [hhc_eq]
        order := fun _ hp => by rw [hhc_eq] at hp; cases hp
        errors_final := hI.errors_final.of_rows (by rw [hhc_eq]) (by rw [hhc_eq]) (by rw [hhc_eq])
      }
      user_benign := ⟨[], hs.user ▸ Pushed.refl _, by simp⟩
    }⟩
  | closed _ r2 hc =>
    have hri1 := Http1EngineRules.half_close_spec ch hI.rules_inv r2 hc.half_close
    have hri2 := Http1EngineRules.close_spec ch hri1 s'.rules hc.close
    have hhc_eq : r2 = { s.rules with stop_requests := true, stop_processing := true } := by
      have h0 := hc.half_close; rw [Http1EngineRules.rules_half_close_eq, ok_eq_ok] at h0; exact h0.symm
    have hcl_eq : s'.rules = { r2 with stop_requests := true, stop_processing := true } := by
      have h0 := hc.close; rw [Http1EngineRules.rules_close_eq, ok_eq_ok] at h0; exact h0.symm
    obtain ⟨evs, hce⟩ := close_evs_of_stopped hri2 hI.trace_ok (by rw [hcl_eq])
    obtain ⟨es, hp, hb⟩ := hc.user_quiet
    exact ⟨evs, {
      evs_eq := hce.evs_eq
      inv := ServerInv.of_dead (b.server.trans hI.is_server) (b.config.trans hI.cfg)
        (by rw [b.decoder]; exact hI.dec_server) (by rw [b.decoder]; exact hI.dec_config)
        (by rw [b.decoder]; exact hI.dec_hb) hce.rules_inv hce.trace_ok
        (by rw [b.segment]; exact hI.seg_bound) hc.not_live hce.mem_close
        (hI.errors_final.of_rows (by rw [hcl_eq, hhc_eq]) (by rw [hcl_eq, hhc_eq]) (by rw [hcl_eq, hhc_eq]))
      user_benign := ⟨es, hp, fun e he => (hb e he).1⟩
    }⟩
  | ready hcl hr =>
    refine ⟨[], { evs_eq := Or.inl rfl, inv := ?_, user_benign := ⟨[], hr.user ▸ Pushed.refl _, by simp⟩ }⟩
    simp only [List.append_nil]
    exact {
      is_server := b.server.trans hI.is_server, cfg := b.config.trans hI.cfg
      dec_server := by rw [b.decoder]; exact hI.dec_server
      dec_config := by rw [b.decoder]; exact hI.dec_config
      dec_hb := by rw [b.decoder]; exact hI.dec_hb
      rules_inv := hr.rules ▸ hI.rules_inv, trace_ok := hI.trace_ok
      exch := by rw [hr.connection, hr.exchanges, hr.oldest, hr.rules]; exact hI.exch
      no_handoff := fun _ => hr.handoff
      seg_bound := by rw [b.segment]; exact hI.seg_bound
      again_started := fun hl => by rw [b.reading]; exact hI.again_started (hr.connection ▸ hl)
      again_seg := fun hl => by rw [b.reading, b.segment]; exact hI.again_seg (hr.connection ▸ hl)
      stop_shape := fun hl hsp => by
        rcases (hI.stop_shape (hr.connection ▸ hl) (hr.rules ▸ hsp)).1 with h1 | ⟨w', h1, h2⟩
        · rw [hw] at h1; cases h1
        · rw [hw] at h1; cases h1; rw [hcl] at h2; cases h2
      closed_log := fun h0 => by
        rcases h0 with hl | hwe'
        · exact hI.closed_log (Or.inl (hr.connection ▸ hl))
        · rw [hr.write] at hwe'; cases hwe'
      head_ok := fun hl hrd => by
        have h0 := hI.head_ok (hr.connection ▸ hl) (hr.read ▸ hrd)
        exact { open_req := by rw [hr.rules]; exact h0.open_req,
                not_again := by rw [b.reading]; exact h0.not_again,
                no_due := by rw [hr.rules]; exact h0.no_due,
                started_head := by rw [b.reading, hr.rules, b.decoder]; exact h0.started_head }
      paused_ok := fun hl hrd => by
        have h0 := hI.paused_ok (hr.connection ▸ hl) (hr.read ▸ hrd)
        exact { not_started := by rw [b.reading]; exact h0.not_started,
                not_again := by rw [b.reading]; exact h0.not_again,
                no_due := by rw [hr.rules]; exact h0.no_due }
      body_ok := fun rd hl hrd => by
        have h0 := hI.body_ok rd (hr.connection ▸ hl) (hr.read ▸ hrd)
        exact { open_proc := by rw [hr.rules]; exact h0.open_proc,
                recv_pos := h0.recv_pos, number_eq := h0.number_eq, not_to_close := h0.not_to_close,
                close_stops := by rw [hr.rules]; exact h0.close_stops,
                started := by rw [b.reading]; exact h0.started,
                not_head := by rw [b.decoder]; exact h0.not_head,
                not_stopped := by rw [b.decoder]; exact h0.not_stopped }
      discard_ok := by rw [hr.connection, hr.read, hr.rules]; exact hI.discard_ok
      order := by rw [hr.connection, hr.rules, hr.read]; exact hI.order
      errors_final := by rw [hr.rules]; exact hI.errors_final
    }
  | handedOver _ hh => exact absurd (hI.no_handoff hlive) hh.had_handoff

/-- Pre-`start_response` hypotheses bundled cleanly for `server_start_response_step`. -/
structure StartResponsePre {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent) (cl : Bool) : Prop where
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
  again_started : s.connection.live = true → s.reading.again = true → s.reading.started = true
  again_seg : s.connection.live = true → s.reading.again = true → s.segment ≠ none
  cl_true : cl = true → s.rules.stop_processing = true ∧ s.rules.stop_requests = true
  cl_false : cl = false → s.rules.stop_processing = false
  closed_live : s.connection.live = false → ServerEvent.close ∈ log
  head_ok : cl = false → s.connection.live = true → s.read = .Head → ServerHeadOk ctx s log
  paused_ok : cl = false → s.connection.live = true → s.read = .Paused → ServerPausedOk ch s log
  body_ok : cl = false → ∀ rd, s.connection.live = true → s.read = .Body rd → ServerBodyOk s log rd
  discard_ok : cl = false → s.connection.live = true → (s.read = .Discard ∨ s.read = .Ended) →
    s.rules.stop_requests = true
  order : ReadOrder s.rules s.read
  errors_final : ErrorsFinal s.rules
  write_not_ended : s.write ≠ .Ended

/-- Shared transition for `start_response` right after `final_sent`, `resume_after_connect`,
and `drop_oldest` on a server state. -/
theorem server_start_response_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent} {cl : Bool}
    (pre : StartResponsePre ctx s log cl)
    (number : U64) (kind : fictionet_proto_http1.http1.head.BodyKind)
    (ca : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B)
    (h : rules.Http1.start_response aR aM cB hH kK cC s number cl kind ca bytes = ok s') :
    ∃ evs, FinishSendingStepPost ctx s s' log evs := by
  have mk_mid : ∀ (s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (w' : Write)
      (m : StartResponseMid s s3 cl)
      (hsp3 : s3.connection.live = true → s3.rules.stop_processing = true →
        (w' = .Ended ∨ ∃ w, w' = .Body w ∧ w.close.closing = true) ∧
        (s3.read = .Discard ∨ s3.read = .Ended))
      (hcl3 : (s3.connection.live = false ∨ w' = .Ended) → ServerEvent.close ∈ log),
      ServerInv ctx { s3 with write := w' } log := by
    intro s3 w' m hsp3 hcl3
    refine {
      is_server := m.server.trans pre.is_server, cfg := m.config.trans pre.cfg
      dec_server := by rw [m.decoder]; exact pre.dec_server
      dec_config := by rw [m.decoder]; exact pre.dec_config
      dec_hb := by rw [m.decoder]; exact pre.dec_hb
      rules_inv := by rw [m.rules]; exact pre.rules_inv, trace_ok := pre.trace_ok
      exch := by rw [m.connection, m.exchanges, m.oldest, m.rules]; exact pre.exch
      no_handoff := by rw [m.connection, m.handoff]; exact pre.no_handoff
      seg_bound := by rw [m.segment]; exact pre.seg_bound
      again_started := by rw [m.connection, m.reading]; exact pre.again_started
      again_seg := by rw [m.connection, m.reading, m.segment]; exact pre.again_seg
      stop_shape := hsp3, closed_log := hcl3
      head_ok := fun hl hr => by
        cases hcl : cl with
        | true => rw [m.read_close hcl] at hr; cases hr
        | false =>
          have h0 := pre.head_ok hcl (m.connection ▸ hl) (m.read_keep hcl ▸ hr)
          exact { open_req := by rw [m.rules]; exact h0.open_req,
                  not_again := by rw [m.reading]; exact h0.not_again,
                  no_due := by rw [m.rules]; exact h0.no_due,
                  started_head := by rw [m.reading, m.rules, m.decoder]; exact h0.started_head }
      paused_ok := fun hl hr => by
        cases hcl : cl with
        | true => rw [m.read_close hcl] at hr; cases hr
        | false =>
          have h0 := pre.paused_ok hcl (m.connection ▸ hl) (m.read_keep hcl ▸ hr)
          exact { not_started := by rw [m.reading]; exact h0.not_started,
                  not_again := by rw [m.reading]; exact h0.not_again,
                  no_due := by rw [m.rules]; exact h0.no_due }
      body_ok := fun rd hl hr => by
        cases hcl : cl with
        | true => rw [m.read_close hcl] at hr; cases hr
        | false =>
          have h0 := pre.body_ok hcl rd (m.connection ▸ hl) (m.read_keep hcl ▸ hr)
          exact { open_proc := by rw [m.rules]; exact h0.open_proc,
                  recv_pos := h0.recv_pos, number_eq := h0.number_eq, not_to_close := h0.not_to_close,
                  close_stops := by rw [m.rules]; exact h0.close_stops,
                  started := by rw [m.reading]; exact h0.started,
                  not_head := by rw [m.decoder]; exact h0.not_head,
                  not_stopped := by rw [m.decoder]; exact h0.not_stopped }
      discard_ok := fun hl hr => by
        cases hcl : cl with
        | true => rw [m.rules]; exact (pre.cl_true hcl).2
        | false => rw [m.rules]; exact pre.discard_ok hcl (m.connection ▸ hl) (m.read_keep hcl ▸ hr)
      order := fun _ hp => by
        dsimp only at hp ⊢
        rw [m.rules] at hp ⊢
        cases hc : cl with
        | false => rw [m.read_keep hc]; exact pre.order
        | true => rw [(pre.cl_true hc).1] at hp; cases hp
      errors_final := by rw [m.rules]; exact pre.errors_final
    }
  cases start_response_effect aR aM cB hH kK cC s s' number cl kind ca bytes h with
  | closeFinish _ s3 s4 m hhc hfc =>
    obtain ⟨evs, hcs⟩ := server_half_close_finish_raw aR aM cB hH kK cC
      (m.server.trans pre.is_server) (m.config.trans pre.cfg)
      (by rw [m.decoder]; exact pre.dec_server) (by rw [m.decoder]; exact pre.dec_config)
      (by rw [m.decoder]; exact pre.dec_hb) (by rw [m.rules]; exact pre.rules_inv) pre.trace_ok
      (by rw [m.connection, m.exchanges, m.oldest, m.rules]; exact pre.exch)
      (by rw [m.connection, m.handoff]; exact pre.no_handoff)
      (by rw [m.segment]; exact pre.seg_bound)
      (by rw [m.connection, m.reading]; exact pre.again_started)
      (by rw [m.connection, m.reading, m.segment]; exact pre.again_seg)
      (by rw [m.rules]; exact pre.errors_final) hhc hfc
    obtain ⟨es, hp, hb⟩ := hcs.user_benign
    exact ⟨evs, { evs_eq := hcs.evs_eq, inv := hcs.inv, user_benign := ⟨es, m.user ▸ hp, hb⟩ }⟩
  | stay hclf m =>
    exact ⟨[], {
      evs_eq := Or.inl rfl
      inv := by
        simpa using mk_mid s' s'.write m
          (fun _ hsp => by rw [m.rules, pre.cl_false hclf] at hsp; cases hsp)
          (fun hor => by
            rcases hor with hl | hw
            · exact pre.closed_live (m.connection ▸ hl)
            · exact absurd (m.write ▸ hw) pre.write_not_ended)
      user_benign := ⟨[], m.user ▸ Pushed.refl _, by simp⟩
    }⟩
  | body s3 w m hwcl heq =>
    subst heq
    have hinv3 := mk_mid s3 (.Body w) m
      (fun _ hsp => by
        cases hcl : cl with
        | false => rw [m.rules, pre.cl_false hcl] at hsp; cases hsp
        | true =>
          have sending : ∃ body, Write.Body w = .Body body ∧ body.close.closing = true := ⟨w, rfl, hwcl.trans hcl⟩
          exact ⟨Or.inr sending, Or.inl (m.read_close hcl)⟩)
      (fun hor => by rcases hor with hl | hw; exact pre.closed_live (m.connection ▸ hl); cases hw)
    exact ⟨[], { evs_eq := Or.inl rfl, inv := by simpa using hinv3,
                 user_benign := ⟨[], m.user ▸ Pushed.refl _, by simp⟩ }⟩

/-- Shared commit tail for `send_error` and `server_final`. -/
theorem server_final_commit {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s2 s3 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (hw_ready : s.write = .Ready)
    {cl : Bool} {st : Nat} (hst_fin : isInformational st = false)
    {r : connection.Rules PENDING}
    (hfs : connection.Rules.final_sent s.rules cl = ok r)
    (hstep : ServerStepOk ch true (fun _ => false) log (.sendResponse (finalCount log) st cl))
    (hri' : Http1EngineRules.RulesInv ch r (log ++ [.sendResponse (finalCount log) st cl]))
    (hpn : 0 < s.rules.pending.val)
    {connect : Bool}
    (hres : rules.Http1.resume_after_connect aR aM cB hH kK cC { s with rules := r } connect = ok s2)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3)
    {number : U64} {kind : fictionet_proto_http1.http1.head.BodyKind} {ca : Bool}
    {bytes : fictionet_core.byte_stream.octets.Octets B}
    (hsr : rules.Http1.start_response aR aM cB hH kK cC s3 number cl kind ca bytes = ok s') :
    ∃ evs2, FinishSendingStepPost ctx s s' (log ++ [.sendResponse (finalCount log) st cl]) evs2 := by
  have hsp0 : s.rules.stop_processing = false := by
    cases e : s.rules.stop_processing
    · rfl
    · rcases (hI.stop_shape hlive e).1 with h | ⟨_, h, -⟩ <;> (rw [hw_ready] at h; cases h)
  have fm := rowAt_error_of_final_sent s.rules r cl hI.rules_inv.pos hI.rules_inv.start hpn hfs hI.errors_final
  have htr1 := serverTraceOk_snoc_of hI.trace_ok hstep
  have rc := resume_after_connect_effect aR aM cB hH kK cC s s2 r connect hres
  have hex2 : ExchangesOk true s2.exchanges s2.oldest s.rules := by
    rw [rc.exchanges, rc.oldest]; exact hI.exch hlive
  have dp := exchanges_drop_oldest aR aM cB hH kK cC s2 s.rules hex2 hpn
    (rc.rules ▸ fm.pending) (rc.rules ▸ fm.first)
    (rc.rules ▸ Http1EngineRules.final_sent_fewer hfs) s3 hdrop
  have hrc1 : Http1EngineRules.recvCount (log ++ [.sendResponse (finalCount log) st cl]) =
      Http1EngineRules.recvCount log := by rw [Http1EngineRules.recvCount_append]; rfl
  have hs3_r : s3.rules = r := dp.rules.trans rc.rules
  have hs3_c : s3.connection = s.connection := dp.connection.trans rc.connection
  have hs3_d : s3.decoder = s.decoder := dp.decoder.trans rc.decoder
  have hs3_rg : s3.reading = s.reading := dp.reading.trans rc.reading
  have hs3_sg : s3.segment = s.segment := dp.segment.trans rc.segment
  have hs3_u : s3.user = s.user := dp.user.trans rc.user
  have pre : StartResponsePre ctx s3 (log ++ [.sendResponse (finalCount log) st cl]) cl := {
    is_server := dp.server.trans (rc.server.trans hI.is_server)
    cfg := dp.config.trans (rc.config.trans hI.cfg)
    dec_server := by rw [hs3_d]; exact hI.dec_server
    dec_config := by rw [hs3_d]; exact hI.dec_config
    dec_hb := by rw [hs3_d]; exact hI.dec_hb
    rules_inv := by rw [hs3_r]; exact hri'
    trace_ok := htr1
    exch := fun _ => by rw [hs3_r]; exact rc.rules ▸ dp.exchanges
    no_handoff := fun hl => (dp.handoff.trans rc.handoff).trans (hI.no_handoff (hs3_c ▸ hl))
    seg_bound := by rw [hs3_sg]; exact hI.seg_bound
    again_started := fun hl => by rw [hs3_rg]; exact hI.again_started (hs3_c ▸ hl)
    again_seg := fun hl => by rw [hs3_rg, hs3_sg]; exact hI.again_seg (hs3_c ▸ hl)
    cl_true := fun h => by rw [hs3_r]; exact fm.close_true h
    cl_false := fun h => by rw [hs3_r, (fm.close_false h).1, hsp0]
    closed_live := fun hl => by rw [hs3_c, hlive] at hl; cases hl
    head_ok := fun hclf _ hr => by
      rw [dp.read] at hr
      refine rc.read_cases.elim ?_ fun resumed => resumed.right.elim ?_ ?_
      · intro heq
        have h0 := hI.head_ok hlive (heq ▸ hr)
        exact {
          open_req := by rw [hs3_r, (fm.close_false hclf).2, h0.open_req]
          not_again := by rw [hs3_rg]; exact h0.not_again
          no_due := by rw [hs3_r, fm.pending]; exact specDue_of_noDue_snoc_final hst_fin h0.no_due
          started_head := fun hs => by
            obtain ⟨hlt, hq⟩ := h0.started_head (hs3_rg ▸ hs)
            exact ⟨by rw [hs3_r, fm.pending]; omega, by rw [hs3_d]; exact hq⟩
        }
      · intro discarded; rw [discarded.left] at hr; cases hr
      · intro head
        have h0 := hI.paused_ok hlive resumed.left
        exact {
          open_req := by rw [hs3_r]; exact head.right
          not_again := by rw [hs3_rg]; exact h0.not_again
          no_due := by rw [hs3_r, fm.pending]; exact specDue_of_noDue_snoc_final hst_fin h0.no_due
          started_head := fun hs => by rw [hs3_rg, h0.not_started] at hs; cases hs
        }
    paused_ok := fun _ _ hr => by
      rw [dp.read] at hr
      refine rc.read_cases.elim ?_ fun resumed => resumed.right.elim ?_ ?_
      · intro heq
        have h0 := hI.paused_ok hlive (heq ▸ hr)
        exact { not_started := by rw [hs3_rg]; exact h0.not_started,
                not_again := by rw [hs3_rg]; exact h0.not_again,
                no_due := by rw [hs3_r, fm.pending]; exact specDue_of_noDue_snoc_final hst_fin h0.no_due }
      · intro discarded; rw [discarded.left] at hr; cases hr
      · intro head; rw [head.left] at hr; cases hr
    body_ok := fun hclf rd _ hr => by
      rw [dp.read] at hr
      refine rc.read_cases.elim ?_ fun resumed => resumed.right.elim ?_ ?_
      · intro heq
        have h0 := hI.body_ok rd hlive (heq ▸ hr)
        exact {
          open_proc := by rw [hs3_r, (fm.close_false hclf).1, hsp0]
          recv_pos := hrc1 ▸ h0.recv_pos, number_eq := hrc1 ▸ h0.number_eq
          not_to_close := h0.not_to_close
          close_stops := fun h => by rw [hs3_r, (fm.close_false hclf).2, h0.close_stops h]
          started := by rw [hs3_rg]; exact h0.started
          not_head := by rw [hs3_d]; exact h0.not_head
          not_stopped := by rw [hs3_d]; exact h0.not_stopped
        }
      · intro discarded; rw [discarded.left] at hr; cases hr
      · intro head; rw [head.left] at hr; cases hr
    discard_ok := fun hclf _ hr => by
      rw [dp.read] at hr; rw [hs3_r]
      refine rc.read_cases.elim ?_ fun resumed => resumed.right.elim ?_ ?_
      · intro heq
        rw [(fm.close_false hclf).2, hI.discard_ok hlive (heq ▸ hr)]
      · exact fun discarded => discarded.right
      · intro head; rcases hr with hr | hr <;> (rw [head.left] at hr; cases hr)
    order := by
      rw [hs3_r, dp.read]
      have kept := fm.order (hI.order hlive hsp0)
      rcases rc.read_cases with same | resumed
      · rw [same]; exact kept
      · exact kept.waiting fun _ no => absurd resumed.left no
    errors_final := by rw [hs3_r]; exact fm.errors_final
    write_not_ended := by rw [dp.write, rc.write, hw_ready]; simp
  }
  obtain ⟨evs2, hsr_p⟩ :=
    server_start_response_step aR aM cB hH kK cC pre number kind ca bytes hsr
  obtain ⟨es, hp, hb⟩ := hsr_p.user_benign
  exact ⟨evs2, { evs_eq := hsr_p.evs_eq, inv := hsr_p.inv, user_benign := ⟨es, hs3_u ▸ hp, hb⟩ }⟩

/-- Postcondition of `server_continue_now_step`. -/
structure ContinueNowStepPost {ch : Choices} {config : Config} (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent)
    (r : connection.Rules PENDING) : Prop where
  sent : connection.Rules.interim_sent s.rules 100#u16 false = ok r
  core : SameCore { s with rules := r } s'
  user : s'.user = s.user
  inv : ServerInv ctx s' (log ++ [.sendResponse (finalCount log) 100 false])

theorem server_continue_now_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (exchange : connection.Info)
    (hallow : connection.Rules.interim_allowed s.rules false = ok true)
    (h : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s') :
    ∃ r, ContinueNowStepPost ctx s s' log r := by
  obtain ⟨r, hr, hsc, hu⟩ := continue_now_effect aR aM cB hH kK cC s s' exchange h
  obtain ⟨hstep, hri'⟩ := Http1EngineRules.interim_spec ch hI.rules_inv false hallow 100#u16
    (by decide) (by decide) (fun h => absurd rfl h) r hr
  have im := interim_sent_100_next s.rules r false hI.rules_inv.pend hallow hr
  have htr' := serverTraceOk_snoc_of hI.trace_ok hstep
  have hrc' : Http1EngineRules.recvCount (log ++ [.sendResponse (finalCount log) 100 false]) =
      Http1EngineRules.recvCount log := by rw [Http1EngineRules.recvCount_append]; rfl
  have hfc' : finalCount (log ++ [.sendResponse (finalCount log) 100 false]) = finalCount log := by
    rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_interim (by decide), Nat.add_zero]
  have hI_mid : ServerInv ctx { s with rules := r } (log ++ [.sendResponse (finalCount log) 100 false]) := {
    is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
    dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hri', trace_ok := htr'
    exch := fun hl => (hI.exch hl).of_rules_eq im.first im.pending
      (Http1EngineRules.interim_sent_fewer hr)
    no_handoff := hI.no_handoff, seg_bound := hI.seg_bound
    again_started := hI.again_started, again_seg := hI.again_seg
    stop_shape := fun hl hsp => hI.stop_shape hl (im.stop_processing ▸ hsp)
    closed_log := fun hor => List.mem_append_left _ (hI.closed_log hor)
    head_ok := fun hl hhd =>
      let h0 := hI.head_ok hl hhd
      { open_req := im.stop_requests.trans h0.open_req, not_again := h0.not_again
        no_due := im.pending ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h0.no_due
        started_head := fun hs => by rw [im.pending]; exact h0.started_head hs }
    paused_ok := fun hl hpa =>
      let h0 := hI.paused_ok hl hpa
      { not_started := h0.not_started, not_again := h0.not_again
        no_due := im.pending ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h0.no_due }
    body_ok := fun rd hl hbd =>
      let h0 := hI.body_ok rd hl hbd
      { open_proc := im.stop_processing.trans h0.open_proc
        recv_pos := hrc' ▸ h0.recv_pos, number_eq := hrc' ▸ h0.number_eq
        not_to_close := h0.not_to_close, close_stops := fun hc => im.stop_requests.trans (h0.close_stops hc)
        started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
    discard_ok := fun hl hdi => im.stop_requests.trans (hI.discard_ok hl hdi)
    order := fun hl hp => by
      obtain ⟨_, hold, _⟩ := Http1EngineRules.interim_allowed_ok s.rules false hallow
      exact (hI.order hl (im.stop_processing ▸ hp)).interim hold.start hI.rules_inv.pend hold.pend hr
    errors_final := fun k hk info reason st hrow he => by
      obtain ⟨info0, h0, he0⟩ := im.errors_from k hk info reason st hrow he
      exact hI.errors_final k (im.pending ▸ hk) info0 reason st h0 he0
  }
  exact ⟨r, { sent := hr, core := hsc, user := hu, inv := hI_mid.of_sameCore hsc }⟩

/-- Postcondition of `server_send_error_step`. -/
structure ServerSendErrorStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  no_req : ∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True
  inv : ServerInv ctx s' (log ++ evs)
  user_benign : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e

theorem server_send_error_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (hw_ready : s.write = .Ready)
    (exchange : connection.Info)
    (hrow0 : Http1EngineRules.rowAt s.rules 0 = some exchange)
    (hpn : 0 < s.rules.pending.val)
    (h : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s') :
    ∃ evs, ServerSendErrorStepPost ctx s s' log evs := by
  cases send_error_effect aR aM cB hH kK cC s s' exchange h with
  | sameCore sc hu =>
    exact ⟨[], { no_req := by simp, inv := by simpa using hI.of_sameCore sc,
                 user_benign := ⟨[], hu ▸ Pushed.refl _, by simp⟩ }⟩
  | failed e close =>
    have before : ServerInv ctx { s with encoder := e, overrun := true } log :=
      hI.of_sameCore (by constructor <;> rfl)
    obtain ⟨evs, stopped⟩ := server_close_step aR aM cB hH kK cC before close
    exact ⟨evs, {
      no_req := fun ev hev => by
        rcases stopped.evs_eq with rfl | rfl <;> simp at hev
        subst ev
        trivial
      inv := stopped.inv
      user_benign := stopped.user_benign }⟩
  | commit reason status s1 s2 s3 r hc =>
    have hI1 := hI.of_sameCore hc.core1
    have hsp1 : s1.rules.stop_processing = false := by
      cases e0 : s1.rules.stop_processing
      · rfl
      · rcases (hI1.stop_shape (hc.core1.connection ▸ hlive) e0).1 with h0 | ⟨_, h0, -⟩ <;>
          (rw [hc.core1.write, hw_ready] at h0; cases h0)
    have hst_fin : isInformational status.val = false :=
      hI.errors_final 0 hpn exchange reason status hrow0 hc.err_eq
    obtain ⟨hstep, hri'⟩ := Http1EngineRules.error_spec ch hI1.rules_inv hsp1 reason status
      ⟨exchange, hc.core1.rules ▸ hrow0, hc.err_eq⟩ (hc.core1.rules ▸ hpn) hst_fin r hc.final_sent
    obtain ⟨connect, hres⟩ := hc.resume
    obtain ⟨evs2, hfc_p⟩ :=
      server_final_commit aR aM cB hH kK cC hI1 (hc.core1.connection ▸ hlive)
        (hc.core1.write ▸ hw_ready) hst_fin hc.final_sent hstep hri'
        (hc.core1.rules ▸ hpn) hres hc.drop hc.start.call
    obtain ⟨es, hp, hb⟩ := hfc_p.user_benign
    refine ⟨[.sendResponse (finalCount log) status.val true] ++ evs2, {
      no_req := fun ev hev => by
        rcases List.mem_append.mp hev with h' | h'
        · simp at h'; subst h'; trivial
        · rcases hfc_p.evs_eq with rfl | rfl <;> simp at h'; subst h'; trivial
      inv := by simpa [List.append_assoc] using hfc_p.inv
      user_benign := ⟨es, hc.user1 ▸ hp, hb⟩
    }⟩

/-- Shared commit tail for `server_upgrade` and `server_tunnel`. -/
theorem server_switch_commit {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s2 s3 s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) {st : Nat}
    {r : connection.Rules PENDING}
    (hsw : connection.Rules.switched s.rules = ok r)
    (hstep1 : ServerStepOk ch true (fun _ => false) log (.sendResponse (finalCount log) st false))
    (hstep2 : ServerStepOk ch true (fun _ => false) (log ++ [.sendResponse (finalCount log) st false]) .close)
    (hri' : Http1EngineRules.RulesInv ch r (log ++ [.sendResponse (finalCount log) st false, .close]))
    (hpn : 0 < s.rules.pending.val)
    (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r } = ok s2)
    {bytes : fictionet_core.byte_stream.octets.Octets B}
    (hsend : rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3)
    {hand : Handoff}
    (hho : rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s') :
    ServerInv ctx s' (log ++ [.sendResponse (finalCount log) st false, .close]) ∧
    ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Benign e := by
  have htr' := serverTraceOk_snoc2_of hI.trace_ok hstep1 hstep2
  obtain ⟨r1, hrm, rfl⟩ := Http1EngineRules.switched_ok s.rules r hsw
  have removed := Http1EngineRules.remove_oldest_ok s.rules r1 hrm
  obtain ⟨info1, hR⟩ := removed.resolve_left (fun missing => by
    have := hI.rules_inv.start
    rcases missing.right with h0 | h0 <;> omega)
  have herr_r : ErrorsFinal { r1 with stop_processing := true, stop_requests := true } := by
    intro k hk info reason st' hrow he
    have hrow' : Http1EngineRules.rowAt s.rules (k + 1) = some info := by
      unfold Http1EngineRules.rowAt at hrow ⊢
      dsimp only at hrow
      rw [hR.rows, hR.start] at hrow
      have hmod : ((s.rules.start.val + 1) % PENDING.val + k) % PENDING.val =
          (s.rules.start.val + (k + 1)) % PENDING.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      rwa [hmod] at hrow
    exact hI.errors_final (k + 1) (by rw [hR.pending] at hk; omega) info reason st' hrow' he
  have dm := drop_oldest_meta aR aM cB hH kK cC { s with rules := { r1 with stop_processing := true, stop_requests := true } } s2 hdrop
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC s2 _ s3 hsend
  have ho := hand_over_core aR aM cB hH kK cC s3 hand s' hho
  have hri2 := Http1EngineRules.end_requests_spec ch (by rw [sc3.rules, dm.rules]; exact hri') s'.rules ho.rules
  have her_eq : s'.rules = { s3.rules with stop_requests := true } := by
    have h0 := ho.rules; rw [Http1EngineRules.rules_end_requests_eq, ok_eq_ok] at h0; exact h0.symm
  obtain ⟨es, hp, hb⟩ := ho.user_quiet
  exact ⟨ServerInv.of_dead (ho.server.trans (sc3.server.trans (dm.server.trans hI.is_server)))
    (ho.config.trans (sc3.config.trans (dm.config.trans hI.cfg)))
    (by rw [ho.decoder, sc3.decoder, dm.decoder]; exact hI.dec_server)
    (by rw [ho.decoder, sc3.decoder, dm.decoder]; exact hI.dec_config)
    (by rw [ho.decoder, sc3.decoder, dm.decoder]; exact hI.dec_hb)
    hri2 htr' (by rw [ho.segment, sc3.segment, dm.segment]; exact hI.seg_bound)
    ho.not_live (by simp)
    (herr_r.of_rows (by rw [her_eq, sc3.rules, dm.rules])
      (by rw [her_eq, sc3.rules, dm.rules]) (by rw [her_eq, sc3.rules, dm.rules])),
    es, by rw [hu3, dm.user] at hp; exact hp, fun e he => (hb e he).1⟩

private theorem isInformational_of_bounds {n : Nat} (h : 100 ≤ n ∧ n ≤ 199) :
    isInformational n = true := by
  unfold isInformational; simp; omega

private theorem isInformational_false_of_not_bounds {n : Nat} (h : ¬ (100 ≤ n ∧ n ≤ 199)) :
    isInformational n = false := by
  unfold isInformational; simp; omega

private theorem isSuccessful_of_bounds {n : Nat} (h : 200 ≤ n ∧ n ≤ 299) :
    isSuccessful n = true := by
  unfold isSuccessful; simp; omega

private theorem bounds_of_isSuccessful {n : Nat} (h : isSuccessful n = true) :
    200 ≤ n ∧ n ≤ 299 := by
  unfold isSuccessful at h; simp at h; omega

/-- Postcondition of the optional `continue_now` step inside `respond` (interim branch). -/
private structure InterimContPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs1 : List ServerEvent) (closes : Bool) (status : U16) : Prop where
  evs_eq : evs1 = [] ∨ evs1 = [.sendResponse (finalCount log) 100 false]
  inv : ServerInv ctx s2 (log ++ evs1)
  allowed : connection.Rules.interim_allowed s2.rules closes = ok true
  due_or_100 : ∀ info, Http1EngineRules.rowAt s2.rules 0 = some info →
    info.expect.continue_due = false ∨ status.val = 100

/-- Metadata preserved by `connection.Rules.interim_sent`. -/
private structure InterimSentMeta {P : Usize} (r0 r : connection.Rules P) (closes : Bool) : Prop where
  pending : r.pending = r0.pending
  first : r.first = r0.first
  stop_processing : r.stop_processing = (r0.stop_processing || closes)
  stop_requests : r.stop_requests = (r0.stop_requests || closes)

/-- Postcondition of `server_respond_step`. -/
structure ServerRespondStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) (status : Nat) (done : Bool) : Prop where
  no_req : ∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True
  inv : ServerInv ctx s' (log ++ evs)
  on_false : done = false → evs = [] ∧ s'.user = s.user
  on_true : done = true → ∃ k c, ServerEvent.sendResponse k status c ∈ evs

theorem server_respond_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true)
    (head : H) (response : rules.ResponseMessage) (room : B) (drain : Bool) (done : Bool)
    (h : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done, s')) :
    ∃ evs, ServerRespondStepPost ctx s s' log evs response.status.val done := by
  have oldest_facts : ∀ (exchange : connection.Info),
      connection.Rules.oldest s.rules = ok (some exchange) →
      0 < s.rules.pending.val ∧ Http1EngineRules.rowAt s.rules 0 = some exchange := by
    intro exchange ho
    rcases Http1EngineRules.oldest_ok s.rules (some exchange) ho with ⟨hc, -⟩ | ⟨info, hold⟩
    · cases hc
    · have heq := hold.eq_some; simp only [Option.some.injEq] at heq; subst heq
      exact ⟨by have := hold.pend_ne; omega, hold.row⟩
  cases respond_server_effect aR aM cB hH kK cC s s' hI.is_server head response room drain done h with
  | refused hd sc hu =>
    subst hd
    exact ⟨[], { no_req := by simp, inv := by simpa using hI.of_sameCore sc,
                 on_false := fun _ => ⟨rfl, hu⟩, on_true := fun hc => by cases hc }⟩
  | upgrade hd _ exchange ho s1 s2 s3 r hu =>
    subst hd
    have hrow_pn := oldest_facts exchange ho
    have hI1 := hI.of_sameCore hu.core1
    obtain ⟨hstep1, hstep2, hri'⟩ :=
      Http1EngineRules.upgrade_spec ch hI1.rules_inv (hu.core1.rules ▸ hu.upgrade_allowed) r hu.switched
    obtain ⟨bytes, hsend⟩ := hu.send
    obtain ⟨hand, hho⟩ := hu.hand_over
    obtain ⟨hI', -⟩ := server_switch_commit aR aM cB hH kK cC hI1 hu.switched hstep1 hstep2 hri'
      (hu.core1.rules ▸ hrow_pn.1) hu.drop hsend hho
    exact ⟨[.sendResponse (finalCount log) 101 false, .close], {
      no_req := fun e he => by simp at he; rcases he with rfl | rfl <;> trivial
      inv := hI', on_false := fun hc => by cases hc
      on_true := fun _ => ⟨finalCount log, false, by rw [hu.status_101]; simp⟩
    }⟩
  | interim hd _ exchange ho closes s1 s2 s3 s4 r hi =>
    subst hd
    have hrow_pn := oldest_facts exchange ho
    have hI1 := hI.of_sameCore hi.core1
    have hball1 : connection.Rules.interim_allowed s1.rules closes = ok true := by
      rw [hi.core1.rules]; exact hi.allowed
    have hi_info : isInformational response.status.val = true :=
      isInformational_of_bounds hi.status_1xx
    have hs2_res : ∃ evs1 : List ServerEvent,
        InterimContPost ctx s2 log evs1 closes response.status := by
      refine hi.cont_step.elim ?_ ?_
      · rintro ⟨_, _, hcn⟩
        have hallow0 := interim_allowed_false s1.rules closes hball1
        obtain ⟨r0, hc0⟩ := server_continue_now_step aR aM cB hH kK cC hI1 exchange hallow0 hcn
        have im0 := interim_sent_100_next s1.rules r0 closes hI1.rules_inv.pend hball1 hc0.sent
        exact ⟨[.sendResponse (finalCount log) 100 false], {
          evs_eq := Or.inr rfl, inv := hc0.inv
          allowed := by rw [hc0.core.rules]; exact im0.allowed
          due_or_100 := fun info hinfo =>
            Or.inl (im0.due_cleared info (by rw [hc0.core.rules] at hinfo; exact hinfo))
        }⟩
      · rintro ⟨hcond, rfl⟩
        refine ⟨[], { evs_eq := Or.inl rfl, inv := by simpa using hI1, allowed := hball1,
                      due_or_100 := fun info hinfo => ?_ }⟩
        have hrow1 : Http1EngineRules.rowAt s2.rules 0 = some exchange := by
          rw [hi.core1.rules]; exact hrow_pn.2
        rw [hrow1] at hinfo; cases hinfo; exact hcond
    obtain ⟨evs1, hcp2⟩ := hs2_res
    have hevs1 := hcp2.evs_eq
    have hI2 := hcp2.inv
    have hallow2 := hcp2.allowed
    have hdue2 := hcp2.due_or_100
    obtain ⟨hstep, hri'⟩ := Http1EngineRules.interim_spec ch hI2.rules_inv closes hallow2
      response.status hi_info hi.ne_101 (fun hne info hinfo => (hdue2 info hinfo).resolve_right hne)
      r hi.interim_sent
    have htr' := serverTraceOk_snoc_of hI2.trace_ok hstep
    obtain ⟨info2, hold2_rest⟩ := Http1EngineRules.interim_allowed_ok s2.rules closes hallow2
    have hold2 := hold2_rest.1
    have sent := Http1EngineRules.interim_sent_ok s2.rules response.status closes r
      hold2.start hold2.pend hi.interim_sent
    have hr_meta : InterimSentMeta s2.rules r closes := by
      refine sent.elim ?_ ?_
      · rintro ⟨_, rfl⟩
        exact { pending := rfl, first := rfl, stop_processing := rfl, stop_requests := rfl }
      · intro updated
        obtain ⟨_, _, hp⟩ := updated.right
        rw [hp.state]; exact { pending := rfl, first := rfl, stop_processing := rfl, stop_requests := rfl }
    have herr' : ErrorsFinal r := by
      refine sent.elim ?_ ?_
      · rintro ⟨_, rfl⟩
        exact hI2.errors_final.of_rows rfl rfl rfl
      · intro updated
        obtain ⟨info0, rows', hp⟩ := updated.right
        intro k hk info reason st hrow he
        have hpP2 := hI2.rules_inv.pend
        have := hp.rows_eq k (by rw [hp.state] at hk; dsimp only at hk; omega)
        rw [hrow] at this
        split at this
        · cases this
          have hi02 := hold2.row; rw [hp.row] at hi02; cases hi02
          rw [hold2.error] at he; cases he
        · exact hI2.errors_final k (by rw [hp.state] at hk; exact hk) info reason st this.symm he
    obtain ⟨sc3, _⟩ := active_core aR aM cB hH kK cC { s2 with rules := r } s3 hi.active
    obtain ⟨bytes, hsend⟩ := hi.send
    obtain ⟨sc4, _⟩ := send_core aR aM cB hH kK cC s3 _ s4 hsend
    have sc24 := sc3.trans sc4
    have hrc' : Http1EngineRules.recvCount (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val closes]) =
        Http1EngineRules.recvCount (log ++ evs1) := by rw [Http1EngineRules.recvCount_append]; rfl
    have hfc' : finalCount (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val closes]) =
        finalCount (log ++ evs1) := by
      rw [Http1EngineRules.finalCount_append, Http1EngineRules.finalCount_interim hi_info, Nat.add_zero]
    refine hi.after.elim ?_ ?_
    · rintro ⟨_, s5, hhc, hfc⟩
      obtain ⟨evs2, hcs⟩ := server_half_close_finish_raw aR aM cB hH kK cC
        (sc24.server.trans hI2.is_server) (sc24.config.trans hI2.cfg)
        (by rw [sc24.decoder]; exact hI2.dec_server) (by rw [sc24.decoder]; exact hI2.dec_config)
        (by rw [sc24.decoder]; exact hI2.dec_hb) (by rw [sc24.rules]; exact hri') htr'
        (fun hl => by rw [sc24.exchanges, sc24.oldest, sc24.rules]
                      exact (hI2.exch (sc24.connection ▸ hl)).of_rules_eq hr_meta.first hr_meta.pending
                        (Http1EngineRules.interim_sent_fewer hi.interim_sent))
        (fun hl => sc24.handoff.trans (hI2.no_handoff (sc24.connection ▸ hl)))
        (by rw [sc24.segment]; exact hI2.seg_bound)
        (fun hl => by rw [sc24.reading]; exact hI2.again_started (sc24.connection ▸ hl))
        (fun hl => by rw [sc24.reading, sc24.segment]; exact hI2.again_seg (sc24.connection ▸ hl))
        (by rw [sc24.rules]; exact herr') hhc hfc
      exact ⟨evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val closes] ++ evs2, {
        no_req := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · rcases List.mem_append.mp h1 with h1a | h1b
            · rcases hevs1 with rfl | rfl <;> simp at h1a; subst h1a; trivial
            · simp at h1b; subst h1b; trivial
          · rcases hcs.evs_eq with rfl | rfl <;> simp at h2; subst h2; trivial
        inv := by simpa [List.append_assoc] using hcs.inv
        on_false := fun hc => by cases hc
        on_true := fun _ => ⟨finalCount (log ++ evs1), closes, by simp⟩
      }⟩
    · rintro ⟨hclf, rfl⟩
      have hsp_eq : r.stop_processing = s2.rules.stop_processing := by
        rw [hr_meta.stop_processing, hclf, Bool.or_false]
      have hsr_eq : r.stop_requests = s2.rules.stop_requests := by
        rw [hr_meta.stop_requests, hclf, Bool.or_false]
      have hI_mid : ServerInv ctx { s2 with rules := r }
          (log ++ evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val closes]) := {
        is_server := hI2.is_server, cfg := hI2.cfg, dec_server := hI2.dec_server
        dec_config := hI2.dec_config, dec_hb := hI2.dec_hb, rules_inv := hri', trace_ok := htr'
        exch := fun hl => (hI2.exch hl).of_rules_eq hr_meta.first hr_meta.pending
          (Http1EngineRules.interim_sent_fewer hi.interim_sent)
        no_handoff := hI2.no_handoff, seg_bound := hI2.seg_bound
        again_started := hI2.again_started, again_seg := hI2.again_seg
        stop_shape := fun hl hsp => hI2.stop_shape hl (hsp_eq ▸ hsp)
        closed_log := fun hor => List.mem_append_left _ (hI2.closed_log hor)
        head_ok := fun hl hhd =>
          let h0 := hI2.head_ok hl hhd
          { open_req := hsr_eq.trans h0.open_req, not_again := h0.not_again
            no_due := hr_meta.pending ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h0.no_due
            started_head := fun hs => by rw [hr_meta.pending]; exact h0.started_head hs }
        paused_ok := fun hl hpa =>
          let h0 := hI2.paused_ok hl hpa
          { not_started := h0.not_started, not_again := h0.not_again
            no_due := hr_meta.pending ▸ specDue_of_noDue_snoc_quiet (fun _ _ _ _ he => by cases he) hfc' h0.no_due }
        body_ok := fun rd hl hbd =>
          let h0 := hI2.body_ok rd hl hbd
          { open_proc := hsp_eq.trans h0.open_proc, recv_pos := hrc' ▸ h0.recv_pos
            number_eq := hrc' ▸ h0.number_eq, not_to_close := h0.not_to_close
            close_stops := fun hc => hsr_eq.trans (h0.close_stops hc)
            started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
        discard_ok := fun hl hdi => hsr_eq.trans (hI2.discard_ok hl hdi)
        order := fun hl hp => (hI2.order hl (hsp_eq ▸ hp)).interim
          hold2.start hI2.rules_inv.pend hold2.pend hi.interim_sent
        errors_final := herr'
      }
      exact ⟨evs1 ++ [.sendResponse (finalCount (log ++ evs1)) response.status.val closes], {
        no_req := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · rcases hevs1 with rfl | rfl <;> simp at h1; subst h1; trivial
          · simp at h2; subst h2; trivial
        inv := by simpa [List.append_assoc] using hI_mid.of_sameCore sc24
        on_false := fun hc => by cases hc
        on_true := fun _ => ⟨finalCount (log ++ evs1), closes, by simp⟩
      }⟩
  | tunnel hd _ exchange ho s1 s2 s3 r ht =>
    subst hd
    have hrow_pn := oldest_facts exchange ho
    have hI1 := hI.of_sameCore ht.core1
    obtain ⟨hstep1, hstep2, hri'⟩ := Http1EngineRules.tunnel_spec ch hI1.rules_inv
      (ht.core1.rules ▸ ht.tunnel_allowed)
      (fun info hinfo => by rw [ht.core1.rules, hrow_pn.2] at hinfo; cases hinfo; exact ht.asked_connect)
      response.status (isSuccessful_of_bounds ht.status_2xx) r ht.switched
    obtain ⟨bytes, hsend⟩ := ht.send
    obtain ⟨hand, hho⟩ := ht.hand_over
    obtain ⟨hI', -⟩ := server_switch_commit aR aM cB hH kK cC hI1 ht.switched hstep1 hstep2 hri'
      (ht.core1.rules ▸ hrow_pn.1) ht.drop hsend hho
    exact ⟨[.sendResponse (finalCount log) response.status.val false, .close], {
      no_req := fun e he => by simp at he; rcases he with rfl | rfl <;> trivial
      inv := hI', on_false := fun hc => by cases hc
      on_true := fun _ => ⟨finalCount log, false, by simp⟩
    }⟩
  | final hd hw_ready exchange ho cl s1 s2 s3 r hf =>
    subst hd
    have hrow_pn := oldest_facts exchange ho
    have hI1 := hI.of_sameCore hf.core1
    have hf_not_info : isInformational response.status.val = false :=
      isInformational_false_of_not_bounds hf.not_1xx
    obtain ⟨hstep, hri'⟩ := Http1EngineRules.final_spec ch hI1.rules_inv cl
      (hf.core1.rules ▸ hf.allowed) response.status hf_not_info
      (fun info hinfo hca => Bool.eq_false_iff.mpr fun h2xx => by
        rw [hf.core1.rules, hrow_pn.2] at hinfo; cases hinfo
        exact hf.not_tunnel hca (bounds_of_isSuccessful h2xx))
      (fun info hinfo hcl => by rw [hf.core1.rules, hrow_pn.2] at hinfo; cases hinfo; exact hf.close_imp hcl)
      r hf.final_sent
    obtain ⟨connect, hres⟩ := hf.resume
    obtain ⟨evs2, hfc_p⟩ := server_final_commit aR aM cB hH kK cC hI1
      (hf.core1.connection ▸ hlive) (hf.core1.write ▸ hw_ready) hf_not_info hf.final_sent
      hstep hri' (hf.core1.rules ▸ hrow_pn.1) hres hf.drop hf.start.call
    exact ⟨[.sendResponse (finalCount log) response.status.val cl] ++ evs2, {
      no_req := fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · simp at h1; subst h1; trivial
        · rcases hfc_p.evs_eq with rfl | rfl <;> simp at h2; subst h2; trivial
      inv := by simpa [List.append_assoc] using hfc_p.inv
      on_false := fun hc => by cases hc
      on_true := fun _ => ⟨finalCount log, cl, by simp⟩
    }⟩

end ServerWrite

end Http1EngineRuns
