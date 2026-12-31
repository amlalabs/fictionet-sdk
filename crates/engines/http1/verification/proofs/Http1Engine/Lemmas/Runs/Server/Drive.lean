import Http1Engine.Lemmas.Runs.Server.Receive

/-! # Top-level server step preservation (`drive`, `advance`, `command`, lifecycle)

Proves `ServerInv` preservation for `drive`, `time`, `take_below`, `give_down`,
`pull`, `advance`, and `command` using the `Effect/Http1/ServerLifecycle` and
`Effect/Http1/ServerWrite` effect lemmas. -/
open Http1Reports

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec Http1Spec.Ref
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen Benign)
open Http1EngineRules (finalCount recvCount)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerDrive

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- When `continue_due = true` on the oldest error-free row under `RulesInv`,
100 Continue is allowed (`interim_allowed r false = ok true`). -/
private theorem interim_allowed_of_continue {P : Usize} (ch : Choices) (r : connection.Rules P)
    (log : List ServerEvent) (hI : Http1EngineRules.RulesInv ch r log)
    (hsp : r.stop_processing = false) (hpn : 0 < r.pending.val)
    (info : connection.Info) (hrow0 : Http1EngineRules.rowAt r 0 = some info)
    (herr : info.error = none) (hdue : info.expect.continue_due = true) :
    connection.Rules.interim_allowed r false = ok true := by
  obtain ⟨-, -, L⟩ := hI.opened hsp
  obtain ⟨info0, h0, hok⟩ := L.rows 0 hpn
  rw [hrow0] at h0; cases h0
  rw [Nat.add_zero] at hok
  obtain ⟨hrecv⟩ := hok.recv
  have hleft := hrecv.head.left_of_none herr
  obtain ⟨hsd⟩ := (hok.due herr).mp hdue
  obtain ⟨-, hveq, -⟩ := hI.unique _ _ _ _ _ _ _ hsd.mem hrecv.mem
  have hmod : info.traits.modern = true := by rw [hleft.modern, ← hveq]; exact hsd.at_least_11
  exact Http1EngineRules.interim_allowed_of_oldest r false info
    { open_ := hsp, row := hrow0, pend := by omega, start := hI.start, error := herr }
    hmod (by simp)

/-- Postcondition of `server_drive_step`. -/
structure ServerDriveStepPost {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (log evs : List ServerEvent) : Prop where
  no_req : ∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True
  inv : ServerInv ctx s' (log ++ evs)
  user_push : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, Ordinary e

theorem server_drive_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (hlive : s.connection.live = true) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    ∃ evs, ServerDriveStepPost ctx s s' log evs := by
  cases drive_server_effect aR aM cB hH kK cC s s' hI.is_server b h with
  | noop eq =>
    subst eq
    exact ⟨[], { no_req := by simp, inv := by simpa using hI,
                 user_push := ⟨[], Pushed.refl _, by simp⟩ }⟩
  | tickBody w hw hem =>
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ s' hem
    have hI0 : ServerInv ctx { s with write := .Body { w with waiting := none } } log := {
      is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch, no_handoff := hI.no_handoff
      seg_bound := hI.seg_bound, again_started := hI.again_started, again_seg := hI.again_seg
      stop_shape := fun hl hsp => by
        obtain ⟨hw0, hr0⟩ := hI.stop_shape hl hsp
        refine ⟨?_, hr0⟩
        rcases hw0 with h0 | ⟨w', h0, hcl⟩
        · rw [hw] at h0; cases h0
        · rw [hw] at h0; cases h0; exact Or.inr ⟨_, rfl, hcl⟩
      closed_log := fun hor => by
        rcases hor with hl | hw'
        · exact hI.closed_log (Or.inl hl)
        · cases hw'
      head_ok := fun hl hhd =>
        let h0 := hI.head_ok hl hhd
        { open_req := h0.open_req, not_again := h0.not_again, no_due := h0.no_due, started_head := h0.started_head }
      paused_ok := fun hl hpa =>
        let h0 := hI.paused_ok hl hpa
        { not_started := h0.not_started, not_again := h0.not_again, no_due := h0.no_due }
      body_ok := fun rd hl hbd =>
        let h0 := hI.body_ok rd hl hbd
        { open_proc := h0.open_proc, recv_pos := h0.recv_pos, number_eq := h0.number_eq,
          not_to_close := h0.not_to_close, close_stops := h0.close_stops,
          started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
      order := hI.order
      discard_ok := hI.discard_ok, errors_final := hI.errors_final
    }
    refine ⟨[], { no_req := by simp, inv := by simpa using hI0.of_sameCore sc, user_push := ?_ }⟩
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact ⟨[Event.BodyMayProceed w.number], hp, by simp [Ordinary]⟩
    · exact ⟨[], hp, by simp⟩
  | sendError hw exchange ho hse =>
    have hrow_pn : 0 < s.rules.pending.val ∧ Http1EngineRules.rowAt s.rules 0 = some exchange := by
      rcases Http1EngineRules.oldest_ok s.rules (some exchange) ho with ⟨hc, -⟩ | ⟨info, hold⟩
      · cases hc
      · have heq := hold.eq_some; simp only [Option.some.injEq] at heq; subst heq
        exact ⟨by have := hold.pend_ne; omega, hold.row⟩
    obtain ⟨evs, hse_p⟩ :=
      server_send_error_step aR aM cB hH kK cC hI hlive hw exchange hrow_pn.2 hrow_pn.1 hse
    obtain ⟨es, hp, hb⟩ := hse_p.user_benign
    exact ⟨evs, { no_req := hse_p.no_req, inv := hse_p.inv,
                  user_push := ⟨es, hp, fun e he => ordinary_of_benign (hb e he)⟩ }⟩
  | continueNow hw exchange ho how hcn =>
    have hsp0 : s.rules.stop_processing = false := by
      cases e : s.rules.stop_processing
      · rfl
      · rcases (hI.stop_shape hlive e).1 with h0 | ⟨_, h0, -⟩ <;> (rw [hw] at h0; cases h0)
    have hf := rules_owed_continue_facts s.rules exchange ho how
    have hallow := interim_allowed_of_continue ch s.rules log hI.rules_inv hsp0
      hf.pend_pos exchange hf.row0 hf.no_err hf.continue_due
    obtain ⟨r, hcn_p⟩ := server_continue_now_step aR aM cB hH kK cC hI exchange hallow hcn
    exact ⟨[.sendResponse (finalCount log) 100 false], {
      no_req := by simp, inv := hcn_p.inv, user_push := ⟨[], hcn_p.user ▸ Pushed.refl _, by simp⟩
    }⟩
  | finishServer s2 hhc hfc =>
    obtain ⟨evs, hcp⟩ := server_half_close_finish aR aM cB hH kK cC hI hhc hfc
    obtain ⟨es, hp, hb⟩ := hcp.user_benign
    exact ⟨evs, {
      no_req := fun e he => by rcases hcp.evs_eq with rfl | rfl <;> simp at he; subst he; trivial
      inv := hcp.inv, user_push := ⟨es, hp, fun e he => ordinary_of_benign (hb e he)⟩
    }⟩
  | timeout hstop =>
    obtain ⟨run⟩ := stop_effect aR aM cB hH kK cC s s' hstop
    obtain ⟨sc, es1, hp1, hb1⟩ := abandon_response_core aR aM cB hH kK cC s run.s_ab run.abandon
    obtain ⟨evs, hcp⟩ := server_half_close_finish aR aM cB hH kK cC (hI.of_sameCore sc)
      run.half_close run.finish_closure
    obtain ⟨es2, hp2, hb2⟩ := hcp.user_benign
    refine ⟨evs, {
      no_req := fun e he => by rcases hcp.evs_eq with rfl | rfl <;> simp at he; subst he; trivial
      inv := hcp.inv, user_push := ⟨es1 ++ es2, hp1.trans hp2, fun e he => ?_⟩
    }⟩
    rcases List.mem_append.mp he with h1 | h2
    · rcases hb1 with rfl | ⟨rd, -, rfl⟩
      · cases h1
      · simp at h1; subst h1; trivial
    · exact ordinary_of_benign (hb2 e h2)

theorem server_time_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    ServerInv ctx s' log :=
  hI.of_sameCore (http1_time_core aR aM cB hH kK cC s s' now h).1

theorem server_take_below_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (ev : fictionet_interface_byte_stream.Event B)
    (h : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok s') :
    ServerInv ctx s' log := by
  cases http1_take_below_effect aR aM cB hH kK cC s s' ev h with
  | sameCore sc _ => exact hI.of_sameCore_below sc
  | loaded held _ hle eq =>
    subst eq
    exact {
      is_server := hI.is_server, cfg := hI.cfg, dec_server := hI.dec_server
      dec_config := hI.dec_config, dec_hb := hI.dec_hb, rules_inv := hI.rules_inv
      trace_ok := hI.trace_ok, exch := hI.exch, no_handoff := hI.no_handoff
      seg_bound := fun held' hh => by cases hh; rw [← hI.cfg]; exact hle
      again_started := hI.again_started, again_seg := fun _ _ => by simp
      stop_shape := hI.stop_shape, closed_log := hI.closed_log
      head_ok := fun hl hhd =>
        let h0 := hI.head_ok hl hhd
        { open_req := h0.open_req, not_again := h0.not_again, no_due := h0.no_due, started_head := h0.started_head }
      paused_ok := fun hl hpa =>
        let h0 := hI.paused_ok hl hpa
        { not_started := h0.not_started, not_again := h0.not_again, no_due := h0.no_due }
      body_ok := fun rd hl hbd =>
        let h0 := hI.body_ok rd hl hbd
        { open_proc := h0.open_proc, recv_pos := h0.recv_pos, number_eq := h0.number_eq,
          not_to_close := h0.not_to_close, close_stops := h0.close_stops,
          started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
      order := hI.order
      discard_ok := hI.discard_ok, errors_final := hI.errors_final
    }

theorem server_give_down_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    {r : Option (fictionet_interface_byte_stream.Command B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.give_below aR aM cB hH kK cC s = ok r) :
    ServerInv ctx r.2 log :=
  hI.of_sameCore (http1_give_down_core aR aM cB hH kK cC s h).1

theorem server_pull_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log)
    {r : Option (Event B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.give_above aR aM cB hH kK cC s = ok r) :
    ServerInv ctx r.2 log :=
  hI.of_sameCore (http1_pull_core aR aM cB hH kK cC s h)

/-- Postcondition of `rules.Http1.advance` on a server engine. -/
structure ServerAdvanceData {ch : Choices} {config : Config}
    (ctx : ServerCtx ch config HEAD LINES)
    (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (log : List ServerEvent)
    (answer : Result (Option fictionet_proto_http1.http1.head.RequestError)) where
  report : Reports s s' answer
  evs : List ServerEvent
  inv : ServerInv ctx s' (log ++ evs)
  es : List (Event B)
  pushed : Pushed s.user s'.user es
  on_req : ∀ num, Event.RequestHead num ∈ es → ReqHeadLogged evs num

theorem server_advance_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (b : Bool)
    (h : rules.Http1.advance aR aM cB hH kK cC s = ok (b, s')) :
    Nonempty (ServerAdvanceData ctx s s' log (decision aR aM cB hH kK cC s)) := by
  cases http1_advance_effect aR aM cB hH kK cC s s' b h with
  | noop eq reason =>
    subst s'
    have off : decision aR aM cB hH kK cC s = ok none := by
      rcases reason with dead | failed
      · simp [decision, dead]
      · cases live : s.connection.live <;> simp [decision, live, failed]
    rw [off]
    exact ⟨{
      report := .same rfl, evs := [], inv := by simpa using hI, es := [], pushed := Pushed.refl _, on_req := by simp
    }⟩
  | transportFailed live failed _ htf =>
    obtain ⟨s2, q, hab, hcl⟩ := http1_transport_failed_effect aR aM cB hH kK cC s s' htf
    obtain ⟨sc, es1, hp1, hb1⟩ := abandon_response_core aR aM cB hH kK cC s s2 hab
    obtain ⟨evs, hcp⟩ := server_close_raw aR aM cB hH kK cC
      (s := { s2 with read := .Ended, wire := q, front := none, wire_octets := 0#usize,
                      reading := { s2.reading with settled := true } })
      (sc.server.trans hI.is_server) (sc.config.trans hI.cfg)
      (by rw [sc.decoder]; exact hI.dec_server) (by rw [sc.decoder]; exact hI.dec_config)
      (by rw [sc.decoder]; exact hI.dec_hb) (by rw [sc.rules]; exact hI.rules_inv) hI.trace_ok
      (by rw [sc.segment]; exact hI.seg_bound) (by rw [sc.rules]; exact hI.errors_final) hcl
    obtain ⟨es2, hp2, hb2⟩ := hcp.user_benign
    exact ⟨{
      report := by
        simp only [decision, live, ite_true, failed]
        apply Reports.after (mid := s2) _ (.benign hp2 hb2)
        rcases hb1 with rfl | ⟨rd, -, rfl⟩ <;> exact .quiet hp1 rfl
      evs := evs, inv := hcp.inv, es := es1 ++ es2, pushed := hp1.trans hp2
      on_req := fun num hmem => by
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases hb1 with rfl | ⟨rd, -, rfl⟩
          · cases h1
          · simp at h1
        · exact absurd (hb2 _ h2) (by simp [Benign])
    }⟩
  | drove hlive valid hdr =>
    obtain ⟨evs, hdr_p⟩ := server_drive_step aR aM cB hH kK cC hI hlive true hdr
    obtain ⟨es, hp, hno⟩ := hdr_p.user_push
    exact ⟨{
      report := by
        have ran : decision aR aM cB hH kK cC s = ok none := by
          cases below : s.below <;> try exact (valid below).elim
          all_goals simp [decision, hlive, below, hdr, bind_ok, uncurry_apply_pair]
        rw [ran]
        exact .quiet hp (ordinary hno)
      evs := evs, inv := hdr_p.inv, es := es, pushed := hp
      on_req := fun num hmem => False.elim (hno _ hmem)
    }⟩
  | received hlive valid hdr hrec =>
    obtain ⟨evs, hrec_p⟩ := server_receive_step aR aM cB hH kK cC hI hlive b hrec
    obtain ⟨es, hp, hreq⟩ := hrec_p.user_push
    exact ⟨{
      report := by
        have ready : ∃ r, rules.Http1.readable aR aM cB hH kK cC s = ok r := by
          cases (receive_iff aR aM cB hH kK cC s _).mp hrec <;> exact ⟨_, by assumption⟩
        obtain ⟨r, read⟩ := ready
        have same : decision aR aM cB hH kK cC s = whenReady aR aM cB hH kK cC s := by
          cases below : s.below <;> try exact (valid below).elim
          all_goals
            simp only [decision, hlive, ite_true, below, hdr, bind_ok, uncurry_apply_pair,
              Bool.false_eq_true, ite_false, read, whenReady]
            cases r <;> cases s.read <;> rfl
        rw [same]
        exact hrec_p.report
      evs := evs, inv := hrec_p.inv, es := es, pushed := hp, on_req := hreq
    }⟩
  | deadReleased dead hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel
    exact ⟨{
      report := by simp only [decision, dead, Bool.false_eq_true, ite_false]; exact .same hu'
      evs := [], inv := by simpa using hI', es := [], pushed := hu' ▸ Pushed.refl _, on_req := by simp
    }⟩

private theorem server_work_inv {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) {r3 : connection.Rules PENDING} {ev : ServerEvent}
    (hri' : Http1EngineRules.RulesInv ch r3 (log ++ [ev]))
    (hstep : ServerStepOk ch true (fun _ => false) log ev)
    (hnot_recv : ∀ k m v fs, ev ≠ .recvRequest k m v fs)
    (hrc' : Http1EngineRules.recvCount (log ++ [ev]) = Http1EngineRules.recvCount log)
    (hfc' : finalCount (log ++ [ev]) = finalCount log)
    (wm : WorkRuleMeta s.rules r3) (fewer : Http1EngineRules.Fewer s.rules r3) :
    ServerInv ctx { s with server := true, rules := r3 } (log ++ [ev]) where
  is_server := rfl
  cfg := hI.cfg
  dec_server := hI.dec_server
  dec_config := hI.dec_config
  dec_hb := hI.dec_hb
  rules_inv := hri'
  trace_ok := serverTraceOk_snoc_of hI.trace_ok hstep
  exch hl := (hI.exch hl).of_rules_eq wm.first wm.pending fewer
  no_handoff := hI.no_handoff
  seg_bound := hI.seg_bound
  again_started := hI.again_started
  again_seg := hI.again_seg
  stop_shape hl hsp := hI.stop_shape hl (wm.stop_processing ▸ hsp)
  closed_log hor := List.mem_append_left _ (hI.closed_log hor)
  head_ok hl hhd :=
    let h0 := hI.head_ok hl hhd
    { open_req := wm.stop_requests.trans h0.open_req, not_again := h0.not_again
      no_due := wm.pending ▸ specDue_of_noDue_snoc_quiet hnot_recv hfc' h0.no_due
      started_head := fun hs => by rw [wm.pending]; exact h0.started_head hs }
  paused_ok hl hpa :=
    let h0 := hI.paused_ok hl hpa
    { not_started := h0.not_started, not_again := h0.not_again
      no_due := wm.pending ▸ specDue_of_noDue_snoc_quiet hnot_recv hfc' h0.no_due }
  body_ok rd hl hbd :=
    let h0 := hI.body_ok rd hl hbd
    { open_proc := wm.stop_processing.trans h0.open_proc, recv_pos := hrc' ▸ h0.recv_pos
      number_eq := hrc' ▸ h0.number_eq, not_to_close := h0.not_to_close
      close_stops := fun hc => wm.stop_requests.trans (h0.close_stops hc)
      started := h0.started, not_head := h0.not_head, not_stopped := h0.not_stopped }
  discard_ok hl hdi := wm.stop_requests.trans (hI.discard_ok hl hdi)
  order hl hp := wm.order (hI.order hl (wm.stop_processing ▸ hp))
  errors_final := wm.errors_final

theorem server_command_step {ch : Choices} {config : Config}
    {ctx : ServerCtx ch config HEAD LINES}
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE} {log : List ServerEvent}
    (hI : ServerInv ctx s log) (cmd : Command B H)
    (h : rules.Http1.command aR aM cB hH kK cC s cmd = ok s') :
    ∃ evs : List ServerEvent,
      (∀ e ∈ evs, match e with | .recvRequest .. => False | _ => True) ∧
      ServerInv ctx s' (log ++ evs) ∧
      ((s.user.len.val + 1 ≤ USER.val →
        s'.user.len.val = s.user.len.val + 1 ∧
        ∃ r, s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
          then s.user.head.val + s.user.len.val
          else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r))) ∨
       (match cmd with
        | .Process n => ∃ k, k % 2 ^ 64 = n.val ∧ evs = [.process k]
        | .Processed n => ∃ k, k % 2 ^ 64 = n.val ∧ evs = [.finishProcessing k]
        | .Response _ _ _ st _ _ _ _ => ∃ k c, ServerEvent.sendResponse k st.val c ∈ evs
        | .Close => ServerEvent.close ∈ log ++ evs
        | _ => True)) := by
  have href : ∀ (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : Refusal),
      s1.user = s.user → ServerInv ctx s1 log →
      rules.Http1.emit aR aM cB hH kK cC s1 (Event.Refused r) = ok s' →
      ServerInv ctx s' log ∧
      (s.user.len.val + 1 ≤ USER.val →
        s'.user.len.val = s.user.len.val + 1 ∧
        ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
          then s.user.head.val + s.user.len.val
          else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
    intro s1 r hu1 hI1 hem
    obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s1 (Event.Refused r) s' hem
    refine ⟨hI1.of_sameCore sc, fun hlt => ?_⟩
    rcases hp with ⟨-, hp⟩ | ⟨hge, -⟩
    · rw [hu1] at hp
      refine ⟨by simpa using hp.len, r, ?_⟩
      have hs0 := hp.slots 0 (by simp)
      simpa [Http1EngineLengthBody.qpos] using hs0
    · rw [hu1] at hge; omega
  cases http1_command_effect aR aM cB hH kK cC s s' cmd h with
  | dead hem =>
    obtain ⟨hI', href'⟩ := href s Refusal.Closed rfl hI hem
    exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
  | live hlive done1 s1 disp after =>
    have hcancel : ∀ (hu : s1.user = s.user) (hI1 : ServerInv ctx s1 log),
        done1 = false →
        ServerInv ctx s' log ∧
        (s.user.len.val + 1 ≤ USER.val →
          s'.user.len.val = s.user.len.val + 1 ∧
          ∃ r', s'.user.slots.val[if s.user.head.val + s.user.len.val < USER.val
            then s.user.head.val + s.user.len.val
            else s.user.head.val + s.user.len.val - USER.val]? = some (some (Event.Refused r'))) := by
      intro hu hI1 hdf
      rcases after with ⟨ht, _⟩ | ⟨-, htail⟩
      · rw [hdf] at ht; cases ht
      · obtain ⟨e1, hem⟩ := htail.enc_emit
        exact href { s1 with encoder := e1 } Refusal.Invalid hu
          (hI1.of_sameCore {
            server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl,
            connection := rfl, decoder := rfl, reading := rfl, segment := rfl, carry := rfl,
            below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl
          }) hem
    have hdone : done1 = true → s' = s1 := fun ht => by
      rcases after with ⟨-, heq⟩ | ⟨hf, -⟩
      · exact heq
      · rw [ht] at hf; cases hf
    cases disp with
    | request head context method target version room kind wait line _ hcmd hcr =>
      obtain ⟨hdf, rfl⟩ := client_request_server_noop aR aM cB hH kK cC s s1 hI.is_server
        head line room kind wait context done1 hcr
      obtain ⟨hI', href'⟩ := hcancel rfl hI hdf
      exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
    | response head context version status reason room kind drain resp hst hcmd hresp =>
      obtain ⟨evs, hr_p⟩ :=
        server_respond_step aR aM cB hH kK cC hI hlive head resp room drain done1 hresp
      cases done1 with
      | false =>
        obtain ⟨rfl, hu2⟩ := hr_p.on_false rfl
        obtain ⟨hI', href'⟩ := hcancel hu2 (by simpa using hr_p.inv) rfl
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      | true =>
        have heq := hdone rfl; subst heq
        have hdt' := hr_p.on_true rfl; rw [hst] at hdt'; subst hcmd
        exact ⟨evs, hr_p.no_req, hr_p.inv, Or.inr hdt'⟩
    | content bytes hcmd hsd =>
      cases send_data_core aR aM cB hH kK cC s bytes (done1, s1) hsd with
      | idle hf sc2 hu2 =>
        obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      | keep ht w hw hk =>
        have heq := hdone ht; subst heq
        obtain ⟨w', hw', hcl_eq⟩ := hk.write_body
        have hI' : ServerInv ctx s' log := {
          is_server := hk.base.server.trans hI.is_server, cfg := hk.base.config.trans hI.cfg
          dec_server := by rw [hk.base.decoder]; exact hI.dec_server
          dec_config := by rw [hk.base.decoder]; exact hI.dec_config
          dec_hb := by rw [hk.base.decoder]; exact hI.dec_hb
          rules_inv := hk.rules ▸ hI.rules_inv, trace_ok := hI.trace_ok
          exch := by rw [hk.connection, hk.exchanges, hk.oldest, hk.rules]; exact hI.exch
          no_handoff := by rw [hk.connection, hk.handoff]; exact hI.no_handoff
          seg_bound := by rw [hk.base.segment]; exact hI.seg_bound
          again_started := by rw [hk.connection, hk.base.reading]; exact hI.again_started
          again_seg := by rw [hk.connection, hk.base.reading, hk.base.segment]; exact hI.again_seg
          stop_shape := fun hl hsp => by
            obtain ⟨hw0, hr0⟩ := hI.stop_shape (hk.connection ▸ hl) (hk.rules ▸ hsp)
            refine ⟨?_, hk.read ▸ hr0⟩
            rcases hw0 with h0 | ⟨w0, h0, hc0⟩
            · rw [hw] at h0; cases h0
            · rw [hw] at h0; cases h0; exact Or.inr ⟨w', hw', by rw [hcl_eq]; exact hc0⟩
          closed_log := fun hor => by
            rcases hor with hl | hw0
            · exact hI.closed_log (Or.inl (hk.connection ▸ hl))
            · rw [hw'] at hw0; cases hw0
          head_ok := fun hl hr => by
            have h0 := hI.head_ok (hk.connection ▸ hl) (hk.read ▸ hr)
            exact { open_req := by rw [hk.rules]; exact h0.open_req,
                    not_again := by rw [hk.base.reading]; exact h0.not_again,
                    no_due := by rw [hk.rules]; exact h0.no_due,
                    started_head := by rw [hk.base.reading, hk.rules, hk.base.decoder]; exact h0.started_head }
          paused_ok := fun hl hr => by
            have h0 := hI.paused_ok (hk.connection ▸ hl) (hk.read ▸ hr)
            exact { not_started := by rw [hk.base.reading]; exact h0.not_started,
                    not_again := by rw [hk.base.reading]; exact h0.not_again,
                    no_due := by rw [hk.rules]; exact h0.no_due }
          body_ok := fun rd hl hr => by
            have h0 := hI.body_ok rd (hk.connection ▸ hl) (hk.read ▸ hr)
            exact { open_proc := by rw [hk.rules]; exact h0.open_proc,
                    recv_pos := h0.recv_pos, number_eq := h0.number_eq, not_to_close := h0.not_to_close,
                    close_stops := by rw [hk.rules]; exact h0.close_stops,
                    started := by rw [hk.base.reading]; exact h0.started,
                    not_head := by rw [hk.base.decoder]; exact h0.not_head,
                    not_stopped := by rw [hk.base.decoder]; exact h0.not_stopped }
          discard_ok := by rw [hk.connection, hk.read, hk.rules]; exact hI.discard_ok
          order := by rw [hk.connection, hk.read, hk.rules]; exact hI.order
          errors_final := by rw [hk.rules]; exact hI.errors_final
        }
        subst hcmd; exact ⟨[], by simp, by simpa using hI', Or.inr trivial⟩
      | finish ht w hw _ s_pre hfs hm =>
        have heq := hdone ht; subst heq
        have hI_pre : ServerInv ctx s_pre log := {
          is_server := hm.server.trans hI.is_server, cfg := hm.config.trans hI.cfg
          dec_server := by rw [hm.decoder]; exact hI.dec_server
          dec_config := by rw [hm.decoder]; exact hI.dec_config
          dec_hb := by rw [hm.decoder]; exact hI.dec_hb
          rules_inv := hm.rules ▸ hI.rules_inv, trace_ok := hI.trace_ok
          exch := by rw [hm.connection, hm.exchanges, hm.oldest, hm.rules]; exact hI.exch
          no_handoff := by rw [hm.connection, hm.handoff]; exact hI.no_handoff
          seg_bound := by rw [hm.segment]; exact hI.seg_bound
          again_started := by rw [hm.connection, hm.reading]; exact hI.again_started
          again_seg := by rw [hm.connection, hm.reading, hm.segment]; exact hI.again_seg
          stop_shape := fun hl hsp => by
            obtain ⟨hw0, hr0⟩ := hI.stop_shape (hm.connection ▸ hl) (hm.rules ▸ hsp)
            refine ⟨?_, hm.read ▸ hr0⟩
            rcases hw0 with h0 | ⟨w0, h0, hc0⟩
            · rw [hw] at h0; cases h0
            · rw [hw] at h0; cases h0; exact Or.inr ⟨_, hm.write, hc0⟩
          closed_log := fun hor => by
            rcases hor with hl | hw0
            · exact hI.closed_log (Or.inl (hm.connection ▸ hl))
            · rw [hm.write] at hw0; cases hw0
          head_ok := fun hl hr => by
            have h0 := hI.head_ok (hm.connection ▸ hl) (hm.read ▸ hr)
            exact { open_req := by rw [hm.rules]; exact h0.open_req,
                    not_again := by rw [hm.reading]; exact h0.not_again,
                    no_due := by rw [hm.rules]; exact h0.no_due,
                    started_head := by rw [hm.reading, hm.rules, hm.decoder]; exact h0.started_head }
          paused_ok := fun hl hr => by
            have h0 := hI.paused_ok (hm.connection ▸ hl) (hm.read ▸ hr)
            exact { not_started := by rw [hm.reading]; exact h0.not_started,
                    not_again := by rw [hm.reading]; exact h0.not_again,
                    no_due := by rw [hm.rules]; exact h0.no_due }
          body_ok := fun rd hl hr => by
            have h0 := hI.body_ok rd (hm.connection ▸ hl) (hm.read ▸ hr)
            exact { open_proc := by rw [hm.rules]; exact h0.open_proc,
                    recv_pos := h0.recv_pos, number_eq := h0.number_eq, not_to_close := h0.not_to_close,
                    close_stops := by rw [hm.rules]; exact h0.close_stops,
                    started := by rw [hm.reading]; exact h0.started,
                    not_head := by rw [hm.decoder]; exact h0.not_head,
                    not_stopped := by rw [hm.decoder]; exact h0.not_stopped }
          discard_ok := by rw [hm.connection, hm.read, hm.rules]; exact hI.discard_ok
          order := by rw [hm.connection, hm.read, hm.rules]; exact hI.order
          errors_final := by rw [hm.rules]; exact hI.errors_final
        }
        obtain ⟨evs, hfs_p⟩ :=
          server_finish_sending_step aR aM cB hH kK cC hI_pre (hm.connection ▸ hlive) _ hm.write hfs
        subst hcmd
        exact ⟨evs, fun e he => by rcases hfs_p.evs_eq with rfl | rfl <;> simp at he; subst he; trivial,
          hfs_p.inv, Or.inr trivial⟩
    | finishCloseDelim hcmd hscde =>
      obtain ⟨ht, s_hc, hhc, hfc⟩ := send_close_delimited_end_server aR aM cB hH kK cC s s1 hI.is_server done1 hscde
      have heq := hdone ht; subst heq
      obtain ⟨evs, hcp⟩ := server_half_close_finish aR aM cB hH kK cC hI hhc hfc
      subst hcmd
      exact ⟨evs, fun e he => by rcases hcp.evs_eq with rfl | rfl <;> simp at he; subst he; trivial,
        hcp.inv, Or.inr trivial⟩
    | finishBody hcmd hse =>
      rcases send_end_core aR aM cB hH kK cC s none (done1, s1) hse with
        ⟨hf, sc2, hu2⟩ | ⟨ht, w', s_pre, hsef⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        obtain ⟨evs, hfs_p⟩ := server_finish_sending_step aR aM cB hH kK cC
          (hI.of_sameCore hsef.core) (hsef.core.connection ▸ hlive) w' (hsef.core.write ▸ hsef.write_eq) hsef.finish
        subst hcmd
        exact ⟨evs, fun e he => by rcases hfs_p.evs_eq with rfl | rfl <;> simp at he; subst he; trivial,
          hfs_p.inv, Or.inr trivial⟩
    | finishWith trailers room hcmd hse =>
      rcases send_end_core aR aM cB hH kK cC s (some (trailers, room)) (done1, s1) hse with
        ⟨hf, sc2, hu2⟩ | ⟨ht, w', s_pre, hsef⟩
      · obtain ⟨hI', href'⟩ := hcancel hu2 (hI.of_sameCore sc2) hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        obtain ⟨evs, hfs_p⟩ := server_finish_sending_step aR aM cB hH kK cC
          (hI.of_sameCore hsef.core) (hsef.core.connection ▸ hlive) w' (hsef.core.write ▸ hsef.write_eq) hsef.finish
        subst hcmd
        exact ⟨evs, fun e he => by rcases hfs_p.evs_eq with rfl | rfl <;> simp at he; subst he; trivial,
          hfs_p.inv, Or.inr trivial⟩
    | process number hcmd hp =>
      obtain ⟨r3, hpr, rfl⟩ := process_server_effect aR aM cB hH kK cC s s1 hI.is_server number done1 hp
      rcases Http1EngineRules.process_spec ch hI.rules_inv number (done1, r3) hpr with
        ⟨hf, hr3⟩ | ⟨ht, k, hwp⟩
      · dsimp only at hf hr3; subst hr3
        obtain ⟨hI', href'⟩ := hcancel rfl
          (hI.of_sameCore { server := hI.is_server.symm, config := rfl, rules := rfl, read := rfl,
                            write := rfl, connection := rfl, decoder := rfl, reading := rfl,
                            segment := rfl, carry := rfl, below := rfl, exchanges := rfl,
                            oldest := rfl, handoff := rfl }) hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        have wm := rowAt_error_of_process s.rules r3 number done1 hI.rules_inv.start hI.rules_inv.pend
          hpr hI.errors_final
        subst hcmd
        exact ⟨[.process k], by simp,
          server_work_inv hI hwp.inv hwp.step_ok (fun _ _ _ _ he => by cases he)
            (by rw [Http1EngineRules.recvCount_append]; rfl)
            (by rw [Http1EngineRules.finalCount_append]; rfl) wm (Http1EngineRules.process_fewer hpr),
          Or.inr ⟨k, hwp.mod_eq, rfl⟩⟩
    | processed number hcmd hp =>
      obtain ⟨r3, hpr, rfl⟩ := processed_server_effect aR aM cB hH kK cC s s1 hI.is_server number done1 hp
      rcases Http1EngineRules.processed_spec ch hI.rules_inv number (done1, r3) hpr with
        ⟨hf, hr3⟩ | ⟨ht, k, hwp⟩
      · dsimp only at hf hr3; subst hr3
        obtain ⟨hI', href'⟩ := hcancel rfl
          (hI.of_sameCore { server := hI.is_server.symm, config := rfl, rules := rfl, read := rfl,
                            write := rfl, connection := rfl, decoder := rfl, reading := rfl,
                            segment := rfl, carry := rfl, below := rfl, exchanges := rfl,
                            oldest := rfl, handoff := rfl }) hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        have wm := rowAt_error_of_processed s.rules r3 number done1 hI.rules_inv.start hI.rules_inv.pend
          hpr hI.errors_final
        subst hcmd
        exact ⟨[.finishProcessing k], by simp,
          server_work_inv hI hwp.inv hwp.step_ok (fun _ _ _ _ he => by cases he)
            (by rw [Http1EngineRules.recvCount_append]; rfl)
            (by rw [Http1EngineRules.finalCount_append]; rfl) wm (Http1EngineRules.processed_fewer hpr),
          Or.inr ⟨k, hwp.mod_eq, rfl⟩⟩
    | close hcmd hac =>
      rcases application_close_effect aR aM cB hH kK cC s s1 done1 hac with
        ⟨hf, rfl⟩ | ⟨ht, hstop⟩
      · obtain ⟨hI', href'⟩ := hcancel rfl hI hf
        exact ⟨[], by simp, by simpa using hI', Or.inl href'⟩
      · have heq := hdone ht; subst heq
        obtain ⟨run⟩ := stop_effect aR aM cB hH kK cC s _ hstop
        obtain ⟨sc, -⟩ := abandon_response_core aR aM cB hH kK cC s run.s_ab run.abandon
        obtain ⟨evs, hcp⟩ := server_half_close_finish aR aM cB hH kK cC (hI.of_sameCore sc)
          run.half_close run.finish_closure
        subst hcmd
        exact ⟨evs, fun e he => by rcases hcp.evs_eq with rfl | rfl <;> simp at he; subst he; trivial,
          hcp.inv, Or.inr hcp.mem_close⟩

end ServerDrive

end Http1EngineRuns
