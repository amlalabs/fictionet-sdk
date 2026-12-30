import Http1Engine.Lemmas.Runs.Server.ReadDispatch

/-! # Preserving server invariants when reading transport input -/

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
      order := hI.order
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
      order := hI.order
      discard_ok := hI.discard_ok, errors_final := hI.errors_final
    }
    exact ⟨[], { inv := by simpa using hI1.of_sameCore sc,
                 user_push := ⟨[], hu ▸ Pushed.refl _, by simp⟩ }⟩
  | released hrel =>
    obtain ⟨hI', hu'⟩ := hI.of_release_segment hrel
    exact ⟨[], { inv := by simpa using hI', user_push := ⟨[], hu' ▸ Pushed.refl _, by simp⟩ }⟩

end ServerReadDispatch

end Http1EngineRuns
