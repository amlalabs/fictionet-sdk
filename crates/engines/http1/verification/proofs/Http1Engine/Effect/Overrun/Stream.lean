import Http1Engine.Effect.Overrun.RequestHead
import Http1Engine.Effect.Overrun.ResponseHead
import Http1Engine.Effect.Returns.EndOfStream

/-! # What the end of the stream puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open fictionet_proto_http1.http1.decoder (Event Decoder)
open Http1EnginePorts (Offer.Report)
open Http1EngineReturns (RunInv)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s mid next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem decoded_fits {event base}
    (takes : (event = .RequestHead ∨ ∃ err, event = .RejectedHead err) → Takes s)
    (report : Offer.Report s.decoder (some event))
    (run : rules.Http1.decoded aR aM cB hH kK cC s event base = ok next) : Fits s next 6 2 := by
  cases (decoded_iff ..).mp run
  case reqHead event call =>
    subst event
    have count : s.decoder.fields.val ≤ LINES.val := by simpa using (report (.inl rfl)).count
    have h := head_fits aR aM cB hH kK cC (by exact (takes (.inl rfl)).same rfl rfl rfl rfl) (by exact count) call
    exact Fits.mono h (by simp) (by simp)
  case rejHead err event call =>
    have h := refusal_fits aR aM cB hH kK cC (by exact (takes (.inr ⟨err, event⟩)).same rfl rfl rfl rfl) call
    exact Fits.mono h (by simp) (by simp)
  case respHead call =>
    have h := response_fits aR aM cB hH kK cC call
    exact h
  case rejResp call => exact (rejected_fits aR aM cB hH kK cC call).mono (by simp) (by simp)
  case contentBody call =>
    have h := data_fits aR aM cB hH kK cC call
    exact Fits.mono h (by simp) (by simp)
  case endBody call =>
    have h := (received_end_fits aR aM cB hH kK cC call).1
    exact Fits.mono h (by simp) (by simp)
  case brokenBody call => exact (broken_fits aR aM cB hH kK cC call).1.mono (by simp) (by simp)
  all_goals grind only [Fits]

private theorem told_side {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    next.server = s.server := (emit_core aR aM cB hH kK cC _ _ _ run).1.server

private theorem refused_fits {err base} (takes : Takes s)
    (run : rules.Http1.decoded aR aM cB hH kK cC s (.RejectedHead err) base = ok next) :
    Fits s next 1 0 ∧ next.server = s.server := by
  cases (decoded_iff ..).mp run <;> try contradiction
  rename_i call
  have h := refusal_fits aR aM cB hH kK cC (by exact takes.same rfl rfl rfl rfl) call
  refine ⟨h, ?_⟩
  cases (server_rejected_iff ..).mp call with
  | overrun _ _ _ _ eq => rw [eq]
  | insertNone _ _ _ _ _ row told eq =>
    rw [eq]
    exact (told_side aR aM cB hH kK cC told).trans
      (http1_insert_sameCore aR aM cB hH kK cC _ _ _ _ _ row).1.server
  | inserted _ _ _ _ _ _ _ _ row _ told eq =>
    rw [eq]
    exact (told_side aR aM cB hH kK cC told).trans
      (http1_insert_sameCore aR aM cB hH kK cC _ _ _ _ _ row).1.server

private theorem completed_fits {base} (server : s.server = true)
    (run : rules.Http1.decoded aR aM cB hH kK cC s .EndBody base = ok next) :
    Fits s next 1 0 ∧ next.server = s.server := by
  cases (decoded_iff ..).mp run <;> try contradiction
  case endOther eq => grind only [Fits]
  case endBody call =>
    refine ⟨(received_end_fits aR aM cB hH kK cC call).2 server, ?_⟩
    obtain ⟨r⟩ := (receive_end_iff ..).mp call
    have active := r.hact
    cases (finish_receive_iff ..).mp r.hfr <;>
      grind only [active_eq, ok.injEq, → told_side]

/-- Off a body the end of one changes nothing that counts. -/
private theorem passed_fits {base} (read : ∀ rd, s.read ≠ .Body rd)
    (run : rules.Http1.decoded aR aM cB hH kK cC s .EndBody base = ok next) :
    Fits s next 0 0 ∧ next.server = s.server ∧ next.rules = s.rules := by
  cases (decoded_iff ..).mp run <;> grind only [Fits]

/-- The message being read is settled first. On a client nothing is told
of it: a body whose last octets were read has been completed already. -/
private theorem settled_fits (inv : RunInv s) (live : s.connection.live = true)
    (read : s.read ≠ .Ended) (seg : ∀ rd, s.read = .Body rd → s.segment = none)
    (first : EosDecOutcome aR aM cB hH kK cC s mid) :
    (s.server = true → Fits s mid 1 0 ∧ mid.server = true) ∧
    (s.server = false → Fits s mid 0 0 ∧ mid.server = false ∧ mid.rules = s.rules) := by
  cases first
  case skipped | decNone => grind only [Fits]
  case decEvent started step d ended event told call =>
    have facts := decoder_end_meta _ ended
    cases inv with
    | server inv =>
      refine ⟨fun server => ?_, fun client => absurd client (by simp [inv.is_server])⟩
      cases mode : s.read with
      | Head =>
        obtain ⟨free, _, head⟩ := (inv.head_ok live mode).started_head started.1
        obtain silent | ⟨err, refused⟩ := facts.head_event head.state
        · cases told.symm.trans silent
        cases told.symm.trans refused
        have h := refused_fits aR aM cB hH kK cC
          (by exact (Takes.of_run (.server inv) live server mode free).same rfl rfl rfl rfl) call
        exact ⟨h.1, h.2.trans server⟩
      | Body rd =>
        obtain silent | done := facts.non_head_event (inv.body_ok rd live mode).not_head
        · cases told.symm.trans silent
        cases told.symm.trans done
        have h := completed_fits aR aM cB hH kK cC (by exact server) call
        exact ⟨h.1, h.2.trans server⟩
      | Paused => exact absurd started.1 (by simp [(inv.paused_ok live mode).not_started])
      | Discard => exact absurd mode started.2
      | Ended => exact absurd mode read
    | client inv =>
      refine ⟨fun server => absurd server (by simp [inv.is_client]), fun client => ?_⟩
      have off : ∀ rd, s.read ≠ .Body rd := by
        intro rd mode
        have body := inv.body_ok rd live mode
        have silent := facts.silent body.not_head fun done =>
          inv.again_seg live (.inr ⟨rd, mode⟩) (body.waits.2 done) (seg rd mode)
        cases told.symm.trans silent
      obtain silent | done := facts.client_event inv.dec_server
      · cases told.symm.trans silent
      cases told.symm.trans done
      have h := passed_fits aR aM cB hH kK cC (by exact off) call
      exact ⟨h.1, h.2.1.trans client, h.2.2⟩

private theorem tail_fits {ending} (tail : EosGeneralTail aR aM cB hH kK cC s next ending) :
    (s.server = true → Fits s next 3 1) ∧
    (s.server = false → Fits s next (max (s.rules.pending.val + 2) 4) 1) := by
  cases tail with
  | serverHead _ _ call =>
    obtain ⟨_, _, rfl⟩ := server_eof_effect aR aM cB hH kK cC _ _ call
    grind only [Fits]
  | clientHead client _ call =>
    have h := client_eof_fits aR aM cB hH kK cC call
    exact ⟨by simp [client], fun _ => h.mono (by simp) le_rfl⟩
  | closeBodyClean rd _ _ _ call =>
    obtain ⟨_, told, close⟩ := close_body_eof_effect aR aM cB hH kK cC _ _ rd call
    have h := (emit_fits aR aM cB hH kK cC told).trans (close_fits aR aM cB hH kK cC close)
    exact ⟨fun _ => h, fun _ => Fits.mono h (by simp) le_rfl⟩
  | closeBodyBroken rd _ _ _ call =>
    have h := fail_fits aR aM cB hH kK cC (close_body_broken_effect aR aM cB hH kK cC _ _ rd call)
    exact ⟨fun side => Fits.mono (h.2 side) (by simp) (by simp),
      fun _ => Fits.mono h.1 (by simp) le_rfl⟩
  | bodyEof rd _ _ call =>
    obtain ⟨_, failed, rfl⟩ := body_eof_effect aR aM cB hH kK cC _ _ rd call
    have h := fail_fits aR aM cB hH kK cC failed
    exact ⟨fun side => Fits.mono (h.2 side) (by simp) (by simp),
      fun _ => Fits.mono h.1 (by simp) le_rfl⟩
  | pausedEof _ call =>
    obtain ⟨_, _, rfl⟩ := paused_eof_effect aR aM cB hH kK cC _ _ call
    grind only [Fits]
  | discardEof _ call =>
    have h := finish_closure_fits aR aM cB hH kK cC (discard_eof_effect aR aM cB hH kK cC _ _ call)
    exact ⟨fun _ => Fits.mono h (by simp) le_rfl, fun _ => Fits.mono h (by simp) le_rfl⟩
  | endedEof => grind only [Fits]

theorem stream_fits {b} (inv : RunInv s) (live : s.connection.live = true)
    (read : s.read ≠ .Ended) (seg : ∀ rd, s.read = .Body rd → s.segment = none)
    (run : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, next)) :
    Fits s next (max (s.rules.pending.val + 2) 6) 2 := by
  cases (end_of_stream_iff ..).mp run
  case ran first tail eq =>
    cases eq
    have first := settled_fits aR aM cB hH kK cC inv live read seg first
    have tail := tail_fits aR aM cB hH kK cC tail
    cases side : s.server
    · obtain ⟨one, same, rules⟩ := first.2 side
      rw [rules] at tail
      exact (one.trans (tail.2 same)).mono (by simp; omega) (by simp)
    · obtain ⟨one, same⟩ := first.1 side
      exact (one.trans (tail.1 same)).mono (by simp) (by simp)
  all_goals grind only [Fits]

end Http1Timeout
