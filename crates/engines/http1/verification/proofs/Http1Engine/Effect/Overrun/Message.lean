import Http1Engine.Effect.Overrun.Stream
import Http1Engine.Effect.Returns.RankEvent

/-! # What reading a message puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EnginePorts (DecoderPath)
open Http1EngineReturns (RunInv step_silent)
open fictionet_proto_http1.http1.decoder (Decoder)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s start next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- All the octets that the held range announces can be read. -/
def Whole (s : Engine) : Prop :=
  ∀ held bytes, s.segment = some held →
    fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok bytes →
      bytes.length = (OctetsProofs.length held.bytes).val

/-- What the reader brings to a step of its decoder. -/
structure Reads (s : Engine) (d : Decoder HEAD LINES) : Prop where
  path : DecoderPath d
  side : d.server = s.server
  live : ∀ a, d.state ≠ .Stopped a
  takes : d.state = .Head → s.server = true → Takes s

private theorem step_fits {held bytes rest step d i b} (whole : Whole aR s)
    (reads : Reads s s.decoder) (same : start.segment = s.segment)
    (t : ReadMsgStepPost aR aM cB hH kK cC start s next held bytes rest step d i b) :
    Fits s next 6 2 := by
  cases t.disp with
  | noneStay silent stays eq =>
    obtain ⟨_, all⟩ := (step_silent reads.path reads.live t.dec_step silent).resolve_right
      fun stop => stays stop.1
    have size := Http1EngineLengthBody.tail_len _ _ rest t.tail
    have full := whole held bytes (same.symm.trans t.seg_eq) t.bytes0
    have moves : readStalled held step.consumed = false := by
      simp only [readStalled, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
      intro more stuck
      rw [stuck] at all
      scalar_tac
    simp [eq, moves, Fits]
  | noneGaveUp silent stop call =>
    have client := ((step_silent reads.path reads.live t.dec_step silent).resolve_left
      fun open_ => by simp [stop] at open_).2
    rw [reads.side] at client
    cases (gave_up_iff ..).mp call with
    | serverNoop server => cases client.symm.trans server
    | clientHead _ _ call =>
      have h := rejected_fits aR aM cB hH kK cC call
      exact Fits.mono h (by simp) (by simp)
    | clientBody _ _ _ call =>
      have h := (fail_fits aR aM cB hH kK cC call).1
      exact Fits.mono h (by simp) (by simp)
    | clientOther _ _ eq => grind only [Fits]
  | someEvent ev told call =>
    have report := (reads.path.offer.step t.dec_step).2
    rw [told] at report
    have takes (request : ev = .RequestHead ∨ ∃ err, ev = .RejectedHead err) : Takes s := by
      have head : s.decoder.state = .Head := by
        by_contra body
        have event := (decoder_step_body _ _ body reads.live t.dec_step).out.body_event
        unfold Http1DecoderBody.BodyEvent at event
        grind only
      refine reads.takes head ?_
      by_contra client
      have event := (decoder_step_head_enter _ _ head t.dec_step).client_event
        (by simpa [reads.side] using client)
      cases event <;> grind only
    have h := decoded_fits aR aM cB hH kK cC (by exact fun request => (takes request).same rfl rfl rfl rfl)
      (by exact report) call
    exact h

/-- The reader opens its decoder for the next message. -/
private theorem opened {d before : Decoder HEAD LINES} (path : DecoderPath d)
    (side : before.server = s.server) (begun : before.begin = ok d)
    (takes : s.server = true → Takes s) : Reads s d := by
  obtain ⟨_, _, spec⟩ := Http1BridgeDecoder.begin_spec before
  cases Result.ok_injective (spec.symm.trans begun)
  exact ⟨path, side, by simp, fun _ => takes⟩

/-- The message whose octets are being read. -/
private theorem reading (inv : RunInv s) (live : s.connection.live = true)
    (mode : s.read = .Head ∨ ∃ rd, s.read = .Body rd) (started : s.reading.started = true)
    (path : DecoderPath s.decoder) : Reads s s.decoder := by
  refine ⟨path, inv.decoder_side, ?_, fun head server => ?_⟩
  · cases inv with
    | server inv =>
      obtain mode | ⟨rd, mode⟩ := mode
      · obtain ⟨_, _, head⟩ := (inv.head_ok live mode).started_head started
        simp [head.state]
      · exact (inv.body_ok rd live mode).not_stopped
    | client inv =>
      obtain mode | ⟨rd, mode⟩ := mode
      · obtain ⟨head⟩ := (inv.head_ok live mode).started_head started
        simp [head.head_at.state]
      · exact (inv.body_ok rd live mode).not_stopped
  · cases inv with
    | server inv =>
      obtain mode | ⟨rd, mode⟩ := mode
      · exact .of_run (.server inv) live server mode ((inv.head_ok live mode).started_head started).1
      · exact absurd head (inv.body_ok rd live mode).not_head
    | client inv => cases server.symm.trans inv.is_client

private theorem _root_.Http1EngineReturns.RunInv.head_quiet (inv : RunInv s)
    (live : s.connection.live = true) (server : s.server = true) (head : s.read = .Head) :
    s.reading.again = false := by
  cases inv with
  | server inv => exact (inv.head_ok live head).not_again
  | client inv => cases server.symm.trans inv.is_client

theorem message_fits {b} (inv : RunInv s) (live : s.connection.live = true)
    (mode : s.read = .Head ∨ ∃ rd, s.read = .Body rd) (path : DecoderPath s.decoder)
    (whole : Whole aR s)
    (ready : s.read = .Head → rules.Http1.message_ready aR aM cB hH kK cC s = ok true)
    (run : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, next)) :
    Fits s next (max (s.rules.pending.val + 2) 6) 2 := by
  cases (read_message_iff ..).mp run with
  | eos seg call =>
    exact stream_fits aR aM cB hH kK cC inv live (by obtain h | ⟨_, h⟩ := mode <;> simp [h]) (fun _ _ => seg) call
  | release _ _ _ _ _ _ call =>
    cases (release_segment_iff ..).mp call <;> grind only [Fits]
  | extra _ _ _ _ _ _ _ _ _ call eq =>
    cases eq
    exact (close_fits aR aM cB hH kK cC (extra_effect aR aM cB hH kK cC _ _ call)).mono
      (by simp) (by simp)
  | stepped _ _ _ _ _ started _ _ _ _ _ _ _ t eq =>
    cases eq
    exact (step_fits aR aM cB hH kK cC whole (reading inv live mode started path) rfl t).mono
      (by simp) le_rfl
  | startedServer held len seg size unread fresh server _ begun _ _ _ _ _ _ _ t eq =>
    cases eq
    have head : s.read = .Head := by
      refine mode.resolve_right fun ⟨rd, body⟩ => ?_
      cases inv with
      | server inv => simp [(inv.body_ok rd live body).started] at fresh
      | client inv => cases server.symm.trans inv.is_client
    have room := message_ready_server_full aR aM cB hH kK cC s server held len seg size
      (unread.resolve_right (by simp [inv.head_quiet live server head])) fresh (ready head)
    have takes := Takes.of_run inv live server head
      (by simpa [Http1EngineRules.rules_full_eq] using room)
    have h := step_fits aR aM cB hH kK cC (by exact whole)
      (by exact opened (path.begin begun) inv.decoder_side begun fun _ => takes.same rfl rfl rfl rfl)
      (by rfl) t
    exact Fits.mono h (by simp) le_rfl
  | startedClient _ _ _ _ _ _ client exchange _ _ begun _ _ _ _ _ _ _ t eq =>
    cases eq
    have h := step_fits aR aM cB hH kK cC (by exact whole)
      (by exact opened (before := { s.decoder with asked := exchange.asked }) (path.response begun)
            inv.decoder_side begun fun server => by cases client.symm.trans server)
      (by rfl) t
    exact Fits.mono h (by simp) le_rfl

/-- What the engine makes sure of before it reads. -/
private theorem reading_room (ready : rules.Http1.readable aR aM cB hH kK cC s = ok true) :
    s.user.len.val + max (s.rules.pending.val + 2) 6 ≤ USER.val ∧ s.wire.len.val + 2 ≤ WIRE.val := by
  have room : rules.Http1.read_room aR aM cB hH kK cC s = ok true := by
    cases (readable_iff ..).mp ready <;> first | assumption | contradiction
  cases (read_room_iff ..).mp room with
  | parked _ no => cases no
  | checked _ ends sum room =>
    have counted := (room_count aR aM cB hH kK cC).mp room
    have sum := Http1EngineLengthBody.uadd_ok sum
    unfold readRoomEvents at counted
    split at counted <;> rename_i more <;>
      simp only [rules.HEAD_EVENTS, rules.READ_WRITES, gt_iff_lt, UScalar.lt_equiv] at counted more <;>
      scalar_tac

theorem receive_keeps {b} (inv : RunInv s) (live : s.connection.live = true)
    (path : DecoderPath s.decoder) (whole : Whole aR s)
    (run : rules.Http1.receive aR aM cB hH kK cC s = ok (b, next)) : next.overrun = s.overrun := by
  have room (ready) := reading_room aR aM cB hH kK cC (s := s) ready
  have settle {e w} (ready) (h : Fits s next e w) (events : e ≤ max (s.rules.pending.val + 2) 6)
      (writes : w ≤ 2) : next.overrun = s.overrun :=
    (h.mono events writes (room ready).1 (room ready).2).1
  cases (receive_iff ..).mp run with
  | notReadable _ eq => cases eq; rfl
  | readHead ready mode call =>
    exact settle ready (message_fits aR aM cB hH kK cC inv live (.inl mode) path whole
      (fun _ => readable_head_message_ready aR aM cB hH kK cC s mode ready) call) le_rfl le_rfl
  | readBody ready rd mode _ call =>
    exact settle ready (message_fits aR aM cB hH kK cC inv live (.inr ⟨rd, mode⟩) path whole
      (by simp [mode]) call) le_rfl le_rfl
  | receiveData ready _ _ _ _ call =>
    exact settle ready (data_fits aR aM cB hH kK cC call) (by simp) (by simp)
  | pausedEos ready mode call =>
    exact settle ready (stream_fits aR aM cB hH kK cC inv live (by simp [mode]) (by simp [mode]) call)
      le_rfl le_rfl
  | discardEos ready _ seg call =>
    exact settle ready (stream_fits aR aM cB hH kK cC inv live (by simp [*]) (fun _ _ => seg) call)
      le_rfl le_rfl
  | discardUnread _ _ _ _ _ _ call eq =>
    cases eq
    cases (discard_iff ..).mp call <;> grind only [active_eq, ok.injEq]
  | discardRelease _ _ _ _ _ call | endedRelease _ _ call =>
    cases (release_segment_iff ..).mp call <;> grind only

end Http1Timeout
