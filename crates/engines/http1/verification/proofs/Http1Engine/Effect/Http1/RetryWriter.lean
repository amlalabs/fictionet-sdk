import Http1Engine.Effect.Returns.Rank
import Http1Engine.Effect.Http1.RetryOffers
import Http1Engine.Effect.Http1.DecoderPath
import Http1Engine.Effect.Http1.RetryPending
import Http1Engine.Effect.Http1.RetryEncoderSafe
import Http1Engine.Effect.Http1.RetryQueuePublic
import Http1Engine.Effect.Overrun.Limits

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok bind_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

/-- A rule within one public call may refresh the idle clock at the
current instant. Only a request may introduce a new Continue alarm. -/
structure Origin (B : Type) where
  config : Config
  clock : U64
  last : U64
  writer : Write
  request : Bool
  cursor : Nat → ReadActivity → Prop := fun _ _ => True
  carried : Option fictionet_codec.parse.Span → Prop := fun _ => True
  /-- What is known of the octets that wait to be read. -/
  octets : fictionet_core.byte_stream.octets.Octets B → Prop := fun _ => True
  /-- Whether the write side and the encoder agree after each rule. While a
  command runs they may differ. -/
  agreed : Bool := false

/-- A whole reader iteration may change both the input position and
the carried span. Between reads we can track them independently. -/
def Origin.reading {B : Type} (o : Origin B) : Origin B :=
  { o with cursor := fun _ _ => True, carried := fun _ => True }

variable {B : Type} {origin : Origin B} {H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/- The last chunk can consult the saved head. On the client, finishing
   can also mark the current request as sent in the pending ring. -/
def ReaderSafe (d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) (live handed : Bool) : Prop :=
  DecoderPath d ∧ (live = true → handed = false)

/-- The encoder keeps the limits of the configuration. -/
def EncoderReady (s : Engine) : Prop :=
  EncoderSafe s.encoder ∧ s.encoder.limits = s.config.decoder.limits

def WriterSafe (s : Engine) : Prop :=
  PendingFits s.rules ∧ EncoderReady s ∧ Offers HEAD s.exchanges ∧
    ReaderSafe s.decoder s.connection.live s.handed

/-- Between messages the encoder is idle, and it counts the octets of a
body with a length as the write side does. -/
def Agrees (s : Engine) : Prop :=
  (s.write = .Ready → s.encoder.state = .Idle) ∧
  ∀ body left, s.write = .Body body → body.left = some left → s.encoder.state = .Length left

def Outgoing (origin : Origin B) (s : Engine) : Prop :=
  (∀ body due, s.write = .Body body → body.waiting = some due →
    origin.request = true ∨ origin.writer = .Body body) ∧
  (origin.agreed = true → s.overrun = false → Agrees s)

def Incoming (origin : Origin B) (s : Engine) : Prop :=
  origin.cursor (Http1EngineReturns.segmentLeft s.segment) s.reading ∧ origin.carried s.carry ∧
  ∀ held, s.segment = some held → origin.octets held.bytes

def Tracks (origin : Origin B) (s : Engine) : Prop :=
  s.config = origin.config ∧ s.now = origin.clock ∧
  (s.last_activity = origin.last ∨ s.last_activity = origin.clock) ∧ Outgoing origin s

def Observed (origin : Origin B) (s : Engine) : Prop :=
  WriterSafe s ∧ Tracks origin s ∧ Incoming origin s

theorem Observed.decoder {d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES} (h : Observed origin s) (ready : DecoderPath d) :
    Observed origin { s with decoder := d } := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem Observed.table {table : fictionet_core.table.Table U64 (Exchange H) PENDING} (h : Observed origin s) (offers : Offers HEAD table) :
    Observed origin { s with exchanges := table } := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem Observed.encoder {e : fictionet_proto_http1.http1.encoder.Encoder K LINES}
    (busy : origin.agreed = false) (h : Observed origin s) (safe : EncoderSafe e)
    (limits : e.limits = s.encoder.limits) : Observed origin { s with encoder := e } := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

/-- For the steps of a command, the claim about the encoder is laid down … -/
theorem Observed.busy (h : Observed origin s) : Observed { origin with agreed := false } s := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

/-- … and taken up again after the last one. -/
theorem Observed.settled (h : Observed { origin with agreed := false } s)
    (agrees : s.overrun = false → Agrees s) : Observed origin s := by
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem WriterSafe.pending (h : WriterSafe s) : s.rules.pending.val ≤ PENDING.val := h.1.2.1

theorem WriterSafe.encoderSafe (h : WriterSafe s) : EncoderSafe s.encoder := h.2.1.1

theorem Observed.ready (h : Observed origin s) : DecoderPath s.decoder :=
  by grind only [Observed, WriterSafe, ReaderSafe]

theorem Observed.offers (h : Observed origin s) : Offers HEAD s.exchanges :=
  by grind only [Observed, WriterSafe, ReaderSafe]

namespace WriterSafe

theorem send {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    Observed origin s → Observed origin next := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem emit {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Observed origin s → Observed origin next := by
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

theorem abandon (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (abandon_response_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@emit B origin)]

theorem half (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (half_close_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@send B origin), PendingFits, ok.injEq, Http1EngineRules.rules_half_close_eq]

theorem active (run : rules.Http1.active aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  rw [active_eq, ok.injEq] at run
  subst next
  grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady]

private theorem cancelLoop :
    ∀ (s : Engine) (left : Usize), Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
      (fun next => Observed origin s → Observed origin next) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (fun next => Observed origin s → Observed origin next))
  · exact Ok.admissible2 (fun s _ next => Observed origin s → Observed origin next)
  · intro f ih s left next run held
    dsimp only at run
    split at run
    · refine (bind_eq_ok.mp run).elim fun pair step => ?_
      obtain ⟨_, following⟩ := step
      obtain ⟨item, q⟩ := pair
      obtain ⟨mid, moved, following⟩ := bind_eq_ok.mp following
      obtain ⟨remaining, _, later⟩ := bind_eq_ok.mp following
      apply ih mid remaining next later
      rcases item with _ | (_ | _ | _) <;> grind only [ok.injEq, Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@send B origin)]
    · obtain rfl := ok_eq_ok.mp run
      exact held

theorem cancel (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (cancel_requests_iff aR aM cB hH kK cC _ _).mp run with
  | popped mid loop _ _ _ _ eq | kept mid loop _ eq =>
    subst next
    have := cancelLoop (origin := origin) aR aM cB hH kK cC _ _ mid loop
    exact this

private theorem clearPending (run : rules.Http1.clear_pending aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  have loop : ∀ (s : Engine) (row : Usize), Ok (rules.Http1.clear_pending_loop s row)
      (fun next => Observed origin s → Observed origin next) := by
    apply rules.Http1.clear_pending_loop.fixpoint_induct
      (motive := fun f => ∀ s row, Ok (f s row) (fun next => Observed origin s → Observed origin next))
    · exact Ok.admissible2 (fun s _ next => Observed origin s → Observed origin next)
    · intro f ih s row next step held
      dsimp only at step
      split at step
      · obtain ⟨p, removed, step⟩ := bind_eq_ok.mp step
        obtain ⟨_, _, step⟩ := bind_eq_ok.mp step
        exact ih _ _ _ step (held.table
          (Offers.remove (result := p.1) (t' := p.2) removed held.offers))
      · obtain rfl := ok_eq_ok.mp step
        exact held
  rw [clear_pending_eq] at run
  exact loop _ _ _ run

theorem close (run : rules.Http1.close aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (close_iff aR aM cB hH kK cC _ _).mp run <;> rename_i tail
  all_goals
    have kept := clearPending (origin := origin) aR aM cB hH kK cC tail.hclear
    have closed := tail.hr
    have sent := tail.hsend
    have emitted := tail.hemit
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@cancel B origin), → (@emit B origin), → (@send B origin),
      Http1EngineRules.rules_close_eq, ok.injEq, PendingFits]

theorem closure {waited}
    (run : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) :
    Observed origin s → Observed origin next := by
  cases (finish_closure_iff aR aM cB hH kK cC _ _).mp run <;> grind only [→ close]

theorem stop (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨t⟩ := stop_effect aR aM cB hH kK cC s next run
  exact fun h => closure aR aM cB hH kK cC t.finish_closure
    (half aR aM cB hH kK cC t.half_close (abandon aR aM cB hH kK cC t.abandon h))

theorem application {done}
    (run : rules.Http1.application_close aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin s → Observed origin next := by
  rcases application_close_effect aR aM cB hH kK cC s next done run with ⟨_, rfl⟩ | ⟨_, stopped⟩
  · exact id
  · exact stop aR aM cB hH kK cC stopped

theorem finishServer (run : rules.Http1.finish_server aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  obtain ⟨_, closed, finished⟩ := finish_server_effect aR aM cB hH kK cC s next run
  exact fun h => closure aR aM cB hH kK cC finished (half aR aM cB hH kK cC closed h)

theorem stopBody (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) :
    Observed origin s → Observed origin next := by
  cases (stop_body_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@cancel B origin), → (@send B origin), → (@emit B origin)]

theorem transport (run : rules.Http1.transport_failed aR aM cB hH kK cC s = ok next) :
    Observed origin.reading s → Observed origin.reading next := by
  obtain ⟨t⟩ := (transport_failed_iff aR aM cB hH kK cC _ _).mp run
  intro h
  have := abandon aR aM cB hH kK cC t.hab h
  exact close aR aM cB hH kK cC t.hcl this

theorem handOver {hand} (run : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next) :
    Observed origin s → Observed origin next := by
  cases (hand_over_iff aR aM cB hH kK cC _ _ _).mp run <;> rename_i tail <;> cases tail <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@emit B origin), Http1EngineRules.rules_end_requests_eq, ok.injEq, PendingFits]

theorem finishSending {w} (busy : origin.agreed = false)
    (run : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) :
    Observed origin s → Observed origin next := by
  cases (finish_sending_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@active B origin), → (@half B origin), → (@closure B origin), → (@handOver B origin), → PendingFits.requestSent, ok.injEq]

theorem closeEnd {done}
    (run : rules.Http1.send_close_delimited_end aR aM cB hH kK cC s = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (send_close_delimited_end_iff aR aM cB hH kK cC _ _).mp run <;>
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@half B origin), → (@closure B origin)]

/-- A failed trailer write can leave an unfinished encoder until
the command handler cancels the pending write. -/
def AfterDispatch (origin : Origin B) (s next : Engine) (done : Bool) : Prop :=
  Observed origin next ∨
    (done = false ∧ next = { s with encoder := next.encoder } ∧
      EncoderSafe next.encoder true ∧ next.encoder.limits = s.encoder.limits)

theorem sendEnd {trailers done} (busy : origin.agreed = false)
    (run : rules.Http1.send_end aR aM cB hH kK cC s trailers = ok (done, next)) :
    Observed origin s → AfterDispatch origin s next done := by
  cases (send_end_iff aR aM cB hH kK cC _ _ _).mp run
  case run tail =>
    cases tail <;> grind only [AfterDispatch, Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → (@send B origin), → (@finishSending B origin), → last_safe, → last_limits,
      → fields_safe, → fields_limits, → finish_safe, → finish_limits, → finished_safe]
  all_goals grind only [AfterDispatch]

theorem sent {bytes length before} (busy : origin.agreed = false)
    (t : SendDataSent aR aM cB hH kK cC s next bytes length before)
    (h : Observed origin s) : Observed origin next := by
  have first : Observed origin t.s1 := by
    have encoded := h.encoder busy (content_safe kK h.1.encoderSafe t.hcont) (content_limits kK t.hcont)
    have pref := t.hs1
    split at pref
    · obtain ⟨_, _, sent⟩ := bind_eq_ok.mp pref
      exact send aR aM cB hH kK cC sent encoded
    · rwa [← ok_eq_ok.mp pref]
  have second := send aR aM cB hH kK cC t.hs2 first
  have encoded := second.encoder busy (content_end_safe kK second.1.encoderSafe t.hce)
    (content_end_limits kK t.hce)
  apply active aR aM cB hH kK cC t.hact
  have suffix := t.hs3
  unfold sendDataSuffix at suffix
  split at suffix
  · split at suffix
    · obtain ⟨_, _, sent⟩ := bind_eq_ok.mp suffix
      exact send aR aM cB hH kK cC sent encoded
    · rwa [← ok_eq_ok.mp suffix]
  · rwa [← ok_eq_ok.mp suffix]

theorem sendData {bytes done} (busy : origin.agreed = false)
    (run : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done, next)) :
    Observed origin s → Observed origin next := by
  cases (send_data_iff aR aM cB hH kK cC _ _ _).mp run
  case noneSent t _ | someKeep t _ | someFinish t _ _ _ _ _ =>
    have := sent (origin := origin) aR aM cB hH kK cC busy t
    grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → finish_safe, → finish_limits, → (@finishSending B origin)]
  all_goals grind only [Observed, WriterSafe, ReaderSafe, Tracks, Agrees, Outgoing, Incoming, EncoderReady, → content_safe, → content_limits]

end WriterSafe
end Http1EnginePorts
