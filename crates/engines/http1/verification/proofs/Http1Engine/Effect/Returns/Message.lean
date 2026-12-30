import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ReadEvent
import Http1Engine.Effect.Returns.Receive

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts Http1EngineRules

private theorem ReadSpace.started (space : ReadSpace s)
    (d : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES) :
    ReadSpace { s with decoder := d, reading := { s.reading with started := true } } where
  queues := space.queues
  fit := space.fit
  free := space.free
  request := space.request
  body := space.body

theorem message_returns {did} (ops : Supplied aR aM cB hH kK cC)
    (path : Underway aR aM cB hH kK cC s did) (live : s.connection.live = true)
    (free : s.parked.val < Usize.max) :
    Returns (rules.Http1.read_message aR aM cB hH kK cC s) := by
  cases input : s.segment with
  | none =>
    obtain ⟨_, run⟩ := end_of_stream_returns aR aM cB hH kK cC path live free ops.read
    exact ⟨_, (read_message_iff ..).mpr (.eos input run)⟩
  | some piece =>
    let len := OctetsProofs.length piece.bytes
    have size := OctetsProofs.len_spec aR piece.bytes
    by_cases guard : ¬ piece.at ≥ len ∨ s.reading.again = true
    case neg =>
      obtain ⟨_, release⟩ := release_returns aR aM cB hH kK cC s false
      exact ⟨_, (read_message_iff ..).mpr (.release piece len input size
        (by grind only) (by grind only) release)⟩
    obtain ⟨request, body⟩ := Underway.counts aR aM cB hH kK cC path live
    have space : ReadSpace s := {
      queues := path.safe.left, fit := path.safe.right.left.left
      free := free, request := request, body := body }
    have side := path.invariant.decoder_side
    cases started : s.reading.started
    case true =>
      refine read_current aR aM cB hH kK cC ops space path.decoder side input ?_
      intro last bytes rest st d cursor again post
      exact .stepped piece len input size guard started last bytes rest st d cursor again post rfl
    cases server : s.server
    case true =>
      obtain ⟨first, run, ready⟩ := path.request_reader
      have role := (decoder_request_meta _ _ run).1.server.trans side
      refine read_current aR aM cB hH kK cC ops (space.started first) ready role input ?_
      intro last bytes rest st d cursor again post
      exact .startedServer piece len input size guard started server first run
        last bytes rest st d cursor again post rfl
    obtain ⟨row, oldest⟩ := Http1Timeout.oldest_returns s
    cases row with
    | none =>
      obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC space.queues
      exact ⟨_, (read_message_iff ..).mpr (.extra piece len _ input size guard started server oldest
        ((extra_eq aR aM cB hH kK cC s).trans close) rfl)⟩
    | some info =>
      obtain ⟨first, run, ready⟩ := Underway.response_reader aR aM cB hH kK cC path info.asked
      have role := (decoder_response_meta _ _ _ run).1.server.trans side
      refine read_current aR aM cB hH kK cC ops (space.started first) ready role input ?_
      intro last bytes rest st d cursor again post
      exact .startedClient piece len input size guard started server info oldest first run
        last bytes rest st d cursor again post rfl

end Http1EngineReturns
