import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.ReadFailure
import Http1Engine.Effect.Returns.ServerHead
import Http1Engine.Effect.Returns.ReceiveData
import Http1Engine.Effect.Returns.DecoderOffsets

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

open fictionet_proto_http1
open Http1EngineLengthBody (tailSlice)

/-- Facts available to the selected reader before dispatching any event. -/
structure ReadSpace (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  queues : RetryQueues s
  fit : PendingFits s.rules
  free : s.parked.val < Usize.max
  request : RequestRoom s
  body : BodyRoom s

private theorem content_returns (ops : Supplied aR aM cB hH kK cC)
    (space : ReadSpace s) (base : Usize) (span : fictionet_codec.parse.Span)
    (lo : base.val + span.start.val ≤ Usize.max) (hi : base.val + span.end.val ≤ Usize.max) :
    Returns (rules.Http1.decoded aR aM cB hH kK cC s (.Content span) base) := by
  by_cases body : ∃ rd, s.read = .Body rd
  · obtain ⟨rd, reading⟩ := body
    obtain ⟨start, left, _⟩ := Http1Bridge.usize_add_ok base span.start lo
    obtain ⟨last, right, _⟩ := Http1Bridge.usize_add_ok base span.end hi
    let c := { span with start := start, «end» := last }
    let input := { s with read := .Body rd, carry := some c }
    obtain ⟨⟨_, _⟩, received⟩ := receive_data_returns aR aM cB hH kK cC (s := input) ops
      space.queues space.fit rd
    exact ⟨_, (decoded_iff ..).mpr (.contentBody span rfl rd reading start last left right c rfl rfl _ received)⟩
  exact ⟨_, (decoded_iff ..).mpr (.contentOther span rfl (not_exists.mp body) rfl)⟩

theorem decoded_returns (ops : Supplied aR aM cB hH kK cC) (space : ReadSpace s)
    {d : http1.decoder.Decoder HEAD LINES} (path : DecoderPath d) (side : d.server = s.server)
    {st} (bytes : Slice U8) (base : Usize)
    (run : d.step (tailSlice bytes base) = ok (st, s.decoder))
    {ev} (event : st.event = some ev) :
    Returns (rules.Http1.decoded aR aM cB hH kK cC s ev base) := by
  have packed := (path.offer.step run).2
  obtain ⟨server, client⟩ := head_side run
  cases ev with
  | RequestHead =>
    have request := space.request (side.symm.trans (server (.inl event)))
    obtain ⟨_, result⟩ := server_head_returns aR aM cB hH kK cC (s := { s with head_at := base })
      space.queues space.fit space.free request (packed (.inl event)) ops.read
    exact ⟨_, (decoded_iff ..).mpr (.reqHead rfl result)⟩
  | RejectedHead err =>
    have request := space.request (side.symm.trans (server (.inr ⟨err, event⟩)))
    obtain ⟨_, call, _⟩ := reject_event_returns aR aM cB hH kK cC space.queues space.fit
      request (packed (.inr ⟨err, event⟩)) ops.read base err
    exact ⟨_, call⟩
  | ResponseHead =>
    obtain ⟨_, result⟩ := response_head_returns aR aM cB hH kK cC
      (s := { s with head_at := base, visible_fields := none }) ops space.queues
      (side.symm.trans (client event)) space.free
    exact ⟨_, (decoded_iff ..).mpr (.respHead rfl result)⟩
  | RejectedResponse framing =>
    obtain ⟨_, result⟩ := client_rejected_returns aR aM cB hH kK cC space.queues framing
    exact ⟨_, (decoded_iff ..).mpr (.rejResp framing rfl result)⟩
  | EndBody =>
    obtain ⟨_, call, _⟩ := end_body_returns aR aM cB hH kK cC space.queues space.fit space.free base
    exact ⟨_, call⟩
  | BrokenBody err => exact broken_returns aR aM cB hH kK cC space.queues space.body err base
  | Content span =>
    obtain ⟨lo, hi⟩ := (step_within path run).2 span event
    exact content_returns aR aM cB hH kK cC ops space base span
      (offset_fits bytes base lo) (offset_fits bytes base hi)

end Http1EngineReturns
