import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Send.Message

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpAddress (num)

namespace DhcpEngineClient

variable {B E M O Q V W S : Type}

/-- Result of `Client.fire` on an expired lease: transitions to `Init`, clears
lease state, emits `Notice.StopAddress`, preserves `ClientRefines`, and
witnesses `Dhcp.ClientStep.expire`. -/
structure FireExpireResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (xs : List (Output B)) (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  outputs : fictionet_core.queue.Ring (Output B) Q
  next_at : U64
  state' : Dhcp.ClientState
  result : Client.fire asRef cloneB inst EInst c entropy = ok (true, client')
  refines : ClientRefines inst client' state'
  now : client'.now = c.now
  phase : client'.phase = Phase.Init
  lease : client'.lease = none
  candidate : client'.candidate = none
  chosen : client'.chosen = none
  next_at_eq : client'.next_at = some next_at
  delay_lo : c.now.val + 1000 ≤ next_at.val
  delay_hi : next_at.val ≤ c.now.val + 10000
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Notice (.StopAddress l.configuration.address)])
  timer_none : Client.timer asRef cloneB inst client' = ok none
  step : Dhcp.ClientStep s (.expire c.now.val) state' []

/-- Result of `Client.advance` on an expiring lease: fires `Expire`, drops the
lease, emits `Notice.StopAddress`, preserves `ClientRefines`, and witnesses
`Dhcp.ClientStep.expire`. -/
structure TickExpireResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E) (elapsed : U64)
    (l : Lease B) (xs : List (Output B)) (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  outputs : fictionet_core.queue.Ring (Output B) Q
  state' : Dhcp.ClientState
  result : Client.advance asRef cloneB inst EInst c entropy elapsed = ok (true, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Init
  lease : client'.lease = none
  now : client'.now.val = c.now.val + elapsed.val
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Notice (.StopAddress l.configuration.address)])
  step : Dhcp.ClientStep s (.expire client'.now.val) state' []

/-- Result of `Client.begin_renewal` (for T1 renewal or T2 rebinding): moves to
`Renewing`/`Rebinding`, emits the renewal request, and records its fields. -/
structure BeginRenewalResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E) (rebinding : Bool)
    (l : Lease B) (xs : List (Output B)) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  xid : U32
  msg_client : Client B M O Q V W S
  result : Client.begin_renewal asRef cloneB inst EInst c entropy rebinding = ok client'
  phase : client'.phase = (if rebinding then Phase.Rebinding else Phase.Renewing)
  config : client'.config = c.config
  values : client'.values = c.values
  xid_eq : client'.xid = xid
  request_at : client'.request_at = c.now
  lease : client'.lease = some l
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Send send])
  msg_config : msg_client.config = c.config
  msg_values : msg_client.values = c.values
  msg_xid : msg_client.xid = xid
  message : Client.message asRef cloneB inst msg_client
    (if rebinding then Kind.Rebind l.configuration.address
     else Kind.Renew l.configuration.address l.server) = ok send
  send_xid : send.xid = xid
  send_kind : send.kind = SendType.Request
  send_ciaddr : send.ciaddr = l.configuration.address
  send_server_id : send.server_id = none
  send_requested_ip : send.requested_ip = none
  send_destination : send.destination = (if rebinding then DhcpAddress.broadcast else l.server)
  send_source : send.source = l.configuration.address

/-- Result of `Client.fire` in `Bound` at T1: transitions to `Renewing`,
unicasts a renewal request, preserves `ClientRefines`, and satisfies the RFC
step, timer, send, and destination predicates. -/
structure FireRenewResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (xs : List (Output B)) (vals : Slice U8) (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  state' : Dhcp.ClientState
  result : Client.fire asRef cloneB inst EInst c entropy = ok (true, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Renewing
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Send send])
  send_destination : send.destination = l.server
  send_ciaddr : send.ciaddr = l.configuration.address
  step : Dhcp.ClientStep s (.timeT1 c.now.val) state'
    [(.requestRenewing (leaseOf l).addr (leaseOf l).server,
      DhcpEngineSend.sendToMessage c.config vals.val send)]
  timers_must : Dhcp.ClientTimersMust s (.timeT1 c.now.val) state'
  send_must : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
    (.requestRenewing (leaseOf l).addr (leaseOf l).server)
    (DhcpEngineSend.sendToMessage c.config vals.val send)
  dest_ok : Dhcp.ClientDestOk (.requestRenewing (leaseOf l).addr (leaseOf l).server)
    (c.config.known_server.map DhcpEngineSend.ipOf) (DhcpEngineSend.sendToDest send)

/-- Result of `Client.fire` in `Renewing` at T2: transitions to `Rebinding`,
broadcasts a rebind request, preserves `ClientRefines`, and satisfies the RFC
step, timer, send, and destination predicates. -/
structure FireRebindResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (xs : List (Output B)) (vals : Slice U8) (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  state' : Dhcp.ClientState
  result : Client.fire asRef cloneB inst EInst c entropy = ok (true, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Rebinding
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Send send])
  send_destination : send.destination = DhcpAddress.broadcast
  send_ciaddr : send.ciaddr = l.configuration.address
  step : Dhcp.ClientStep s (.timeT2 c.now.val) state'
    [(.requestRebinding (leaseOf l).addr,
      DhcpEngineSend.sendToMessage c.config vals.val send)]
  timers_must : Dhcp.ClientTimersMust s (.timeT2 c.now.val) state'
  send_must : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
    (.requestRebinding (leaseOf l).addr)
    (DhcpEngineSend.sendToMessage c.config vals.val send)
  dest_ok : Dhcp.ClientDestOk (.requestRebinding (leaseOf l).addr)
    (c.config.known_server.map DhcpEngineSend.ipOf) (DhcpEngineSend.sendToDest send)

/-- Result of `Client.input` on a matching `DHCPNAK`: restarts in `Init`,
clears lease state, records `reboot_rejected` when rebooting, preserves
`ClientRefines`, and witnesses `Dhcp.ClientStep.nak`. -/
structure InputNakResult
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (message : Received B) (sl : Slice U8) (s : Dhcp.ClientState) where
  decoded : Dhcp.Reading
  client' : Client B M O Q V W S
  next_at : U64
  state' : Dhcp.ClientState
  decode_ok : Dhcp.decode (ofBytes sl.val) = .ok decoded
  result : Client.input asRef cloneB inst EInst c entropy message = ok client'
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Init
  lease : client'.lease = none
  chosen : client'.chosen = none
  remembered : client'.remembered = none
  next_at_eq : client'.next_at = some next_at
  delay_lo : c.now.val + 1000 ≤ next_at.val
  timer_none : Client.timer asRef cloneB inst client' = ok none
  reboot_rejected : c.phase = Phase.Rebooting → client'.reboot_rejected = true
  step : Dhcp.ClientStep s (.recv decoded.msg false c.now.val) state' []

/-- Result of `Client.checked_address` with `ProbeResult.Clear`: binds the candidate
lease, queues `Initialized` and `AnnounceAddress`, preserves `ClientRefines`,
and witnesses `Dhcp.ClientStep.ackBound` and `Dhcp.ClientAnnounceShould`. -/
structure ProbeClearResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (s : Dhcp.ClientState) (ack : Dhcp.Message) where
  client' : Client B M O Q V W S
  outputs : fictionet_core.queue.Ring (Output B) Q
  state' : Dhcp.ClientState
  result : Client.checked_address asRef cloneB inst EInst c entropy cand.configuration.address
    ProbeResult.Clear = ok (Answer.Consumed, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Bound
  lease : client'.lease = some cand
  candidate : client'.candidate = none
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Notice (.Initialized cand.configuration),
      .AnnounceAddress cand.configuration.address]) ∨
    ∃ old, c.previous_address = some old ∧ old ≠ cand.configuration.address ∧
      Queued inst OUT outputs (xs ++ [.Notice (.Initialized cand.configuration),
        .AnnounceAddress cand.configuration.address,
        .Notice (.AddressChanged old cand.configuration.address)])
  step : Dhcp.ClientStep s (.recv ack false c.now.val) state' []
  announce_should : Dhcp.ClientAnnounceShould
    (fun a => a = ofU32 (num cand.configuration.address)) s
    (.recv ack false c.now.val) state'

/-- Result of `Client.checked_address` with `ProbeResult.InUse`: sends `DHCPDECLINE`,
restarts in `Init` after at least 10 s, preserves `ClientRefines`, and
satisfies `ackDecline`, `ClientSendMust`, and `ClientDestOk`. -/
structure ProbeInUseResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (cand : Lease B) (xs : List (Output B)) (vals : Slice U8) (w : U32)
    (s : Dhcp.ClientState) (ack : Dhcp.Message) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  next_at : U64
  state' : Dhcp.ClientState
  result : Client.checked_address asRef cloneB inst EInst c entropy cand.configuration.address
    ProbeResult.InUse = ok (Answer.Consumed, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Init
  lease : client'.lease = none
  candidate : client'.candidate = none
  next_at_eq : client'.next_at = some next_at
  decline_restart : Dhcp.DeclineRestartShould c.now.val next_at.val
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Send send])
  send_kind : send.kind = SendType.Decline
  send_requested_ip : send.requested_ip = some cand.configuration.address
  send_server_id : send.server_id = some cand.server
  step : Dhcp.ClientStep s (.recv ack true c.now.val) state'
    [(.decline ack.yiaddr (ofU32 (num cand.server)),
      DhcpEngineSend.sendToMessage c.config vals.val send)]
  send_must : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
    (.decline ack.yiaddr (ofU32 (num cand.server)))
    (DhcpEngineSend.sendToMessage c.config vals.val send)
  dest_ok : Dhcp.ClientDestOk (.decline ack.yiaddr (ofU32 (num cand.server)))
    (c.config.known_server.map DhcpEngineSend.ipOf) (DhcpEngineSend.sendToDest send)
  xid_rule : send.xid = w ∨
    (c.config.sequential_identifiers = true ∧
      ∃ prev, c.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)

/-- Result of `Client.instruct` with `Command.Release`: sends `DHCPRELEASE`,
drops the lease, emits `StopAddress`, preserves `ClientRefines`, and satisfies
`release`, `ClientSendMust`, and `ClientDestOk`. -/
structure CommandReleaseResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (xs : List (Output B)) (vals : Slice U8) (w : U32)
    (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  state' : Dhcp.ClientState
  result : Client.instruct asRef cloneB inst EInst c entropy Command.Release =
    ok (Answer.Consumed, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Stopped
  lease : client'.lease = none
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs
    (xs ++ [.Send send, .Notice (.StopAddress l.configuration.address)])
  send_kind : send.kind = SendType.Release
  send_ciaddr : send.ciaddr = l.configuration.address
  send_server_id : send.server_id = some l.server
  send_destination : send.destination = l.server
  step : Dhcp.ClientStep s (.release c.now.val) state'
    [(.release (leaseOf l).addr (leaseOf l).server,
      DhcpEngineSend.sendToMessage c.config vals.val send)]
  send_must : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
    (.release (leaseOf l).addr (leaseOf l).server)
    (DhcpEngineSend.sendToMessage c.config vals.val send)
  dest_ok : Dhcp.ClientDestOk (.release (leaseOf l).addr (leaseOf l).server)
    (c.config.known_server.map DhcpEngineSend.ipOf) (DhcpEngineSend.sendToDest send)
  xid_rule : send.xid = w ∨
    (c.config.sequential_identifiers = true ∧
      ∃ prev, c.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)

/-- Result of `Client.instruct` with `Command.Inform`: moves to `Informing`,
sends `DHCPINFORM`, schedules retry, preserves `ClientRefines`, and satisfies
`inform`, `ClientSendMust`, and `ClientDestOk`. -/
structure CommandInformResult {OUT : Nat}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (EInst : Entropy E)
    (c : Client B M O Q V W S) (entropy : E)
    (addr : core.net.ip_addr.Ipv4Addr) (xs : List (Output B)) (vals : Slice U8)
    (s : Dhcp.ClientState) where
  client' : Client B M O Q V W S
  send : Send
  outputs : fictionet_core.queue.Ring (Output B) Q
  next_at : U64
  state' : Dhcp.ClientState
  result : Client.instruct asRef cloneB inst EInst c entropy (Command.Inform addr) =
    ok (Answer.Consumed, client')
  refines : ClientRefines inst client' state'
  phase : client'.phase = Phase.Informing
  inform_address : client'.inform_address = some addr
  next_at_eq : client'.next_at = some next_at
  delay_lo : c.now.val + 3000 ≤ next_at.val
  outputs_eq : client'.outputs = outputs
  queue_holds : Queued inst OUT outputs (xs ++ [.Send send])
  send_kind : send.kind = SendType.Inform
  send_ciaddr : send.ciaddr = addr
  send_source : send.source = addr
  step : Dhcp.ClientStep s (.startInform (ofU32 (num addr)) c.now.val) state'
    [(.inform (ofU32 (num addr)),
      DhcpEngineSend.sendToMessage c.config vals.val send)]
  send_must : Dhcp.ClientSendMust (ofU8 c.config.htype) (ofBytes (DhcpEngineSend.hwOf c.config))
    (.inform (ofU32 (num addr)))
    (DhcpEngineSend.sendToMessage c.config vals.val send)
  dest_ok : Dhcp.ClientDestOk (.inform (ofU32 (num addr)))
    (c.config.known_server.map DhcpEngineSend.ipOf) (DhcpEngineSend.sendToDest send)

end DhcpEngineClient
