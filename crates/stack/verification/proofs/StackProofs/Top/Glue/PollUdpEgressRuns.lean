import StackProofs.Top.Glue.PollUdpColdWildcardState

/-! # The ordinary run after a packet was sent, refused, put off or reported -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The run left when only `tagged'` is still queued. -/
abbrev coldWildcardRunWith (q : Udp.Host.RunWithResolution)
    (tagged' : List (Usize × Udp.Host.PendingSend)) (sent' : Nat)
    (errs' : List StackBoundary.SendRefusal) : Udp.Host.RunWithResolution :=
  { udp := { q.udp with
      host := { q.udp.host with sent := sent' }
      sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
      errors := errs' }
    pending := tagged'.map Prod.snd }

/-- What the host says of its sources when `packet` is sent. -/
abbrev udpSendFactsAt (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend) :
    Udp.Host.SendFacts :=
  sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap packet.request

/-- `packet` waiting for the lookup `hop`. -/
abbrev udpPacketWaiting (packet : Udp.Host.PendingSend) (hop : U128) : Udp.Host.PendingSend :=
  { packet with resolution := .waiting hop.val }

/-- The run after one ordinary send left: `tagged'` is still queued. -/
abbrev udpRunSent (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [], live := q.live }

/-- IP is asked for `sent`, the ordinary send `packet`, and refuses it with `why`. -/
abbrev udpRefusedEvents (c₀ : Cfg) (q : RunWithConfig) (packet : Udp.Host.PendingSend)
    (src : Udp.Host.Address) (sent : Udp.Host.IpSend)
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent,
    .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why)))))]

/-- The run after that: `tagged'` is still queued, and the refusal is owed. -/
abbrev udpRunRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend))
    (why : fictionet_interface_datagrams.SendRefusal) : RunWithConfig :=
  { res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [ipSendRefusalOf why], live := q.live }

/-- The ordinary run starts to wait for the lookup `hop`. -/
abbrev udpWaitingEvent (hop : U128) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.waiting hop.val))))

/-- The run with the packets `tagged'` queued, one of them now waiting. -/
abbrev udpRunWaiting (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) : RunWithConfig :=
  { res := { q.res with pending := tagged'.map Prod.snd }, live := q.live }

/-- The ordinary run hands `reason` up to the application. -/
def coldWildcardDeliverEvent (reason : StackBoundary.SendRefusal) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary (.deliverError reason))))

/-- The ordinary run puts a failed lookup's report in the report slot. -/
def coldWildcardRefillEvent : RetainedUdpEvent :=
  .configured (.pull (.base .refill))

/-- The run after its one owed report is handed up. -/
def coldWildcardDelivered (q : RunWithConfig) : RunWithConfig :=
  { q with res := { q.res with udp := { q.res.udp with
      host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } } }

/-- The run after a packet whose lookup failed leaves its queue. `tagged'` are
the packets still queued. -/
def coldWildcardLookupRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) :
    RunWithConfig :=
  { q with res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [.addressUnreachable6] }

/-- The notice that the IPv6 lookup `token` failed, as an event of the ordinary run. -/
abbrev retainedFailedV6 (token : U128) : RetainedUdpEvent :=
  .configured (.pull (.base (.notice (.failed token.val))))

/-- A queued ordinary packet after that notice. -/
abbrev pendingAfterFailedV6 (token : U128) (entry : Usize × Udp.Host.PendingSend) :
    Usize × Udp.Host.PendingSend :=
  (entry.1, { entry.2 with resolution := entry.2.resolution.recordFailure token.val })

end StackGlue.Poll
