import UdpLayer.Top.Form.Configured
import UdpLayer.Top.Form.CommittedSource

/-! # UDP's form over settings that change while sends wait

`retainedUdpForm` is `udpConfiguredForm` with `.refresh`, `.retainedSend` and `.retainedRefuse`: a
send that waits is judged at the source reported for it (`RetainedSendAllowed`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- Additive retained-source UDP events extending `UdpConfiguredEvent` without
modifying `RfcFormUdp` or `udpConfiguredForm`:
- `configured`: any existing `UdpConfiguredEvent`,
- `refresh`: source-refresh update to live configuration `live` preserving
  queued requests, selected sources, payloads, and FIFO positions without
  requiring `QueueSourcesCompatible`, empty queues, or unchanged defaults,
- `retainedSend`: dequeuing and sending a queued datagram under
  `RetainedSendAllowed` from its committed historical source,
- `retainedRefuse`: dequeuing and refusing a queued datagram under
  `RetainedSendAllowed` (including `SourceNotLocal` for withdrawn implicit
  sends and `DoesNotFit` for true size failure). -/
inductive RetainedUdpEvent where
  | configured (event : UdpConfiguredEvent)
  | refresh (live : UdpLiveCfg)
  | retainedSend (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
      (src : Udp.Host.Address) (out : Udp.Host.IpSend)
  | retainedRefuse (fNow : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
      (rep : Option Udp.Host.Address) (ended : Bool) (reason : Udp.Host.SendRefusal)

/-- How many rows the events of a run made. -/
def rowsMade (run : List RetainedUdpEvent) : Nat := run.countP fun | .configured .grow => true | _ => false

/-- One step of `RetainedUdpEvent` over `RunWithConfig`. -/
def RetainedUdpEvent.step (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (before : RunWithConfig)
    (ev : RetainedUdpEvent) (after : RunWithConfig) : Prop :=
  match ev with
  | .configured e => UdpConfiguredEvent.step facts₀ c₀ before e after
  | .refresh lv => lv.slotCount = (cfgWithLive c₀ before.live).slotCount ∧ after = { before with live := some lv }
  | .retainedSend fNow req src out =>
      after.live = before.live ∧
      before.res.agrees ∧ after.res.agrees ∧
      fNow = (effectiveConfigFacts facts₀ c₀ before.live).sendFacts
        before.res.udp.host.ports before.res.udp.host.bootstrap req ∧
      ∃ earlier packet later,
        before.res.pending = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, some src) ∧
        packet.ended = false ∧
        packet.resolution.isFailed = false ∧
        RetainedSendAllowed fNow packet.taken (.sent out (some src)) ∧
        after.res.pending = earlier ++ later ∧
        after.res.udp =
          { before.res.udp with
            host := { before.res.udp.host with sent := before.res.udp.host.sent + 1 }
            sending := (earlier ++ later).map Udp.Host.PendingSend.taken }
  | .retainedRefuse fNow req rep ended reason =>
      after.live = before.live ∧
      before.res.agrees ∧ after.res.agrees ∧
      fNow = (effectiveConfigFacts facts₀ c₀ before.live).sendFacts
        before.res.udp.host.ports before.res.udp.host.bootstrap req ∧
      ∃ earlier packet later,
        before.res.pending = earlier ++ packet :: later ∧
        packet.requestAndSource = (req, rep) ∧
        packet.ended = ended ∧
        packet.resolution.isFailed = false ∧
        RetainedSendAllowed fNow packet.taken (.refused reason) ∧
        after.res.pending = earlier ++ later ∧
        after.res.udp =
          { before.res.udp with
            sending := (earlier ++ later).map Udp.Host.PendingSend.taken }

/-- Lower-boundary inputs consumed by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.below (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
  | .configured e => (udpConfiguredForm facts₀ c₀).below e
  | .refresh _ | .retainedSend .. | .retainedRefuse .. => []

/-- Upper-boundary calls consumed by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.above (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum Udp.Host.Call Unit)
  | .configured e => (udpConfiguredForm facts₀ c₀).above e
  | .refresh _ | .retainedSend .. | .retainedRefuse .. => []

/-- Upper-boundary results emitted by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.up (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List (Sum (Udp.Host.Up Msg) Bool)
  | .configured e => (udpConfiguredForm facts₀ c₀).up e
  | .refresh _ | .retainedSend .. => []
  | .retainedRefuse _ _ _ _ r => [.inl (.result (.send (.refused r)))]

/-- Lower-boundary IP sends emitted by a `RetainedUdpEvent`. -/
def RetainedUdpEvent.down (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    RetainedUdpEvent → List Udp.Host.ToIp
  | .configured e => (udpConfiguredForm facts₀ c₀).down e
  | .refresh _ | .retainedRefuse .. => []
  | .retainedSend _ _ _ out => [.send out]

/-- Additive retained-source UDP `Rfc` with identical boundary types and
`udpPullReading` as `udpConfiguredForm`. -/
def retainedUdpForm (facts₀ : Udp.Host.Facts) (c₀ : Cfg) :
    Rfc RetainedUdpEvent (Sum (Udp.Host.FromIp Msg) Udp.Host.ResolutionInput)
      (Sum (Udp.Host.Up Msg) Bool) (Sum Udp.Host.Call Unit) Udp.Host.ToIp :=
  Rfc.ofSteps (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
    (fun q => q.res.pending = [] ∧ q.res.udp.errors = [])
    (RetainedUdpEvent.below facts₀ c₀) (RetainedUdpEvent.above facts₀ c₀)
    (RetainedUdpEvent.up facts₀ c₀) (RetainedUdpEvent.down facts₀ c₀)
    (fun _ => none)

end UdpLayerTop
