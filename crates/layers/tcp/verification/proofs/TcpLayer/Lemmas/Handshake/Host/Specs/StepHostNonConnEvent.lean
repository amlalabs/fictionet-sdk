import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Host.Specs.StepHostNonConnEventWith
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostSpecs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- `step_host_non_conn_event_with` at the relation's own witness. -/
theorem step_host_non_conn_event {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (he : HostEv Msg)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta →
      ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnc : ∀ nm x, he ≠ .conn nm x)
    (hnorep : noDeferredReply he = true)
    (htime : he.time = some ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now))
    (hevok : ∀ post cs,
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l ++ post) cs (tcpCookieTags cookieKey) →
      EvOk (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsSAtOpen cs (toHostLog l) he true
        ((tcpCookieTags cookieKey).map fun tag => ⟨tag, (tcpNamedConfigOf config.receive_bytes deviceMtu key).host.mmsR,
            tcpEndpointConfig.diffserv⟩))
    (hport_in_use : ∀ t aw la, he = .refused t aw la .portInUse →
      ∀ post cs,
        HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l ++ post) cs (tcpCookieTags cookieKey) →
        let pre := toHostLog l
        ∃ nm ∈ HostForm.names pre, ∃ c evs,
          current (cs nm) (HostForm.subLog nm pre).length = some (c, evs) ∧
          ended (proj (entries evs)) = false ∧
          phase c.agreed (proj (entries evs)) ≠ .synSent ∧
          phase c.agreed (proj (entries evs)) ≠ .synReceived ∧
          ((phase c.agreed (proj (entries evs)) = .start ∧ listens evs = true ∧
              ∃ aw', HostForm.awaitsAt nm pre = some aw' ∧ aw'.port = aw.port) ∨
           (phase c.agreed (proj (entries evs)) ≠ .start ∧ c.pair.localSocket.port = aw.port)))
    (hbelow : (CallsEv.host he).below = tookBelow tcpReading h xs)
    (habove : (CallsEv.host he).above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) (CallsEv.host he).up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) (CallsEv.host he).down) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := eff } (l ++ [.host he]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [.host he] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l [.host he]
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  obtain ⟨rel, at_, on, -⟩ := step_host_non_conn_event_with now eff he hRel heff hhost_le hnc hnorep
    htime hevok hport_in_use hbelow habove hup hdown hreads hrows hnb hdue
  exact ⟨rel, at_, on⟩

end TcpLayerTopHandshakeHostSpecs
