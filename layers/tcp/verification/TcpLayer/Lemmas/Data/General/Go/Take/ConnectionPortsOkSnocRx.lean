import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

variable {cookieKey : Option TcpCookieKey}

/-! # TcpLayerTopDataGeneralGo: the slice with the ports and the dispatch proved -/

/-! ## The slice with the ports and the dispatch proved -/

/-- The ports of a record's last log with one more arrival `x` whose ports
are the pair's (`hfits`): every segment of the log is for the pair
(`hostReads_entries_ports_localAddr`), so `ConnectionPortsOk` holds. -/
theorem connectionPortsOk_snoc_rx {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg} {x : Rx}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l)) (hmem : inc ∈ cs nm)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (noCookie : cookieKey = none := by first | rfl | assumption) :
    ConnectionPortsOk (inc.proto ++ [.received x]) := by
  subst noCookie
  try simp only [tcpCookieTags_none, tcpCodecs_none] at *
  have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hnm inc hmem
  obtain ⟨net', -, -, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  unfold ConnectionPortsOk; dsimp only
  have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
    intro q hq
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
    rcases List.mem_append.mp he with he | he
    · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
      cases en with
      | sent s n =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
      | received r m0 =>
        simp [Entry.event?] at hev; subst hev
        simp only [Option.some.injEq] at hfe
        have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        have hsh := htr0.1 (.wire w) hen
        cases w <;> simp at hsh hfe
      | user _ uc =>
        cases uc <;> simp [Entry.event?] at hev
        subst hev; simp at hfe
      | _ => simp [Entry.event?] at hev
    · simp only [List.mem_singleton] at he; subst he
      simp only [Option.some.injEq] at hfe
      rw [← hfe, hfits.1, hfits.2]
  intro a ha b hb; rw [hall a ha, hall b hb]

end TcpLayerTopDataGeneralGo
