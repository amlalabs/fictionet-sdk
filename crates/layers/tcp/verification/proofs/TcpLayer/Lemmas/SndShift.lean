import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Snd.Wind.Shift in force on a synchronized row (`TcpLayerTopSndShift`)

RFC 7323 section 2.2: the window scale is fixed when the handshake settles. `snd_shift_now`
reads it from the log and the row's `RowReads.ShiftOff`, without asking that our SYN is
acknowledged; `snd_shift_takesText` applies it to a row that takes text (ESTABLISHED,
FIN-WAIT-1, FIN-WAIT-2), including the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left at
SND.UNA = ISS (RFC 9293 section 3.10.4).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopSndShift

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **Snd.Wind.Shift in force on a synchronized row** is the row's send
shift. The record's last log meets `ValidTraceUntimed` (`HostReads`) and has our
SYN and the peer's SYN in it, so the handshake was seen. Once any crossed
handshake has settled its options, `AgreedOk` fixes the shift
(`TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled`; RFC
7323 section 2.2). While crossed SYNs are unsettled the log is not established
(`agreed_sync`), our SYNs offered Window Scale (`crossing_offers`), so the shift
in force is the agreed one exactly when the peer's SYN offered it
(`agreed_scaling_sync`), and zero otherwise, which is the row's (`ShiftOff`,
`RowReads.shift_off`). -/
theorem snd_shift_now {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hlast : (cs nm).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hsyns : ourSyns inc.proto ≠ []) (hps : (peerSyn inc.proto).isSome = true)
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    rw [hps]
    cases h : ourSyns inc.proto with
    | nil => exact absurd h hsyns
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h; rw [h] at hps; simp [peerSyn, rxs] at hps)
  obtain ⟨-, -, hag_snd, -, -, hsettled0⟩ := hm.agreed_sync hft hnss
  by_cases hset : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true
  · exact (TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled hAg hhs
      hset).2.1.trans hag_snd
  · have hc : crossingSyns inc.proto = true := by
      cases h : crossingSyns inc.proto
      · exact absurd (fun h' => absurd h' (by rw [h]; decide)) hset
      · rfl
    have hns : crossingOptionsSettled inc.proto = false := by
      cases h : crossingOptionsSettled inc.proto
      · rfl
      · exact absurd (fun _ => h) hset
    have hest : established inc.agreed inc.proto = false := by
      cases h : established inc.agreed inc.proto
      · rfl
      · rw [hsettled0 h hc] at hns; cases hns
    obtain ⟨hours, -⟩ := hm.crossing_offers hft hest hc hns
    have hsc := (hm.agreed_scaling_sync hft hnss).1
    unfold sndShiftNow windowScaleSeen
    rw [hhs, hours, Bool.true_and, Bool.true_and]
    cases hscal : c.agreed.scaling with
    | Off =>
      have hwo : peerWsOffered (peerSyns inc.proto) = false := by
        cases h : peerWsOffered (peerSyns inc.proto)
        · rfl
        · have := hsc.mpr h; rw [hscal] at this; cases this
      cases hp : (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) with
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        exact (hoff hft hnss hscal).symm
      | true =>
        -- a Window Scale option only on the crossed `<SYN,ACK>`: both shifts zero (`AgreedOk`)
        have hni : (peerSyns inc.proto).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) =
            false := by
          cases h : (peerSyns inc.proto).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty)
          · rfl
          · rw [TcpLayerTopPeerWsOffered.peerWsOffered_of_initial h] at hwo; cases hwo
        have hseen : windowScaleSeen inc.proto = true := by
          unfold windowScaleSeen; rw [hours, hp]; rfl
        obtain ⟨hwsA, -⟩ := hAg.2 hhs
        simp only [hc, hseen, hni, ↓reduceIte, Bool.false_eq_true] at hwsA
        rw [ite_eq_left rfl, hwsA.2]
        exact (hoff hft hnss hscal).symm
    | On =>
      rw [any_of_peerWsOffered (hsc.mp hscal)]
      exact hag_snd

#print axioms snd_shift_now

/-- `snd_shift_now` on a row whose log is synchronized (`phase_eq`): the log has our SYN and
the peer's. -/
theorem snd_shift_sync {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hlast : (cs nm).getLast? = some inc)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hft : HasFourTuple c.state) (hnss : c.state ≠ .SynSent)
    (hph : phase inc.agreed inc.proto = .synchronized)
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes nm) deviceMtu) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  exact snd_shift_now hR hlast hm hft hnss
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hm.not_ended hph)
    (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hoff

#print axioms snd_shift_sync

end TcpLayerTopSndShift
