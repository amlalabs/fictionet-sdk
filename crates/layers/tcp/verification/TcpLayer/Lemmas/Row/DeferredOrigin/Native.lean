import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # Native readbacks of a row's SYN and zero-window state with nothing outstanding

With SND.UNA = SND.MAX, the spec's `synAcked` is false exactly while SND.UNA is the
ISS, and once the SYN is acknowledged the zero-window regime is a zero send
window. The deferred first-handoff record (`DeferredOriginRowInv`) reads both
when a first segment is handed to the layer below.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickDeferredReceipt

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- With nothing outstanding (`una = max`), `synAcked = false` iff `una = iss`. -/
theorem synAcked_false_iff_una_eq_iss {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val ≤ row.send.una.val) (huna : row.send.una = row.send.max)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened staleOffer handedOff cookie) :
    (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss := by
  by_cases hsyn : row.send.una = row.send.iss
  · constructor
    · intro _; exact hsyn
    · intro _
      have hmax : row.send.max.val = row.send.iss.val := by rw [← huna, hsyn]
      have hnosyn := (hrm.unsent_syn_no_syns hft hmax).1
      have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil
        inc.agreed inc.proto hnosyn
      exact (TcpProtoSpec.SendStream.noIss_inv inc.proto htr.events_ok
        hiss_n).synAcked
  · have hlt : row.send.iss.val < row.send.una.val := by
      have hne : row.send.una.val ≠ row.send.iss.val := fun h => hsyn (UScalar.eq_of_val_eq h)
      omega
    have hltMax : row.send.iss.val < row.send.max.val := by rw [← huna]; exact hlt
    have hsnd := hrm.snd_sync hft hltMax
    have hack : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [hsnd.2.2.2.1]; exact decide_eq_true hlt
    constructor
    · intro hf; rw [hack] at hf; cases hf
    · intro heq; exact (hsyn heq).elim

/-- After our SYN is acknowledged, outside `TIME-WAIT`, `zeroWindowRegime` matches
`row.send.window = 0`. -/
theorem zeroWindowRegime_iff_window_zero {l : List (CallsEv Msg)} {nm : Nat}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hiss : row.send.iss.val ≤ row.send.una.val) (unaMax : row.send.una.val ≤ row.send.max.val)
    (hnotSyn : row.send.una ≠ row.send.iss) :
    zeroWindowRegime inc.agreed inc.proto = true ↔ row.send.window = 0#u64 := by
  have hlt : row.send.iss.val < row.send.una.val := by
    have hne : row.send.una.val ≠ row.send.iss.val := fun h => hnotSyn (UScalar.eq_of_val_eq h)
    omega
  have hltMax : row.send.iss.val < row.send.max.val := hlt.trans_le unaMax
  have hsnd := hrm.snd_sync hft hltMax
  have hack : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hsnd.2.2.2.1]; exact decide_eq_true hlt
  have hwnd := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto hack
  obtain ⟨⟨wl1, wl2, wnd⟩, hw⟩ := Option.isSome_iff_exists.mp hwnd
  have heff := (hsnd.2.2.2.2.2.1 hntw wl1 wl2 wnd hw).2.2
  unfold zeroWindowRegime adoptedZero effectiveWindow
  dsimp only
  rw [hack, hw]
  simp only [Bool.true_and, Option.map_some, Option.any_some]
  rw [heff]
  constructor
  · intro h
    have hv : row.send.window.val = 0 := by simpa using h
    exact UScalar.eq_of_val_eq hv
  · intro h; rw [h]; rfl

end TcpLayerTopTimersTickDeferredReceipt

#print axioms TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss
#print axioms TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero
