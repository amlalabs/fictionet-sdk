import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoTakesText (TakesText TextAckKept finAckedBy ackedState
  takesText_recv_fin textAckKept_of_not_advancing close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # A quiet ACK on FIN-WAIT-1 whose text reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet`)

RFC 9293 section 3.10.7.4. A FIN-WAIT-1 row holding the peer's FIN above RCV.NXT
(`TcpLayerArrive.KeptFin`) takes in-order text that reaches the FIN's backing run, on an ACK at
or below SND.UNA (fifth check: the ACK acknowledges nothing new, so our FIN stays unacknowledged),
with or without the SACK entry (RFC 6675 section 5: the reaction list `keptReaction`) and an
ECN-Echo cut, URG set or clear. The text stage takes the FIN
(eighth check: "FIN-WAIT-1 STATE ... otherwise, enter the CLOSING state"), so the row moves to
CLOSING (`KeptFinWaitMove`, `kept_join_step_fw`).

The analog of `TcpLayerTopDataArriveOtherGoKeptQuiet.otherGoKeptJoinQuiet` (ESTABLISHED to
CLOSE-WAIT), with the FIN-WAIT receive lemmas (`kept_join_step_fw`, `kept_join_timers_fw`,
`kept_join_state_sync_fw`, `kept_join_recv_fw`, `kept_join_ts_sync_fw`, `kept_join_ring_fw`) and
`peerFin_rowMatchesInc_arm`.
-/

/-- **The FIN-WAIT-1 quiet kept join moves the row to CLOSING**: the ACK check keeps FIN-WAIT-1
(`TextAckKept`: SEG.ACK at or below SND.UNA leaves our FIN unacknowledged), our FIN is not past
SND.UNA (`close_fin_flight`), so the text stage takes the FIN into CLOSING with the ACK check's
retransmission timer (`KeptFinWaitMove`). -/
theorem fw1_quiet_closing {c c2 c' : conn.Conn Bf Rn} {sg : arrive.Seg} {ack : U64}
    (hfw1 : c.state = .FinWait1) (hkf1 : TextAckKept c sg)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hnadv : ¬ c.send.una.val < ack.val)
    (hflight : ∀ at' : U64, c.send.fin = .Sent at' → c.send.una.val ≤ at'.val ∧
      at'.val + 1 = c.send.max.val)
    (fin2 : c2.send.fin = c.send.fin)
    (una2 : c2.send.una = if c.send.una.val < ack.val then ack else c.send.una)
    (st2 : c2.state = ackedState c ack)
    (move : KeptFinWaitMove c2 c') :
    c2.state = .FinWait1 ∧ c'.state = .Closing ∧ c'.timers.retransmit = c2.timers.retransmit := by
  have s2 : c2.state = .FinWait1 := by rw [st2, hkf1.state_same hlift hnadv, hfw1]
  have nacked : ¬ OurFinAcked c2 := by
    rintro ⟨at', hs, hlt⟩
    rw [fin2] at hs
    rw [una2] at hlt
    simp only [hnadv, ↓reduceIte] at hlt
    have := (hflight at' hs).1
    omega
  rcases move with ⟨-, -, e, hrt⟩ | ⟨src, -⟩
  · exact ⟨s2, e, hrt⟩
  · rcases src with ⟨-, a⟩ | e
    · exact absurd a nacked
    · rw [s2] at e; cases e

end TcpLayerTopDataArriveOtherGoKeptFinWaitQuiet
