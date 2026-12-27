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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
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
  takesText_recv_fin close_fin_flight)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove OurFinAcked)

set_option autoImplicit false

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitAdv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # An advancing ACK on FIN-WAIT-1 whose text reaches a retained FIN (`TcpLayerTopDataArriveOtherGoKeptFinWaitAdv`)

RFC 9293 section 3.10.7.4. A FIN-WAIT-1 row past our SYN with a retained FIN (`KeptFin`) takes
in-order text reaching the FIN's run on an ACK past SND.UNA, any SACK entry, recovery, ECN-Echo
cut or URG. The ACK check keeps FIN-WAIT-1 or, when the ACK covers our FIN, enters FIN-WAIT-2;
the text stage then takes the FIN (eighth check): to CLOSING or TIME-WAIT (`KeptFinWaitMove`).

* `fw1_kept_adv_procRowOk`: `ProcRowOk` of the moved row: the FIN-WAIT receive lemmas, the send
  side as in `peerFin_est_kept_adv_procRowOk`, the row match `peerFin_rowMatchesInc_of_ackTimer`.
* `otherGoKeptJoinFw1AdvPart`: the advancing half of `KeptJoinFw1QuietSlice`.
-/

/-- **A FIN-WAIT-1 row past our SYN keeps our FIN's state on an advancing ACK** (`TextAckKept`):
its clauses read only ACKs that do not advance SND.UNA. -/
theorem fw1_adv_textAckKept {c : conn.Conn Bf Rn} {sg : arrive.Seg} {ack : U64}
    (hfw1 : c.state = .FinWait1) (_hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val) :
    TextAckKept c sg := by
  refine fun _ a ha => ⟨fun _ hna => ?_, fun h2 => ?_⟩
  · rw [hlift] at ha
    obtain rfl := TcpLayerArrive.ok_inj ha
    exact absurd hadv hna
  · rw [hfw1] at h2; cases h2

/-- **Into TIME-WAIT our FIN is acknowledged, so SND.UNA = SND.MAX**: the text stage moves the
row the ACK check left to TIME-WAIT only from FIN-WAIT-1 with our FIN acknowledged or from
FIN-WAIT-2 (`KeptFinWaitMove`); either way SND.UNA is past our FIN, the last octet sent
(`close_fin_flight`). -/
theorem fw1_adv_tw_una_max {c c2 c' : conn.Conn Bf Rn} {ack : U64}
    (hfw1 : c.state = .FinWait1) (hadv : c.send.una.val < ack.val)
    (hack_le : ack.val ≤ c.send.max.val)
    (hflight : ∀ at' : U64, c.send.fin = .Sent at' → c.send.una.val ≤ at'.val ∧
      at'.val + 1 = c.send.max.val)
    (fin2 : c2.send.fin = c.send.fin)
    (una2 : c2.send.una = if c.send.una.val < ack.val then ack else c.send.una)
    (st2 : c2.state = ackedState c ack)
    (move : KeptFinWaitMove c2 c')
    (vsend : c'.send = c2.send) (max2 : c2.send.max = c.send.max) :
    c'.state = .TimeWait → c'.send.una = c'.send.max := by
  intro htw
  have hu2 : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hacked : ∃ at' : U64, c.send.fin = .Sent at' ∧ at'.val < ack.val := by
    rcases move with ⟨-, -, e, -⟩ | ⟨src, -⟩
    · rw [htw] at e; cases e
    rcases src with ⟨-, at', hs, hlt⟩ | e
    · rw [fin2] at hs; rw [hu2] at hlt; exact ⟨at', hs, hlt⟩
    · rw [st2] at e
      unfold ackedState at e
      rw [hfw1] at e
      cases hf : finAckedBy c ack
      · rw [hf] at e; cases e
      · unfold finAckedBy at hf
        cases hs : c.send.fin with
        | Sent at' =>
          rw [hs] at hf
          simp only [hadv, ↓reduceIte, decide_eq_true_eq] at hf
          exact ⟨at', rfl, hf⟩
        | None => rw [hs] at hf; cases hf
        | Queued => rw [hs] at hf; cases hf
  obtain ⟨at', hs, hlt⟩ := hacked
  have := (hflight at' hs).2
  apply UScalar.eq_of_val_eq
  rw [vsend, hu2, max2]
  omega

end TcpLayerTopDataArriveOtherGoKeptFinWaitAdv
