import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard

/-! # A SYN-SENT row with its SYN out owes no resend

In SYN-SENT no ACK is processed, so no duplicate ACK starts a fast retransmit and no partial ACK
owes one; the retransmission timeout writes `Resend::No` there (`retransmit_timeout`, output.rs:
`zwp` is false while SND.UNA = ISS). The row facts say so: a first resend owed with our SYN out is
owed outside fast recovery only with SND.NXT back at SND.UNA (`FirstOwed`), which in SYN-SENT is
the SYN rewound by a timeout (`SynSentFresh.rewound_timeout`), and timeout recovery owes no
resend before our SYN is acknowledged (`TimeoutResendCursor`); a lost resend needs fast recovery (`LostFast`), which SYN-SENT
never enters (`SynSentFresh.not_fast`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowSynSentResend

variable {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

theorem resend_no {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc)
    (cursor : TcpLayerTopRowReads.TimeoutResendCursor row)
    (first : TcpLayerTopRowSack.FirstOwed lwE row inc)
    (lost : TcpLayerTopRowRecovery.LostFast row)
    (hst : row.state = .SynSent) (huna : row.send.una = row.send.iss)
    (hsent : row.send.iss.val < row.send.max.val) (hnext : row.send.una.val ≤ row.send.next.val) :
    row.incarnation.resend = .No := by
  have four : HasFourTuple row.state := by rw [hst]; trivial
  have hunav := congrArg UScalar.val huna
  have hlt : row.send.una.val < row.send.max.val := by omega
  cases hr : row.incarnation.resend with
  | No => rfl
  | First =>
    exfalso
    rcases first four hr hlt with ⟨fast, -⟩ | ⟨-, hle⟩
    · exact fresh.not_fast fast
    · have hni : row.send.next = row.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases (cursor four (fresh.rewound_timeout hsent hni)).1 with none | ⟨-, -, acked⟩
      · exact nomatch hr.symm.trans none
      · exact acked huna
  | Lost => exact absurd (lost four hlt hr) fresh.not_fast

end TcpLayerTopRowSynSentResend
