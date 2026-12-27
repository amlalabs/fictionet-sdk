import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen

/-! # The ACK owed to a RECEIVE across a processed arrival on a synchronized row

`ack_owed_read` after an arrival processed on an open row and its reaction. An
arrival whose reply is not withheld leaves ACK credit. One whose reply the
pacing withheld gives none and owes none, so the field is the one before it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAckObs

theorem ackOwedRead_procInc {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row before : conn.Conn Bf Rn}
    (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) (hes : ∀ e ∈ es, ReactEntry e)
    (held : TcpLayerTopFrame.Fld.ack_owed_read.holds deviceMtu lwB lwE l nm before inc)
    (four : HasFourTuple before.state) (notSent : before.state ≠ .SynSent)
    (synced : phase inc.agreed inc.proto = .synchronized) (notEnded : ended inc.proto = false)
    (kept : x.replyWithheld = true → row.ack_owed = before.ack_owed) :
    TcpLayerTopFrame.Fld.ack_owed_read.holds deviceMtu lwB lwE l nm row
      (TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es)) := by
  refine ackOwedRead_procInc_of inc x m es hes held four notSent (fun withheld noAck => ?_) kept
  rw [TcpLayerTopDataGeneralGoAdvRow.owedReplies_withheld (cwndOnly_proj hes) synced notEnded
    withheld] at noAck
  exact noAck

end TcpLayerTopDataGeneralGoAckObs
