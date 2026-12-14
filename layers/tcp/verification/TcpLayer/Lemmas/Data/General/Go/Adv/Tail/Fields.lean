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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # Two kept fields of the advancing ACK's row (`TcpLayerTopDataGeneralGoAdvTailFields`)

`adv_tail_fields`: `settings_reads` and `tw_retransmit_clear` of the row
`TcpLayerTopDataGeneralGoAdvReact.goStep_adv` processes, from the receive
tail (`TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`: the row stays
ESTABLISHED with its settings) and the frame lemmas of
`TcpLayerTopDataGeneralGoProcAlive`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoProcAlive

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAdvTailFields

section Adv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerSackInv (RunsInv)

variable {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `settings_reads` and `tw_retransmit_clear` of the processed row on the
ESTABLISHED, accepted, pre-FIN slice whose ACK answered `Go`, two of the
seven fields `TcpLayerTopDataGeneralGoAdvReact.goStep_adv` leaves to its
caller: the receive tail leaves the row ESTABLISHED with its settings
(`TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`). -/
theorem adv_tail_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hes : ∀ e ∈ es, ReactEntry e) :
    c'.state = c2.state ∧
    Fld.settings_reads.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) ∧
    Fld.tw_retransmit_clear.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) ∧
    c'.settings.algorithm = c.settings.algorithm := by
  obtain ⟨-, -, -, -, -, -, hst', -, -, -, -, -, -, -, -, -, -, -, -, hmove, hframe, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAdvTail.go_tail_keep lwB lwE env hm hwf hruns hroom hle hedge hseg
      hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd hbytes
  have hset : ∀ e ∈ es, e.setting = false := by
    intro e he
    rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  refine ⟨hst', settings_reads_proc (l := l) (nm := nm) hm.settings_reads hset hframe.settings,
    tw_retransmit_clear_of_state (by rw [hst']; exact (hmove.takesText hest.takesText).ne_timeWait),
    congrArg (·.algorithm) hframe.settings⟩

#print axioms adv_tail_fields

end Adv

end TcpLayerTopDataGeneralGoAdvTailFields
