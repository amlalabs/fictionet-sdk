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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match.CloseGoRecvFields
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoMatch

section Keep

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **What the processed CLOSING or LAST-ACK row keeps** (see `CloseGoKeep`):
`close_go_keep_any` for an acceptable segment. -/
theorem close_go_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (_hnotw : s.header.flags.fin = false ∨ c2.state ≠ .TimeWait) :
    CloseGoKeep c c' sg :=
  close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack (Or.inl hverd) hgo hrun

#print axioms close_go_keep

end Keep

section ClosingSyn

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerAcceptable (lifted) in
/-- **`snd_sync` of the processed CLOSING or LAST-ACK row whose ACK acknowledges
our SYN** (SND.UNA = ISS < SEG.ACK; reachable by CLOSE in SYN-RECEIVED, then
the peer's FIN in FIN-WAIT-1). The ACK stage takes the window from the segment
(`arrive_ack_with_sync_total_detail_spec`, the SYN-acknowledging branch of
`take_window`), and the log's send state does too (`snd_sync_syn_acked`). -/
theorem close_go_snd_sync_syn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hui : c.send.una = c.send.iss) (hiss_max : c.send.iss.val < c.send.max.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hadv : c.send.una.val < c'.send.una.val) :
    Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨hsend, -⟩ := TcpLayerTopCloseArriveClosingGoFields.close_go_send lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun hnotw
  exact go_snd_sync_syn lwB lwE env hm hft hui hiss_max hshift hseg hsyn hack hxa hact hgo hsend
    hes hadv

#print axioms close_go_snd_sync_syn

end ClosingSyn
end TcpLayerTopCloseArriveClosingGoMatch
