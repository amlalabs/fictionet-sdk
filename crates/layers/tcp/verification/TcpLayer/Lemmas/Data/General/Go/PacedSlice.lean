import TcpLayer.Lemmas.Data.General.Go.Paced
import TcpLayer.Lemmas.Data.General.Go.Slice.Arm
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv

/-! # The paced reply on a row that takes text

`paced_fields` on the receive slice of an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row: the slice leaves the row in the state of the ACK check (`go_slice_arm`), so
it is not closed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralGo

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerGoPaced

theorem paced_slice {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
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
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hverd : AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    {x : Rx} (arrival : x.arrival = arv) (time : x.t = c.now.val)
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c arv.segment)
    (throttled : x.d.throttled = rxReplyPaced c arv.segment .process)
    (m : RecvMore) {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    PacedFields (deviceMtu := deviceMtu) lwB lwE c c' inc x m es := by
  subst arrival
  have state : c'.state = c2.state :=
    (go_slice_arm lwB lwE env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes).1
  have moved := (TcpLayerTopDataGeneralGoTakesText.ack_go_move lwB lwE env hest hgo).takesText hest
  exact paced_fields lwB lwE env hm.not_ended hseg hverd hrst hsyn hack hgo hrun
    (by rw [state]; rcases moved with e | e | e <;> rw [e] <;> nofun)
    (by rw [state]; rcases moved with e | e | e <;> rw [e] <;> nofun)
    time processed verdict throttled m hes

end TcpLayerGoPaced
