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
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckSnd
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopFrame (Fld)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoFields

section Log

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- `ProcRowOk.pending_report_pullable` of any row after the arrival and its
reaction, when no endpoint obligation is pending after them (the second
conclusion of `TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`). -/
theorem pending_report_pullable_of_clear {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)} {P : Prop}
    (clear : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ¬ NoPendingEndpointObligations tcpEndpointConfig
        (procInc inc (Entry.received x m :: es)).agreed
        (entries (procInc inc (Entry.received x m :: es)).log)
        (procInc inc (Entry.received x m :: es)).start.isReopened (cookie := inc.own.any Ev.isRebuilt) → P := by
  intro h
  rw [procInc_entries] at h
  exact (h (by exact_flag clear)).elim

#print axioms pending_report_pullable_of_clear

end Log

section Unacked

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The SND.UNA < SND.MAX half of `ProcRowOk.unacked_rto_armed`** for the
processed CLOSING or LAST-ACK row: an earliest outstanding octet in the new
last log means SND.UNA < SND.MAX (`close_go_snd_sync`,
`una_lt_max_of_earliest`). After the ACK of our FIN (CLOSING -> TIME-WAIT)
SND.UNA is SND.MAX and the log has none. -/
theorem close_go_unacked_una_lt (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ t0, earliestOutstanding (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = some t0 →
      c'.send.una.val < c'.send.max.val := by
  intro t0 ht0
  have hsnd := close_go_snd_sync (l' := l) (nm' := nm) (m := m) lwB lwE env hm hst hrfin
    (Or.inl hsa) hshift
    hseg hrst hsyn hack hverd hxa hact hgo hrun hes
  obtain ⟨-, hst2, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, hstate, -, hiss, hmax, -, hle⟩ :=
    close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by
    rw [hstate]; rcases hst2 with h | h | h | h <;> rw [h] <;> trivial
  have hiss' : c'.send.iss.val < c'.send.max.val := by
    rw [hiss, hmax]; have := env.una_le_max; omega
  exact una_lt_max_of_earliest hsnd hft' hiss' hle ht0

#print axioms close_go_unacked_una_lt

end Unacked
end TcpLayerTopCloseArriveClosingGoFields
