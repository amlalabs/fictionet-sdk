import TcpLayer.Lemmas.Data.General.Go.Reply
import TcpLayer.Lemmas.Data.General.Go.Ack.OwedReplies
import TcpLayer.Lemmas.Data.General.Go.Ack.OwedRead
import TcpLayer.Lemmas.Data.General.Rx.PacedLog
import TcpLayer.Lemmas.Frame.Fields

/-! # What the paced reply leaves of the row's match with the log

An arrival processed on an open row and its reaction: the time of the last
paced reply (`invalid_ack_sync`), and the row and the replies owed when the
pacing withheld the reply to it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerGoReply TcpLayerGoReplyOpen
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

namespace TcpLayerGoPaced

/-- The fields of the row's match that read the pacing after a processed arrival. -/
structure PacedFields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E) (inc : Inc Msg) (x : Rx) (m : RecvMore) (es : List (Entry Msg)) :
    Prop where
  invalid_ack_sync : ∀ (l' : List (CallsEv Msg)) (nm' : Nat),
    Fld.invalid_ack_sync.holds deviceMtu lwB lwE l' nm' c'
      (TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es))
  withheld : x.replyWithheld = true → BareKept c c' ∧
    ((owedReplies inc.agreed inc.proto).any Reply.isAck = true →
      (owedReplies inc.agreed (inc.proto ++ [.received x] ++ proj es)).any Reply.isAck = true)
  ack_owed_read : ∀ (l : List (CallsEv Msg)) (nm : Nat),
    Fld.ack_owed_read.holds deviceMtu lwB lwE l nm c inc →
    Fld.ack_owed_read.holds deviceMtu lwB lwE l nm c'
      (TcpLayerTopDataGeneralGoLog.procInc inc (Entry.received x m :: es))

theorem paced_fields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState} {x : Rx}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs) (notEnded : ended inc.proto = false)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce ce' : Bool}
    {reply : arrive.Reply} (seg : SegRel sg x.seg) (verdict : AcceptOrZeroWindow c x.seg ce')
    (noRst : x.seg.header.flags.rst = false) (noSyn : x.seg.header.flags.syn = false)
    (ack : x.seg.header.flags.ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (live : c'.state ≠ .Closed) (notListen : c'.state ≠ .Listen)
    (time : x.t = c.now.val) (processed : x.d.action = .process)
    (verd : x.d.verdict = rxVerd c x.seg)
    (throttled : x.d.throttled = rxReplyPaced c x.seg .process)
    (m : RecvMore) {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    PacedFields (deviceMtu := deviceMtu) lwB lwE c c' inc x m es := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have notSent : c.state ≠ .SynSent := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> nofun
  have quiet := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  obtain ⟨stamped, -, kept⟩ := go_reply_open lwB lwE env seg verdict noRst noSyn ack go run live
    notListen
  have paced := TcpLayerOwedReplies.replyWithheld_eq processed verd throttled verdict
  refine ⟨fun l' nm' _ rb key => ?_, fun held => ⟨kept (paced.symm.trans held), fun owed => ?_⟩,
    fun l nm old => ?_⟩
  · rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    exact TcpLayerPacedLog.invalid_ack_sync_process (inc := inc) (fun _ => env.invalid_ack_sync)
      four (Or.inr env.phase) env.clock_far time processed verd (acceptOrZeroWindow_checks verdict)
      stamped (fun e he y h => by obtain ⟨t, rfl⟩ := quiet e he; cases h) rb key
  · rw [TcpLayerTopDataGeneralGoAdvRow.owedReplies_withheld quiet env.phase notEnded held]
    exact owed
  · exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc inc x m es hes old four notSent
      env.phase notEnded (fun held => (kept (paced.symm.trans held)).ack_owed)

end TcpLayerGoPaced
