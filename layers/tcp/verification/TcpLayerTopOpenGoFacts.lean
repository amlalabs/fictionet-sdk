import TcpLayerTopRowsInvPlusArriveOpenData
import TcpLayerTopRowRecoveryAck
import TcpLayerTopDataGeneralEnvTrace

/-! # Whole-step facts of a processed open row (`TcpLayerTopOpenGoFacts`)

The context of `OpenGoRowRecords` (`TcpLayerTopRowsInvPlusArriveOpenData`): an open
row `c` (ESTABLISHED, FIN-WAIT-1/2, CLOSE-WAIT, CLOSING, LAST-ACK) whose ACK stage
answered `Go` with `c2`, the receive tail leaving `c'`, and `ProcOut` of the step
with the record's new last log `inc'`. The facts every `RowRecords` clause of `c'`
reads: the record keeps its `Agreed` (`go_agreed`), `c'` keeps a four-tuple
(`go_four`) and matches `inc'` (`go_matched`), the congestion records of `inc'`
(`go_cong_records`), the send state of the log before the arrival
(`ack_snd_before`), and no path-MTU entry in the burst (`burst_no_path`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowsInvPlusArriveOpenData TcpLayerTopRowRecoveryAck
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerTopOpenGoFacts

section Go

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
  (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
  (hDue : DueInv mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords (runsLaw laws) c inc)
  (henv : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key s' cs l
    ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

/-! ### Whole-step facts -/

/-- The processed arrival keeps the record's `Agreed` (`ProcOut.agreed` on a
synchronized connection, `OpenEnv.phase`). -/
theorem go_agreed : inc'.agreed = inc.agreed := hout.agreed henv.phase

/-- The processed row keeps a four-tuple (`hout.not_closed`, `hout.not_listen`). -/
theorem go_four : HasFourTuple c'.state := by
  have h1 := hout.not_closed
  have h2 := hout.not_listen
  revert h1 h2
  cases c'.state <;> intro h1 h2 <;> first | exact absurd rfl h1 | exact absurd rfl h2 | trivial

/-- The processed row matches the new last log (`hout.ok`, the four-tuple
clause of `ProcRowOk`, with `go_four`). -/
theorem go_matched : ∃ (l' : List (CallsEv Msg)) (nm' : Nat),
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hmm, -⟩ := hout.ok.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (go_four hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes)
  exact ⟨_, _, hmm⟩

/-- The congestion records of the new last log (`congestionRecords_of_hostReads`
on `hout.reads`: the record is named in the new host log and `inc'` is its last
log under `Function.update`). -/
theorem go_cong_records : ∃ net, CongestionRecordsOk (tcpLocalConfigOf config.receive_bytes key)
    tcpEndpointConfig.rto net inc'.agreed (entries inc'.log) := by
  refine congestionRecords_of_hostReads (nm := slotRecordId at_ c) hout.reads ?_ ?_
  · rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    right
    simp [toHostLog, procEv, names]
  · rw [Function.update_self]
    simp

/-! ### The ACK stage: send state -/

/-- The send state of the log before the arrival (`hm.snd_sync`, SYN sent on an
open row: ISS < SND.MAX, `iss_lt_max_of_slot`) and the row's flight bound
(`OpenEnv`). -/
theorem ack_snd_before :
    (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true ∧
    (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat c.send.una.val ∧
    (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat c.send.max.val ∧
    c.send.una.val ≤ c.send.max.val ∧
    c.send.max.val - c.send.una.val ≤ 1073741826 ∧
    c.send.iss.val < c.send.max.val := by
  have hsyn : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot henv.state
      (by rw [hcs]; simp) hm
  obtain ⟨hiss, hu, hnxt, -⟩ := hm.snd_sync hst.four hsyn
  refine ⟨?_, hu, hnxt, henv.una_le_max, henv.flight_le, hsyn⟩
  rw [show (sndState inc.agreed (proj (entries inc.log))).iss =
    some (UInt32.ofNat c.send.iss.val) from hiss]
  rfl

/-- The arrival and its reaction entries log no path-MTU event (`ReactEntry`). -/
theorem burst_no_path : ∀ e ∈ (Entry.received x m :: es), ∀ t n,
    e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n) := by
  intro e he t n
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨fun h => by cases h, fun h => by cases h⟩
  · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun h => by cases h, fun h => by cases h⟩

end Go

end TcpLayerTopOpenGoFacts
