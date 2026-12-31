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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoFacts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
  {at_ : Usize} {c c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}

/-- The processed arrival keeps the record's `Agreed` (`ProcOut.agreed` on a
synchronized connection, `OpenEnv.phase`). -/
theorem go_agreed
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    inc'.agreed = inc.agreed :=
  hout.agreed (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ henv.phase)

/-- The processed row keeps a four-tuple (`hout.not_closed`, `hout.not_listen`). -/
theorem go_four
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    HasFourTuple c'.state := by
  have h1 := hout.not_closed
  have h2 := hout.not_listen
  revert h1 h2
  cases c'.state <;> intro h1 h2 <;> first | exact absurd rfl h1 | exact absurd rfl h2 | trivial

/-- The processed row matches the new last log (`hout.ok`, the four-tuple
clause of `ProcRowOk`, with `go_four`). -/
theorem go_matched
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    ∃ (l' : List (CallsEv Msg)) (nm' : Nat),
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' inc' := by
  obtain ⟨hmm, -⟩ := (hout.ok.slot_wf.connected (go_four hout)).matched
  exact ⟨_, _, hmm⟩

/-- The processed arrival reads the updated incarnation from the actual host log. -/
theorem go_inc_ok
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    inc'.Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest))
        (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) (slotRecordId at_ c) inc')
      (hostHandedOff (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest))
        (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) (slotRecordId at_ c) inc') := by
  have named : slotRecordId at_ c ∈ names
      (toHostLog (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)) := by
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    right
    simp [toHostLog, procEv, names]
  have records := hout.reads.1 _ named
  rw [Function.update_self] at records
  exact records.2.2.2.2.2.2.2.2 inc' (by simp)

/-- What the log held before the arrival is no later than the arrival. -/
theorem go_log_before {es : List (Entry Msg)}
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) :
    ∀ e ∈ entries inc.log, e.time ≤ x.t := fun e member => by
  obtain ⟨_, -, -, trace⟩ := go_inc_ok hout
  obtain ⟨-, times, -⟩ := id trace
  rw [log] at times
  obtain ⟨i, inside, at_⟩ := List.getElem_of_mem member
  exact times i _ inside e (.received x m)
    (by rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside, at_]) (by simp)

/-- Loss detection in the updated incarnation is backed by its endpoint trace. -/
theorem go_loss_ok
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    LossDetectedOk inc'.agreed (entries inc'.log) := by
  obtain ⟨_, -, -, trace⟩ := go_inc_ok hout
  rcases trace with ⟨_, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, loss, _, _, _, _, _, _, _⟩
  exact loss

/-- The congestion records of the new last log (`congestionRecords_of_hostReads`
on `hout.reads`: the record is named in the new host log and `inc'` is its last
log under `Function.update`). -/
theorem go_cong_records
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc' urg) :
    ∃ net, CongestionRecordsOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key)
      tcpEndpointConfig.rto net inc'.agreed (entries inc'.log) := by
  refine congestionRecords_of_hostReads (nm := slotRecordId at_ c) hout.reads ?_ ?_
  · rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    right
    simp [toHostLog, procEv, names]
  · rw [Function.update_self]
    simp

/-- The send state of the log before the arrival (`hm.snd_sync`, SYN sent on an
open row: ISS < SND.MAX, `iss_lt_max_of_slot`) and the row's flight bound
(`OpenEnv`). -/
theorem ack_snd_before
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
    (hcs : cs (slotRecordId at_ c) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0) :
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
theorem burst_no_path {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (Entry.received x m :: es), ∀ t n,
      e ≠ .wire (.pathMtuReduced t n) ∧ e ≠ .wire (.pathMtuConfirmed t n) := by
  intro e he t n
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
  · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨(by intro h; cases h), (by intro h; cases h)⟩

/-- **Vacuous `syn_resent_timeout` after the ACK stage**: on an open row the ACK
stage leaves an open state or TIME-WAIT (`ack_go_facts`), never SYN-SENT. -/
theorem ack_synResent {c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    c2.state = .SynSent →
    1 < ((ourSyns inc'.proto).filter (·.isInitialSyn)).length →
    c2.congestion.recovery = .Timeout := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  exfalso
  rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
  · rw [e] at h
    rcases henv.state with s | s | s | s | s | s <;> rw [s] at h <;> cases h
  · rw [e] at h; cases h
  · rw [e] at h; cases h

/-- **`last_send_sync` after the ACK stage** (`lastSendLe_of_same`): the ACK stage
keeps `last_send` (`ack_go_facts`); the arrival and its reaction entries send no
segment with text. -/
theorem ack_lastSend {c2 : conn.Conn Bf Rn} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {es : List (Entry Msg)}
    (hst : IsCloseOrOpenState c.state) (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
    (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hes : ∀ e ∈ es, ReactEntry e) :
    LastSendLe c2 inc' := by
  obtain ⟨-, -, -, -, hlast, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  refine lastSendLe_of_same hrec.1.last_send_sync (fun _ => hst.four) hlast ?_
  rw [hlog, show entries inc.log ++ Entry.received x m :: es =
      (entries inc.log ++ [Entry.received x m]) ++ es by simp,
    lastTextSendAt_append_reaction _ es (fun e he => reaction_of_react (hes e he)),
    TcpLayerTopRowsInvPlusClose.lastTextSendAt_snoc_received]

end TcpLayerTopOpenGoFacts
