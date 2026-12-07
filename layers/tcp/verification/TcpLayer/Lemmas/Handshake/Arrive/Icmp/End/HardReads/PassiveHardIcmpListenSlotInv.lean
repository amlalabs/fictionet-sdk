import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Opening
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.Helpers
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.ListenRowMatch
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Slot
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Slot

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerTopHandshakeArriveIcmp
open TcpLayerTopRecoverable
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd
open TcpLayerScoreboard (ok_inj)

section PassiveHardError

open TcpLayerTopTimersTickReads (extendMany tickTag tickTag_ev)

open TcpLayerTopTimersTickReturnReads (csEnd endIncWith)

/-! # TcpLayerTopHandshakeArriveIcmpEnd: the host reads, call frame, closed record, pending reports and kept slots after the error, and the passive opening's settled and listen slots -/

theorem opening_hard_icmp_entries_quiet (t : Nat) (ie : IcmpError Msg)
    (passive reported : Bool) (pair : Lookup.Pair AddressesRoutes.Address)
    (e : Entry Msg) (member : e ∈ openingHardIcmpEntries t ie passive reported) :
    e.time = t ∧ TagOk pair (tickTag pair e) ∧ (tickTag pair e).ev.openCall = none ∧
      (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) ∧
      (∀ net, (Ev.entry e).Ok net) := by
  cases reported <;> simp [openingHardIcmpEntries] at member
  · rcases member with rfl | rfl <;>
      simp [TagOk, Fits, OpensOk, tickTag, Ev.addressed, Ev.ends, Ev.openCall, Entry.event?, Entry.time, Event.time, Ev.Ok]
  · rcases member with rfl | rfl | rfl <;>
      simp [TagOk, Fits, OpensOk, tickTag, Ev.addressed, Ev.ends, Ev.openCall, Entry.event?, Entry.time, Event.time, Ev.Ok]

/-- The hard-error response clears no RTT estimate. -/
theorem opening_hard_icmp_no_rtt_cleared
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool) :
    NoRttClearLog (toHostLog ((openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p))) := by
  apply TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared
  intro e he t' impossible
  subst impossible
  cases reported <;> simp [openingHardIcmpEntries] at he

/-- The hard-error response consists of host events and a possible queue
update, all at the arrival clock. -/
theorem opening_hard_icmp_call_frame
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool) :
    let es := openingHardIcmpEntries t ie passive reported
    let xs := es.map (tickTag p)
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    toHostLog logs = xs.map (HostEv.conn nm) ∧
      logs.flatMap CallsEv.below = [.icmp ie] ∧ NoWireClose (toHostLog logs) ∧
      (∀ x ∈ xs, x.ev.isOpen = false) ∧ (∀ x ∈ xs, x.ev.time = some t) ∧
      (∀ e ∈ logs, e.above = [] ∧ e.up = [] ∧ e.down = []) ∧
      (∀ e ∈ logs, e.time = some t) ∧ (∀ st, ∀ e ∈ logs, owedStep st e = some st) := by
  intro es xs logs
  have classification : ∀ e ∈ es, e = .icmp t ie ∨ e = .wire (.closed t (.hardIcmp passive)) ∨
      e = .report t (.icmp ie.ipv6 ie.type ie.code) := by
    intro e he
    change e ∈ openingHardIcmpEntries t ie passive reported at he
    cases reported <;> simp [openingHardIcmpEntries] at he
    · exact he.imp_right Or.inl
    · exact he
  refine ⟨TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm p es, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases reported <;> rfl
  · apply TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close
    intro e he t' impossible
    rcases classification e he with rfl | rfl | rfl <;> cases impossible
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl
  · intro st x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    rcases classification e he with rfl | rfl | rfl <;> rfl

/-- A selected hard ICMP response accounts for precisely one actual input. -/
theorem opening_hard_icmp_kept
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl}
    (kept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie]) :
    let logs := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    (tcpHostForm receiveBytes key).Allowed (l ++ logs) →
      Kept (tcpHostForm receiveBytes key) tcpReading (l ++ logs) (h ++ [.below b]) := by
  intro logs allowed
  obtain ⟨_, exactInput, _, _, _, silent, _, _⟩ :=
    opening_hard_icmp_call_frame nm t p ie passive reported
  have above : logs.flatMap CallsEv.above = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).1)
  have up : logs.flatMap CallsEv.up = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).2.1)
  have down : logs.flatMap CallsEv.down = [] :=
    List.flatMap_eq_nil_iff.mpr (fun e he => (silent e he).2.2)
  refine ⟨allowed, ?_, ?_, ?_, ?_⟩
  · change (l ++ logs).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ [.below b])
    have old : l.flatMap CallsEv.below = tookBelow tcpReading [] h := kept.below
    rw [List.flatMap_append, tookBelow_append, List.nil_append, old, exactInput, lower]
  · change (l ++ logs).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ [.below b])
    have old : l.flatMap CallsEv.above = tookAbove tcpReading [] h := kept.above
    rw [List.flatMap_append, tookAbove_append, List.nil_append, old, above]
    rfl
  · change List.Forall₂ tcpReading.up (ups (h ++ [.below b])) ((l ++ logs).flatMap CallsEv.up)
    rw [List.flatMap_append, ups_append, up]
    exact forall₂_append kept.up List.Forall₂.nil
  · change List.Forall₂ tcpReading.down (downs (h ++ [.below b])) ((l ++ logs).flatMap CallsEv.down)
    rw [List.flatMap_append, downs_append, down]
    exact forall₂_append kept.down List.Forall₂.nil

theorem closed_record_of_post_icmp_readback {config : memory.Config} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}
    (old : TcpLayerTopTimersTickLogParts.ClosedIncOk config key l nm inc)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (named : nm ∈ names (toHostLog (l ++ es))) (member : inc ∈ cs nm)
    (clean : Uniq.AllReopenClean (cs nm)) (listen : Uniq.AllListenStartClean (cs nm))
    (consistent : Uniq.SynsWsConsistent inc.proto)
    (time : ∀ e ∈ toHostLog (l ++ es), ∀ te, e.time = some te →
      te ≤ (tcpHostForm config.receive_bytes key).latest (l ++ es)) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config key (l ++ es) nm inc := by
  refine ⟨old.1, old.2.1, fun recoverable => ?_⟩
  have ack := Uniq.ackDeadlinesOkCalls_of_recoverable reads time recoverable named clean
    listen member consistent
  obtain ⟨_, _, trace, _⟩ := old.2.1
  exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
    trace.2.2.2.2.1 old.1 ack⟩

/-- The restored native listener keeps the slot facts of a passive opening. -/
theorem passive_hard_icmp_listen_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row : conn.Conn B E} {d : Inc Msg}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (state : row.state = .SynReceived)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8) (clean : rs.from_tw = false ∧ rs.saved = none)
    (last : (cs' (slotRecordId slot row)).getLast? = some d) :
    let noted := (TcpEffect.icmpDisposition row msg v6 .Hard).2
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
      incarnation.cold_mask := mask }
    (ro' = false → listener.reports.pending = false) →
    (ao' = false → listener.retrans.negative_advice_owed = false) →
    ColdMaskSound listener →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId slot row) listener d →
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs' l' clk ro' ao' slot listener := by
  intro noted listener noReport noAdvice sound matched
  have closeReport : noted.reports.close = row.reports.close := by
    change (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports.close = _
    cases setting : row.settings.reports <;> simp [TcpEffect.icmpDisposition, setting]
  exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow_with_mask
    mask old state clean rfl rfl closeReport rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    old.row_now_le noReport noAdvice sound last matched

#print axioms passive_hard_icmp_listen_slot_inv

/-- The blocked listener writeback closes a drained row without dropping its reports. -/
theorem passive_hard_icmp_closed_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row after : conn.Conn B E}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l clk ro ao slot row)
    (tuple : HasFourTuple row.state)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8) :
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow
      (TcpEffect.icmpDisposition row msg v6 .Hard).2 rs with incarnation.cold_mask := mask }
    arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener = ok after →
    ColdMaskSound listener →
    (ro' = false → after.reports.pending = false) →
    (ao' = false → after.retrans.negative_advice_owed = false) →
    TcpLayerTopTimersTickSlot.SlotInv laws config key cs' l' clk ro' ao' slot after := by
  intro listener run sound noReport noAdvice
  obtain ⟨closeRs, closed, _, closeRun, shape, deferred, _, notRestored, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener
  have eq := ok_inj (run.symm.trans closeRun)
  subst after
  have cold : ColdMaskSound closed := by
    rw [shape]
    apply TcpLayerTopTimersTickCloseSlot.coldMaskSound_closed (row0 := listener) rfl
    · intro ready
      exact sound.1 (TcpLayerTopTimersTickCloseRow.coldTx_close_row
        (row := listener) ready rfl rfl rfl rfl rfl rfl rfl (le_refl _) rfl)
    · intro ready
      exact sound.2 (TcpLayerTopTimersTickCloseRow.coldRx_close_row
        (row := listener) ready rfl rfl (le_refl _) notRestored rfl rfl rfl rfl rfl)
  have recvWf := old.slot_wf.recv_ring
  have sendWf := old.slot_wf.send_ring
  have sack := old.slot_wf.sack_board
  rw [shape] at deferred noReport noAdvice cold ⊢
  exact TcpLayerTopTimersTickCloseSlot.slotInv_closed_of_challenge_count
    old tuple rfl old.row_now_le noReport noAdvice cold rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recvWf)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared sendWf) sack
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
    rfl rfl rfl rfl rfl rfl rfl rfl deferred rfl rfl rfl rfl

end PassiveHardError
end TcpLayerTopHandshakeArriveIcmpEnd
