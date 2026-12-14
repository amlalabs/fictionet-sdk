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
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Upsert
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
import TcpLayer.Effect.Arrive.PassiveBackToListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.EndNextStepListenCm
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot.HostReadsPassiveResetListen
import TcpLayer.Lemmas.Data.General.Go.React.Cong.NoPending
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmpEnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
open TcpLayerScoreboard (ok_inj)

section PassiveHardError

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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
    (kept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (passive reported : Bool)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie]) :
    let logs := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ logs) →
      Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ logs) (h ++ [.below b]) := by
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
    (old : TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu l nm inc)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog (l ++ es))) (member : inc ∈ cs nm)
    (clean : Uniq.AllReopenClean (cs nm)) (listen : Uniq.AllListenStartClean (cs nm))
    (consistent : Uniq.SynsWsConsistent inc.proto)
    (time : ∀ e ∈ toHostLog (l ++ es), ∀ te, e.time = some te →
      te ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) :
    TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu (l ++ es) nm inc := by
  refine ⟨old.1, old.2.1, fun recoverable => ?_⟩
  have ack := Uniq.ackDeadlinesOkCalls_of_recoverable reads time recoverable named clean
    listen member consistent
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).incOk inc member
  exact ⟨ack, TcpLayerTopHandshakeArriveIcmp.finishedAckOkCalls_of_ended_of_ackDeadlinesOkCalls
    trace.2.2.2.2.1 old.1 ack⟩

/-- The restored native listener keeps the slot facts of a passive opening. -/
theorem passive_hard_icmp_listen_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row : conn.Conn B E} {d : Inc Msg}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (state : row.state = .SynReceived)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (rs : conn.ReopenState) (mask : U8) (clean : rs.from_tw = false)
    (last : (cs' (slotRecordId slot row)).getLast? = some d) :
    let noted := (TcpEffect.icmpDisposition row msg v6 .Hard).2
    let listener := { TcpLayerTopHandshakeSynRecvEndNextListen.listenRow noted rs with
      reports := TcpLayerPassiveBackToListen.abandonedReports noted.reports
        (UScalar.cast .U64 noted.send_buffer.len),
      incarnation.cold_mask := mask }
    (ro' = false → listener.reports.pending = false) →
    (ao' = false → listener.retrans.negative_advice_owed = false) →
    ColdMaskSound listener →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId slot row) listener d →
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' slot listener := by
  intro noted listener noReport noAdvice sound matched
  let finalReports := TcpLayerPassiveBackToListen.abandonedReports noted.reports
    (UScalar.cast .U64 noted.send_buffer.len)
  let altered := { noted with reports := finalReports }
  have closeReport : altered.reports.close = row.reports.close := by
    change finalReports.close = row.reports.close
    rw [(TcpLayerPassiveBackToListen.abandonedReports_kept _ _).1]
    change (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports.close = _
    cases setting : row.settings.reports <;> simp [TcpEffect.icmpDisposition, setting]
  exact TcpLayerTopTimersTickReturnListenSlot.slotInv_listenRow_with_mask
    (X := altered) mask old state clean rfl rfl closeReport rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl old.row_now_le noReport noAdvice sound last matched

/-- The abandoned-SEND total reported on a passive hard ICMP return, when SEND
had octets queued. -/
def passiveHardIcmpAbandon {B E : Type} (row : conn.Conn B E) : Option Nat :=
  if 0 < row.send_buffer.len.val then
    some (core.num.U64.saturating_add row.reports.abandoned
      (UScalar.cast .U64 row.send_buffer.len)).val
  else none

/-- The entries logged by a passive hard ICMP return, including the
abandoned-SEND notice when `abandoned = some n`. -/
def passiveHardIcmpEntries (t : Nat) (ie : IcmpError Msg) (reported : Bool)
    (abandoned : Option Nat) : List (Entry Msg) :=
  openingHardIcmpEntries t ie true reported ++
    match abandoned with
    | none => []
    | some n => [.report t (.abandoned n)]

theorem passive_hard_icmp_entries_quiet (t : Nat) (ie : IcmpError Msg)
    (reported : Bool) (abandoned : Option Nat) (pair : Lookup.Pair AddressesRoutes.Address)
    (e : Entry Msg) (member : e ∈ passiveHardIcmpEntries t ie reported abandoned) :
    e.time = t ∧ TagOk pair (tickTag pair e) ∧ (tickTag pair e).ev.openCall = none ∧
      (∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) ∧
      (∀ net, (Ev.entry e).Ok net) := by
  unfold passiveHardIcmpEntries at member
  rcases List.mem_append.mp member with old | extra
  · exact opening_hard_icmp_entries_quiet t ie true reported pair e old
  · cases abandoned with
    | none => simp at extra
    | some n =>
      rw [List.mem_singleton] at extra
      subst e
      simp [TagOk, Fits, OpensOk, tickTag, Ev.addressed, Ev.ends, Ev.openCall, Entry.event?,
        Entry.time, Ev.Ok]

theorem passive_hard_icmp_no_rtt_cleared
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (reported : Bool) (abandoned : Option Nat) :
    NoRttClearLog (toHostLog ((passiveHardIcmpEntries t ie reported abandoned).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p))) := by
  apply TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared
  intro e he t' impossible
  subst impossible
  unfold passiveHardIcmpEntries at he
  rcases List.mem_append.mp he with old | extra
  · cases reported <;> simp [openingHardIcmpEntries] at old
  · cases abandoned with
    | none => simp at extra
    | some n => simp at extra

theorem passive_hard_icmp_call_frame
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (reported : Bool) (abandoned : Option Nat) :
    let es := passiveHardIcmpEntries t ie reported abandoned
    let xs := es.map (tickTag p)
    let logs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    toHostLog logs = xs.map (HostEv.conn nm) ∧
      logs.flatMap CallsEv.below = [.icmp ie] ∧ NoWireClose (toHostLog logs) ∧
      (∀ x ∈ xs, x.ev.isOpen = false) ∧ (∀ x ∈ xs, x.ev.time = some t) ∧
      (∀ e ∈ logs, e.above = [] ∧ e.up = [] ∧ e.down = []) ∧
      (∀ e ∈ logs, e.time = some t) ∧ (∀ st, ∀ e ∈ logs, owedStep st e = some st) := by
  intro es xs logs
  have base := opening_hard_icmp_call_frame nm t p ie true reported
  cases abandoned with
  | none =>
    simpa [es, xs, logs, passiveHardIcmpEntries] using base
  | some n =>
    have classification : ∀ e ∈ es, e ∈ openingHardIcmpEntries t ie true reported ∨
        e = .report t (.abandoned n) := by
      intro e he
      simpa [es, passiveHardIcmpEntries] using List.mem_append.mp he
    refine ⟨TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm p es, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [logs, es, passiveHardIcmpEntries, List.map_append, List.flatMap_append]
      rw [base.2.1]
      rfl
    · apply TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close
      intro e he t' impossible
      rcases classification e he with old | rfl
      · cases reported <;> simp [openingHardIcmpEntries] at old <;>
          rcases old with rfl | rfl | rfl <;> cases impossible
      · cases impossible
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rcases classification e he with old | rfl
      · exact base.2.2.2.1 _ (List.mem_map_of_mem old)
      · rfl
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      rcases classification e he with old | rfl
      · exact base.2.2.2.2.1 _ (List.mem_map_of_mem old)
      · rfl
    · intro e he
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      rcases classification en hen with old | rfl
      · exact base.2.2.2.2.2.1 _ (List.mem_map_of_mem old)
      · exact ⟨rfl, rfl, rfl⟩
    · intro e he
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      rcases classification en hen with old | rfl
      · exact base.2.2.2.2.2.2.1 _ (List.mem_map_of_mem old)
      · rfl
    · intro st e he
      obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      rcases classification en hen with old | rfl
      · exact base.2.2.2.2.2.2.2 st _ (List.mem_map_of_mem old)
      · rfl

theorem passive_hard_icmp_kept
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)}
    {h : List LayerEv} {b : Bl}
    (kept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (ie : IcmpError Msg)
    (reported : Bool) (abandoned : Option Nat)
    (lower : tookBelow tcpReading h [.below b] = [.icmp ie]) :
    let logs := (passiveHardIcmpEntries t ie reported abandoned).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Allowed (l ++ logs) →
      Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ logs) (h ++ [.below b]) := by
  intro logs allowed
  obtain ⟨_, exactInput, _, _, _, silent, _, _⟩ :=
    passive_hard_icmp_call_frame nm t p ie reported abandoned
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

theorem passive_hard_icmp_batch_entry_ok {mmsS : TcpProtoSpec.IpVersion → Nat} {dropSynFin : Bool}
    (cs : Nat → List (Inc Msg)) (log : List (HostEv Msg)) (nm t : Nat)
    (init next : List (Inc Msg)) (inc : Inc Msg) (ie : IcmpError Msg)
    (reported : Bool) (abandoned : Option Nat)
    (count : (subLog nm log).length = totalOwn (init ++ [inc]))
    (records : cs nm = (init ++ [TcpLayerTopTimersTickReads.extendMany inc
      ((passiveHardIcmpEntries t ie reported abandoned).map Ev.entry)]) ++ next)
    (notEnded : ended inc.proto = false)
    (phaseOpen : phase inc.agreed inc.proto = .synSent ∨ phase inc.agreed inc.proto = .synReceived)
    (tcp : ie.protocol = 6) (quote : icmpQuotedPair ie = some inc.pair)
    (hard : ie.hard = true) (notTooBig : ie.ipv6 = true ∨ ie.code ≠ 4)
    (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (role : (openedPassively (entries inc.log) && !closeRequestedIn inc.proto) = true) :
    let tags := (passiveHardIcmpEntries t ie reported abandoned).map
      (TcpLayerTopTimersTickReads.tickTag inc.pair)
    ∀ j x, tags[j]? = some x →
      EvOk mmsS cs (log ++ (tags.take j).map (HostEv.conn nm)) (.conn nm x) dropSynFin := by
  intro tags j x atTag
  let errorTag : Tagged Msg := ⟨some inc.pair, none, .entry (.icmp t ie)⟩
  let closeTag : Tagged Msg := ⟨some inc.pair, none, .entry (.wire (.closed t (.hardIcmp true)))⟩
  let reportTag : Tagged Msg := ⟨none, none, .entry (.report t (.icmp ie.ipv6 ie.type ie.code))⟩
  let rest : List (Ev Msg) := Ev.entry (.wire (.closed t (.hardIcmp true))) ::
    ((if reported then [.entry (.report t (.icmp ie.ipv6 ie.type ie.code))] else []) ++
      match abandoned with | none => [] | some n => [.entry (.report t (.abandoned n))])
  let grown : Inc Msg := { inc with own := inc.own ++ errorTag.ev :: rest }
  have grow : cs nm = (init ++ [grown]) ++ next := by
    cases reported <;> cases abandoned <;> simpa [passiveHardIcmpEntries, openingHardIcmpEntries,
      rest, grown, errorTag, TcpLayerTopTimersTickReads.extendMany] using records
  have tagsEq : tags = errorTag :: closeTag ::
      ((if reported then [reportTag] else []) ++
        match abandoned with
        | none => []
        | some n => [⟨none, none, .entry (.report t (.abandoned n))⟩]) := by
    cases reported <;> cases abandoned <;> rfl
  have start : phase inc.agreed inc.proto ≠ .start := by
    rcases phaseOpen with h | h <;> rw [h] <;> decide
  have before : current (cs nm) (subLog nm log).length = some (grown, inc.log) := by
    rw [count, grow]
    have offset : totalOwn (init ++ [inc]) = totalOwn init + inc.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_zero]
    rw [offset, current_append_left (init ++ [grown]) next (by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]
      simp [grown])]
    rw [current_append_right init [grown] (by simp) (by omega)]
    rw [Nat.add_sub_cancel_left]
    simp [current, grown, List.take_append_of_le_length]
    rfl
  cases j with
  | zero =>
    have tag : x = errorTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
    subst x
    have holds : Holds cs log nm (.tcb inc.pair) := by
      unfold Holds recordAt stateOf
      rw [before]
      simp only [grown, show proj (entries inc.log) = inc.proto from rfl,
        notEnded, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne start]
    exact ⟨inc.pair, tcp, quote, by simpa only [List.take_zero, List.map_nil, List.append_nil] using holds,
      fun _ h => (Option.some.inj h).symm⟩
  | succ j =>
    cases j with
    | zero =>
      have tag : x = closeTag := by rw [tagsEq] at atTag; exact (Option.some.inj atTag).symm
      subst x
      have earlier : (tags.take 1).map (HostEv.conn nm) = [.conn nm errorTag] := by rw [tagsEq]; rfl
      rw [earlier]
      exact hard_icmp_close_host_event cs log nm t init next inc ie true rest
        (by simp [rest]) count grow tcp quote hard notTooBig flight role phaseOpen
    | succ j =>
      cases reported with
      | false =>
        cases abandoned with
        | none =>
          rw [tagsEq] at atTag
          simp at atTag
        | some n =>
          rw [tagsEq] at atTag
          cases j with
          | zero =>
            have tag : x = ⟨none, none, .entry (.report t (.abandoned n))⟩ := by
              simpa using (Option.some.inj atTag).symm
            subst x; exact trivial
          | succ j => simp at atTag
      | true =>
        cases abandoned with
        | none =>
          rw [tagsEq] at atTag
          cases j with
          | zero =>
            have tag : x = reportTag := by simpa using (Option.some.inj atTag).symm
            subst x; exact trivial
          | succ j => simp at atTag
        | some n =>
          rw [tagsEq] at atTag
          cases j with
          | zero =>
            have tag : x = reportTag := by simpa using (Option.some.inj atTag).symm
            subst x; exact trivial
          | succ j =>
            cases j with
            | zero =>
              have tag : x = ⟨none, none, .entry (.report t (.abandoned n))⟩ := by
                simpa using (Option.some.inj atTag).symm
              subst x; exact trivial
            | succ j => simp at atTag

theorem passive_hard_icmp_trace_with_abandoned {B E Secret : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (t : Nat)
    (ie : IcmpError Msg)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (state : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (times : ∀ e ∈ entries inc.log, e.time ≤ t)
    (hard : ie.hard = true) (flight : ie.seqInFlight inc.agreed inc.proto = true)
    (mtu : IcmpPathMtuOk (cfgOf secret) inc.agreed
      (entries inc.log ++ [.icmp t ie, .wire (.closed t (.hardIcmp true))])) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let tr := entries inc.log ++ passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed tr inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed tr inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
      ended (proj tr) = true ∧ owedReplies inc.agreed (proj tr) = [] ∧
      pendingAbort inc.agreed (proj tr) = false := by
  intro reported tr
  obtain ⟨after0, noPend0, ended0, owed0, abort0⟩ :=
    opening_hard_icmp_trace cfgOf secret net t ie true matched (Or.inr state) trace times hard flight mtu
  let before := entries inc.log ++ openingHardIcmpEntries t ie true reported
  obtain ⟨after0, noPend0, ended0, owed0, abort0⟩ :
      EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed before inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc.agreed before inc.start.isReopened (inc.own.any Ev.isRebuilt) ∧
      ended (proj before) = true ∧ owedReplies inc.agreed (proj before) = [] ∧
      pendingAbort inc.agreed (proj before) = false := by
    cases hset : row.settings.reports <;>
      · simp [before, reported, hset, openingHardIcmpEntries] at after0 noPend0 ended0 owed0 abort0 ⊢
        exact ⟨after0, noPend0, ended0, owed0, abort0⟩
  by_cases pos : 0 < row.send_buffer.len.val
  · let pending := core.num.U64.saturating_add row.reports.abandoned
      (UScalar.cast .U64 row.send_buffer.len)
    have hab : passiveHardIcmpAbandon row = some pending.val := by
      simp [passiveHardIcmpAbandon, pos, pending]
    have htr : tr = before ++ [.report t (.abandoned pending.val)] := by
      simp [tr, before, passiveHardIcmpEntries, hab, List.append_assoc]
    have hqueue : queued inc.agreed (entries inc.log) = row.send_buffer.len.val :=
      TcpLayerTopHandshakeSynRecvEndNextListenSlot.queued_of_synRecvMax matched state sendMax
    have htake : before.take ((entries inc.log).length + 1) = entries inc.log ++ [.icmp t ie] := by
      have h1 : openingHardIcmpEntries t ie true reported =
          .icmp t ie :: (.wire (.closed t (.hardIcmp true)) ::
            if reported then [.report t (.icmp ie.ipv6 ie.type ie.code)] else []) := by
        cases reported <;> rfl
      simp only [before, h1, List.take_append, List.take_of_length_le (Nat.le_succ _),
        Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero]
    have hqBefore : queued inc.agreed (before.take ((entries inc.log).length + 1)) =
        row.send_buffer.len.val := by
      rw [htake, TcpLayerTopHandshakeSynRecvEndNextListenSlot.queued_append_nonSend inc.agreed
        (entries inc.log) [.icmp t ie] (by
          intro e he
          rw [List.mem_singleton] at he
          subst e
          exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩)]
      exact hqueue
    have hatClose : before[(entries inc.log).length + 1]? = some (.wire (.closed t (.hardIcmp true))) := by
      cases reported <;> simp [before, openingHardIcmpEntries]
    have hinResp : inResponse (before ++ [.report t (.abandoned pending.val)])
        ((entries inc.log).length + 1) before.length = true := by
      cases hrep : reported
      · have hlen : before.length = (entries inc.log).length + 2 := by
          simp [before, openingHardIcmpEntries, hrep]
        rw [hlen]
        exact inResponse_next _ _
      · have hlen : before.length = (entries inc.log).length + 3 := by
          simp [before, openingHardIcmpEntries, hrep]
        unfold inResponse
        simp only [hlen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨by omega, fun k hk => ?_⟩
        by_cases hle : k ≤ (entries inc.log).length + 1
        · exact Or.inl hle
        · have hkEq : k = (entries inc.log).length + 2 := by omega
          subst hkEq
          right
          have hget : (before ++ [.report t (.abandoned pending.val)])[(entries inc.log).length + 2]? =
              some (.report t (.icmp ie.ipv6 ie.type ie.code)) := by
            rw [List.getElem?_append_left (by omega)]
            simp [before, openingHardIcmpEntries, hrep]
          rw [hget]
          rfl
    have htimeBefore : ∀ e ∈ before, e.time ≤ t := by
      intro e he
      rcases List.mem_append.mp he with old | extra
      · exact times e old
      · exact Nat.le_of_eq (opening_hard_icmp_entries_quiet t ie true reported inc.pair e extra).1
    have hlast : ∀ i, i + 1 = before.length →
        (∀ x m, before[i]? ≠ some (.received x m)) ∧
        (∀ tc cc, before[i]? = some (.wire (.closed tc cc)) →
          cc ≠ .finished ∧ cc ≠ .timeWaitDone ∧ cc ≠ .timeout) ∧
        (∀ ti ie', before[i]? ≠ some (.icmp ti ie')) ∧
        (∀ te, before[i]? ≠ some (.timerExpired te)) := by
      intro i hi
      cases hrep : reported
      · have hlen : before.length = (entries inc.log).length + 2 := by
          simp [before, openingHardIcmpEntries, hrep]
        have hiEq : i = (entries inc.log).length + 1 := by omega
        subst hiEq
        have hget : before[(entries inc.log).length + 1]? = some (.wire (.closed t (.hardIcmp true))) := by
          simp [before, openingHardIcmpEntries, hrep]
        rw [hget]
        exact ⟨fun _ _ h => (by cases h),
          fun _ _ h => (by cases h; exact ⟨by decide, by decide, by decide⟩),
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
      · have hlen : before.length = (entries inc.log).length + 3 := by
          simp [before, openingHardIcmpEntries, hrep]
        have hiEq : i = (entries inc.log).length + 2 := by omega
        subst hiEq
        have hget : before[(entries inc.log).length + 2]? = some (.report t (.icmp ie.ipv6 ie.type ie.code)) := by
          simp [before, openingHardIcmpEntries, hrep]
        rw [hget]
        exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
          fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
    have htrace := TcpLayerTopHandshakeSynRecvEndNextListenSlot.endpointTrace_abandoned_wire_report
      t pending.val ((entries inc.log).length + 1) (.hardIcmp true) (Or.inl rfl)
      hatClose hinResp (hqBefore.symm ▸ pos)
      (hqBefore.symm ▸ TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
      htimeBefore hlast after0 noPend0
    have hnoPend := TcpLayerTopDataGeneralGoReactCong.noPending_snoc_reaction
      (e := .report t (.abandoned pending.val)) noPend0 rfl
    have hproj : proj tr = proj before := by
      rw [htr, TcpLayerTopDataRfc.proj_append]
      simp [proj, Entry.event?]
    rw [htr]
    exact ⟨htrace, hnoPend, by rw [← htr, hproj]; exact ended0, by rw [← htr, hproj]; exact owed0,
      by rw [← htr, hproj]; exact abort0⟩
  · have hab : passiveHardIcmpAbandon row = none := by
      simp [passiveHardIcmpAbandon, pos]
    have htr : tr = before := by
      simp [tr, before, passiveHardIcmpEntries, hab]
    rw [htr]
    exact ⟨after0, noPend0, ended0, owed0, abort0⟩

/-- The upward queue contains exactly the reports in the hard-error row after
either native settlement outcome. -/
theorem opening_hard_icmp_pending_reports {B E : Type} {l : List (CallsEv Msg)}
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (row after : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg) (passive : Bool)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (openingHardIcmpEntries t ie passive reported).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ next, pendingReports (l ++ logs) = some next ∧ next.Nodup ∧
        ∀ n r, (n, r) ∈ next ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports after) := by
  intro reported logs prs old nodup belongs
  have run : pendingReports (l ++ logs) = pendingReportsFrom prs logs := by
    unfold pendingReports at old ⊢
    rw [pendingReportsFrom_append, old]
    rfl
  by_cases enabled : row.settings.reports = .On
  · let rpt : conn.IcmpReport := ⟨true, v6, msg.kind, msg.code⟩
    let replacement : Report := .icmp v6 msg.kind.val msg.code.val
    have updated : after.reports = { row.reports with icmp := rpt, pending := true } := by
      rw [reports]
      simp [TcpEffect.icmpDisposition, enabled, rpt]
    have post : ∀ r, r ∈ rowPendingReports after ↔
        r = replacement ∨ (r ∈ rowPendingReports row ∧ ¬ ∃ v k c, r = .icmp v k c) := by
      intro r
      unfold rowPendingReports
      rw [updated]
      exact rowPendingReports_replace_icmp row rpt rfl r
    have unique : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
        (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) →
        (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 := by
      rintro r1 r2 h1 h2 ⟨v1, k1, c1, rfl⟩ ⟨v2, k2, c2, rfl⟩
      exact ((rowPendingReports_icmp row v1 k1 c1).mp (belongs _ |>.mp h1)).2.trans
        ((rowPendingReports_icmp row v2 k2 c2).mp (belongs _ |>.mp h2)).2.symm
    obtain ⟨noDup, member⟩ := upsertReport_icmp_spec prs nm v6 msg.kind.val msg.code.val nodup unique
    refine ⟨upsertReport prs nm replacement, ?_, noDup, ?_⟩
    · rw [run]
      simp [logs, reported, enabled, openingHardIcmpEntries, ipv6, kind, code, replacement,
        TcpLayerTopTimersTickCloseLog.closeEv, pendingReportsFrom, reportsStep]
    · intro n r
      rw [member, post]
      by_cases own : n = nm
      · subst n
        rw [belongs]
        simp [replacement]
      · simp [own]
  · have disabled : row.settings.reports = .Off := by
      cases h : row.settings.reports
      · rfl
      · exact (enabled h).elim
    have same : rowPendingReports after = rowPendingReports row := by
      unfold rowPendingReports
      rw [reports]
      simp [TcpEffect.icmpDisposition, disabled]
    refine ⟨prs, ?_, nodup, ?_⟩
    · rw [run]
      simp [logs, reported, disabled, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv,
        pendingReportsFrom, reportsStep]
    · intro n r
      rw [same]
      by_cases own : n = nm
      · subst n
        simpa using belongs r
      · simp [own]

theorem passive_hard_icmp_pending_reports {B E : Type} {l : List (CallsEv Msg)}
    (nm t : Nat) (p : Lookup.Pair AddressesRoutes.Address) (row after : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (ie : IcmpError Msg)
    (ipv6 : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val)
    (reports : after.reports = TcpLayerPassiveBackToListen.abandonedReports
      (TcpEffect.icmpDisposition row msg v6 .Hard).2.reports (UScalar.cast .U64 row.send_buffer.len))
    (prs : List (Nat × Report)) (old : pendingReports l = some prs)
    (nodup : prs.Nodup) (unique0 : TcpLayerTopCloseReports.NoDupSlot prs)
    (belongs : ∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) :
    let reported := match row.settings.reports with | .On => true | .Off => false
    let logs := (passiveHardIcmpEntries t ie reported (passiveHardIcmpAbandon row)).map
      (TcpLayerTopTimersTickCloseLog.closeEv nm p)
    ∃ next, pendingReports (l ++ logs) = some next ∧ next.Nodup ∧
      ∀ n r, (n, r) ∈ next ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
        (n = nm ∧ r ∈ rowPendingReports after) := by
  intro reported logs
  let noted := (TcpEffect.icmpDisposition row msg v6 .Hard).2
  have notedAb : noted.reports.abandoned = row.reports.abandoned := by
    cases hset : row.settings.reports <;> simp [noted, TcpEffect.icmpDisposition, hset]
  have guardIff : (UScalar.cast .U64 row.send_buffer.len > 0#u64) ↔ 0 < row.send_buffer.len.val := by
    change 0 < (UScalar.cast .U64 row.send_buffer.len).val ↔ _
    rw [TcpLayerScoreboard.cast_usize_u64]
  by_cases pos : 0 < row.send_buffer.len.val
  · obtain ⟨mid, midRun, midNodup, midMem⟩ :=
      opening_hard_icmp_pending_reports (l := l) nm t p row noted
        msg v6 ie true ipv6 kind code rfl prs old nodup belongs
    have midUnique : TcpLayerTopCloseReports.NoDupSlot mid := by
      have runEq : pendingReports (l ++ (openingHardIcmpEntries t ie true reported).map
          (TcpLayerTopTimersTickCloseLog.closeEv nm p)) =
          pendingReportsFrom prs ((openingHardIcmpEntries t ie true reported).map
            (TcpLayerTopTimersTickCloseLog.closeEv nm p)) := by
        unfold pendingReports at old ⊢; rw [pendingReportsFrom_append, old]; rfl
      rw [runEq] at midRun
      cases hset : row.settings.reports
      · simp [reported, hset, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv,
          pendingReportsFrom, reportsStep] at midRun
        subst midRun; exact unique0
      · simp [reported, hset, openingHardIcmpEntries, TcpLayerTopTimersTickCloseLog.closeEv,
          pendingReportsFrom, reportsStep] at midRun
        subst midRun; exact TcpLayerTopCloseReports.noDupSlot_upsert unique0 nm _
    let amt := core.num.U64.saturating_add row.reports.abandoned (UScalar.cast .U64 row.send_buffer.len)
    have amtPos : 0 < amt.val := Nat.lt_of_lt_of_le pos
      (TcpLayerTopHandshakeSynRecvEndNextListenSlot.abandoned_total_covers_queue row)
    have repEq : after.reports = { noted.reports with abandoned := amt, pending := true } := by
      rw [reports]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [guardIff.mpr pos, ↓reduceIte, amt]
      change { noted.reports with
        abandoned := core.num.U64.saturating_add noted.reports.abandoned
          (UScalar.cast .U64 row.send_buffer.len), pending := true } = _
      rw [notedAb]
    have logsEq : logs = (openingHardIcmpEntries t ie true reported).map
        (TcpLayerTopTimersTickCloseLog.closeEv nm p) ++ [.queueReport nm t (.abandoned amt.val)] := by
      simp [logs, passiveHardIcmpEntries, passiveHardIcmpAbandon, pos, amt,
        TcpLayerTopTimersTickCloseLog.closeEv]
    rw [logsEq]
    exact TcpLayerTopHandshakeSynRecvEndNextListenSlot.pendingReports_append_abandoned
      nm t noted after amt amtPos repEq prs mid midRun midNodup midUnique midMem
  · have hab : passiveHardIcmpAbandon row = none := by simp [passiveHardIcmpAbandon, pos]
    have logsEq : logs = (openingHardIcmpEntries t ie true reported).map
        (TcpLayerTopTimersTickCloseLog.closeEv nm p) := by
      simp [logs, passiveHardIcmpEntries, hab]
    have repEq : after.reports = noted.reports := by
      rw [reports]; unfold TcpLayerPassiveBackToListen.abandonedReports
      simp only [show ¬ (UScalar.cast .U64 row.send_buffer.len > 0#u64) from
        fun h => pos (guardIff.mp h), ↓reduceIte]
      rfl
    rw [logsEq]
    exact opening_hard_icmp_pending_reports (l := l) nm t p row after
      msg v6 ie true ipv6 kind code repEq prs old nodup belongs

#print axioms passive_hard_icmp_listen_slot_inv

/-- The blocked listener writeback closes a drained row without dropping its reports. -/
theorem passive_hard_icmp_closed_slot_inv {M B E W O : Type}
    {mem : memory.Memory M B E W O} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {slot : Usize}
    {clk : U64} {ro ao ro' ao' : Bool} {row after : conn.Conn B E}
    (old : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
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
    TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs' l' clk ro' ao' slot after := by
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
    old (old.slot_wf.connected tuple).window_limit rfl old.row_now_le noReport noAdvice cold rfl rfl rfl rfl
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared recvWf)
    (TcpLayerTopTimersTickCloseRow.ringWf_cleared sendWf) sack
    (TcpLayerTopTimersTickCloseRow.runsInv_cleared _ _ _ _) rfl rfl rfl (Nat.zero_le _)
    rfl rfl rfl rfl rfl rfl rfl rfl deferred rfl rfl rfl rfl rfl rfl

end PassiveHardError
end TcpLayerTopHandshakeArriveIcmpEnd
