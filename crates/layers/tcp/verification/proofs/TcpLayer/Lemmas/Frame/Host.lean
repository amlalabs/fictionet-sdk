import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.SendsCovered
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.Tag

/-! # The TCP invariant across a host step that changes one row slot

A host step that changes one slot: slot `at_` holds `row` before the step and
`row'` after it, every other slot and the slot count are as they were, the last
log `inc` of the slot's record becomes `inc2` (same start, pair, carried
arrival and agreement), and the call log grows by events `evs` whose host
events are non-OPEN events of that record (`QuietOf`). `SlotStep` gathers these
facts. From them:

* `slot_at`, `slot_after`, `slot_before`: the slots after the step against
  those before;
* `names_after`: the step adds no record name;
* `match_other`: every other row's `RowMatchesInc` survives the events;
* `active_after`: an active row after the step is `row'` with `inc2`, or an
  active row from before;
* `mem_cs'`: a log of a record after the step is a log from before, or `inc2`;
* `ChangedPairs`: the clauses of `RowsInv` over two slots, for the pairs with
  `at_`; `changedPairs_of_same` gives them when `row'` keeps the ends and the
  state of `row`.

`TcpLayerTopFrameHostRows` (below) and `TcpLayerTopFrameHostDue` carry `RowsInv`,
`NotBeforeInv` and `DueInv` across the step from the clauses of the changed
slot alone.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

/-- `RowMatchesInc` reads no `owes`. -/
theorem rowMatchesInc_owes {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (ow : Bool)
    (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l nm { row with owes := ow } inc := by
  refine TcpLayerTopFrame.rowMatchesInc_row_frame (fun _ p _ => ?_) h
  have same := p.same_refl row
  cases p <;> exact same

variable {M Bf Rn Rw Ow : Type}

/-- A host step that changes slot `at_` from `row` to `row'`, the last log of its
record from `inc` to `inc2`, and logs the call events `evs` at time `tq`. -/
structure SlotStep (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s s' : Tcp M Bf Rn Rw Ow)
    (cs cs' : Nat → List (Inc Msg)) (l evs : List (CallsEv Msg)) (tq : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg))
    (inc inc2 : Inc Msg) : Prop where
  slot : SlotSome mem s at_ row
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row')
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  generation_eq : row'.generation = row.generation
  host_generation : s'.generation = s.generation := by first | rfl | assumption
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  cs'_nm : cs' (slotRecordId at_ row) = init ++ [inc2]
  cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n
  start_eq : inc2.start = inc.start
  pair_eq : inc2.pair = inc.pair
  carried_eq : inc2.carried = inc.carried
  agreed_eq : inc2.agreed = inc.agreed
  match0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  quiet : ∀ h0 ∈ toHostLog evs, QuietOf (slotRecordId at_ row) tq h0
  clk_le : s.clock.val ≤ s'.clock.val
  reports_owed : s.reports_owed = true → s'.reports_owed = true

/-- The clause of `RowsInv` over two slots (`unique_tcb`) for the pairs of
slot `at_`, holding `row'` on host `s'`, with another slot. -/
structure ChangedPairs (mem : memory.Memory M Bf Rn Rw Ow)
    (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row' : conn.Conn Bf Rn) : Prop where
  unique_tcb : ∀ j r2, at_ ≠ j → SlotSome mem s' j r2 →
    HasFourTuple row'.state → HasFourTuple r2.state → row'.ends ≠ r2.ends

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem recordId_eq (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    slotRecordId at_ row' = slotRecordId at_ row := by
  unfold slotRecordId; rw [H.generation_eq]

theorem slot_at (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    SlotSome mem s' at_ row' := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem slot_after (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s' i r0) :
    (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem slot_before (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s i r0) :
    (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

/-- Another slot after the step held the same row before it. -/
theorem slot_other_before (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {j : Usize} {r0 : conn.Conn Bf Rn} (hj : at_ ≠ j) (hs : SlotSome mem s' j r0) :
    SlotSome mem s j r0 :=
  ((slot_after H j r0 hs).resolve_left (fun h0 => hj h0.1.symm)).2

theorem other_id_ne (i : Usize) (r0 : conn.Conn Bf Rn) (hi : i ≠ at_) :
    slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

theorem names_after (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (n : Nat) : n ∈ names (toHostLog (l ++ evs)) ↔ n ∈ names (toHostLog l) := by
  rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
  constructor
  · rintro (hn | hn)
    · exact hn
    · rw [names_of_quiet H.quiet n hn]; exact H.match0.in_names
  · exact Or.inl

theorem match_other (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg) (hi : i ≠ at_)
    (hm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId i r0) r0 inc0 := by
  have hne_n : slotRecordId i r0 ≠ slotRecordId at_ row := other_id_ne i r0 hi
  exact { hm0 with
    in_names := (names_after H _).mpr hm0.in_names
    listen_sync := fun hlis => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
      refine ⟨h1, h2, h3, ?_, h5, ?_⟩
      · rw [toHostLog_append, awaitsAt_append_quiet H.quiet]; exact h4
      · rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append,
          subLog_of_quiet_ne H.quiet hne_n, List.append_nil]
        exact h6
    passive_binding_sync := by rw [toHostLog_append, awaitsAt_append_quiet H.quiet]; exact hm0.passive_binding_sync
    syn_recv_listen_carried := fun received passive => by
      have carried := hm0.syn_recv_listen_carried received passive
      rw [toHostLog_append, awaitsAt_append_quiet H.quiet]
      exact carried }

theorem getLast_at (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
  rw [recordId_eq H, H.cs'_nm]; simp

/-- A log of a record after the step is a log of that record from before the step,
or the changed record's new last log `inc2`. -/
theorem mem_cs' (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {nm0 : Nat} {inc0 : Inc Msg} (hinc0 : inc0 ∈ cs' nm0) :
    (nm0 = slotRecordId at_ row ∧ inc0 ∈ init) ∨ (nm0 = slotRecordId at_ row ∧ inc0 = inc2) ∨
      (nm0 ≠ slotRecordId at_ row ∧ inc0 ∈ cs nm0) := by
  by_cases heq : nm0 = slotRecordId at_ row
  · subst heq
    rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
    rcases hinc0 with hp | rfl
    · exact Or.inl ⟨rfl, hp⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [H.cs'_other nm0 heq] at hinc0
    exact Or.inr (Or.inr ⟨heq, hinc0⟩)

theorem mem_init (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {inc0 : Inc Msg} (hp : inc0 ∈ init) : inc0 ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; exact List.mem_append_left _ hp

theorem inc_mem (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    inc ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; simp

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem match_of_last {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
  have wf := hRows.slot_wf i r0 hs
  cases state : r0.state with
  | Closed => exact absurd state hne
  | Listen =>
    obtain ⟨_, actual, last, matched, _⟩ := wf.listener state
    rw [last] at hgl
    cases Option.some.inj hgl
    exact matched
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have full : HasFourTuple r0.state := by rw [state]; trivial
    obtain ⟨actual, last, matched, _⟩ := (wf.connected full).matched
    rw [last] at hgl
    cases Option.some.inj hgl
    exact matched

theorem active_after {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg)
    (ha : ActiveRowInc deviceMtu mem laws s' cs' (l ++ evs) i r0 inc0) :
    (i = at_ ∧ r0 = row' ∧ inc0 = inc2) ∨ (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0) := by
  rcases slot_after H i r0 ha.1 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
  · left
    have hgl := ha.2.2.1
    rw [getLast_at H] at hgl
    exact ⟨rfl, rfl, (Option.some.inj hgl).symm⟩
  · right
    have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
      H.cs'_other _ (other_id_ne i r0 hne_i)
    have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
      rw [← hcs_eq]; exact ha.2.2.1
    exact ⟨hne_i, hs, ha.2.1, hgl, match_of_last hRows hs ha.2.1 hgl⟩

/-- The changed slot before the step, from the changed slot after it being active. -/
theorem active_before (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hne : row.state ≠ .Closed) : ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
  ⟨H.slot, hne, by rw [H.cs_nm]; simp, H.match0⟩

/-- `ChangedPairs` when the changed row keeps the ends and the state. -/
theorem changedPairs_of_same {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hends : row'.ends = row.ends) (hstate : row'.state = row.state) :
    ChangedPairs mem s' at_ row' where
  unique_tcb := fun j r2 hj hs2 hf1 hf2 => by
    rw [hends]
    exact hRows.unique_tcb at_ j row r2 hj H.slot (slot_other_before H hj hs2)
      (by rw [← hstate]; exact hf1) hf2

end

end TcpLayerTopFrameHost


/-! ## `RowsInv` across the step (namespace `TcpLayerTopFrameHostRows`)

`ChangedRows` is every clause of `RowsInv` that reads slot `at_` alone, taken
at host `s'`, logs `cs'` and call log `l'` with the slot holding `row'`, and
every clause over the logs of one record taken at the record's new last log
`inc2` (`reopen_saved_sync` and `closed_inc_ended` at `inc2` too).

* `rowsInv_after`: across a `SlotStep`, `RowsInv` holds after the step given
  `ChangedRows` and `ChangedPairs` of the changed slot, the host's reading of the
  new logs and the clock invariant after the step. Every other slot and record
  keeps its clauses from before the step; `gen_mono` holds as the host's
  generation and the names given are unchanged.
* `changedRows_now_owes`: `ChangedRows` for a row that changes only its clock
  `now` (forward) and `owes`, from `RowsInv` before the step, the row's match
  against `inc2` and the record's SYN window options after the step.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataRelOnTime
open TcpLayerTopFrameHost

set_option autoImplicit false

namespace TcpLayerTopFrameHostRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The clauses of `RowsInv` for slot `at_` holding `row'` on host `s'`, logs `cs'`
and call log `l'`, and for the record's last log `inc2`. -/
structure ChangedRows (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' : Tcp M Bf Rn Rw Ow) (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg))
    (at_ : Usize) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg)
    : Prop extends RowClauses laws (config.places (slotRecordId at_ row')) key row' where
  reopen_no_syn_data : ∀ y m, (inc2.start = .reopened ∧
    inc2.carried.getLast? = some (.entry (.received y m))) →
    y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : TcpProtoSpec.nextStart inc2.toConn = .listen →
    TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc2.agreed inc2.log)) = []
  all_syns_ws : TcpProtoSpec.crossingSyns inc2.proto = false →
    ∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty
  slot_wf : RowSlotWf deviceMtu laws (config.places (slotRecordId at_ row')) (cs' (slotRecordId at_ row')).getLast? l'
    (slotRecordId at_ row') row'
  closed_inc_ended : ¬ ActiveRowOwns deviceMtu mem laws s' l' (slotRecordId at_ row') inc2 →
    TcpLayerTopTimersTickLogParts.ClosedIncOk config key cookieKey deviceMtu l' (slotRecordId at_ row') inc2
  reopen_saved_sync : ActiveRowInc deviceMtu mem laws s' cs' l' at_ row' inc2 →
    row'.reopen.from_tw = true →
    row'.state = .SynReceived ∧ row'.opened = conn.Opened.Passive ∧ ReopenSeatIss row'

/-- A log that has not ended does not hand its record back to LISTEN. -/
theorem nextStart_ne_listen (c : Inc Msg) (hend : ended c.proto = false) :
    nextStart c.toConn ≠ .listen := by
  intro next
  cases last : c.proto.getLast? with
  | none => simp [nextStart, last] at next
  | some event =>
    cases event with
    | received received =>
      have action : received.d.action = .toListen := by
        by_contra other
        by_cases reopen : received.d.action = .reopen <;>
          simp [nextStart, last, other, reopen] at next
      obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
      have live := hend
      rw [shape] at live
      unfold ended at live
      rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append] at live
      simp [action] at live
    | closed time cause =>
      obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
      have live := hend
      rw [shape, TcpLayerTopHandshakeReclaim.ended_snoc_closed] at live
      cases live
    | _ => simp [nextStart, last] at next

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem rowsInv_after_handoff
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ evs))
    (C : ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) at_ row' inc2)
    (P : ChangedPairs mem s' at_ row')
    (live : row.state ≠ .Closed)
    (retainedReopen : row'.state ≠ .Closed → row'.reopen.from_tw = true → row'.reopen.from_tw = row.reopen.from_tw)
    (missingIssReopen : row'.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      row'.reopen = row.reopen)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ toHostLog evs → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (way : HostOneWay inc.proto (toHostLog evs) := by
      first | exact Or.inl rfl | assumption)
    (grows : TimerRunsWhileKept cs' l → TimerRunsWhileKept cs' (l ++ evs) := by first | exact (·.append) | assumption) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) := by
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ evs)), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (names_after H nm0).mp hnm0
    rcases mem_cs' H hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 (mem_init H hp) y m0 hcar
    · exact C.reopen_no_syn_data y m0 hcar
    · exact hRows.reopen_no_syn_data _ hnm_l inc0 hold y m0 hcar
  have listenClean : ∀ nm0 ∈ names (toHostLog (l ++ evs)), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 named inc0 member next
    have hnm_l := (names_after H nm0).mp named
    rcases mem_cs' H member with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.listen_start_clean _ hnm_l inc0 (mem_init H hp) next
    · exact C.listen_start_clean next
    · exact hRows.listen_start_clean _ hnm_l inc0 hold next
  let nm := slotRecordId at_ row
  let suffix := toHostLog evs
  let tail := (subLog nm suffix).map Tagged.ev
  have hread := hR.1 nm H.match0.in_names
  have hgrown := hR'.1 nm ((names_after H nm).mpr H.match0.in_names)
  have ownAppend : inc2.own = inc.own ++ tail := by
    have appended := hgrown.ownEvents
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.map_append,
      hread.ownEvents, H.cs_nm, H.cs'_nm] at appended
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at appended
    exact List.append_cancel_left appended.symm
  have extendEq : inc2 = TcpLayerTopTimersTickReads.extendMany inc tail := by
    have pair := H.pair_eq
    have start := H.start_eq
    have agreed := H.agreed_eq
    have carried := H.carried_eq
    cases inc with
    | mk old oldPair =>
      cases inc2 with
      | mk next nextPair =>
        have toConn : next = { old with own := old.own ++ tail } := by
          cases next
          cases old
          cases start
          cases agreed
          cases carried
          cases ownAppend
          rfl
        change Inc.mk next nextPair = Inc.mk { old with own := old.own ++ tail } oldPair
        exact congrArg₂ Inc.mk toConn pair
  have protoAppend : inc2.proto = inc.proto ++ proj (entries tail) := by
    rw [extendEq]
    change proj (entries (TcpLayerTopTimersTickReads.extendMany inc tail).log) = _
    rw [TcpLayerTopTimersTickReads.extendMany_log, Uniq.entries_append, Uniq.proj_append]
    rfl
  have length : (subLog nm (toHostLog l)).length = TcpLayerTopRecoverable.total init + inc.own.length := by
    have flattened := congrArg List.length hread.ownEvents
    rw [H.cs_nm] at flattened
    simpa [TcpLayerTopRecoverable.total] using flattened
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases selected : n = nm
    · subst n
      rw [H.cs'_nm, H.cs_nm, extendEq]
      apply TcpLayerTopTimersTickReads.current_key_extendMany
      rw [← length]
      exact TcpLayerTopRecoverable.subLog_take_length_le nm (toHostLog l) i
    · rw [H.cs'_other n selected]
  have recordFrame (i n : Nat) :
      recordAt cs' ((toHostLog l).take i) n = recordAt cs ((toHostLog l).take i) n :=
    TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ evs)) := by
    rw [toHostLog_append]
    exact TcpLayerTopFrameToListen.handOffsComplete_append_safe hRows.handOffs_complete ordinary
  have priorEnded : ∀ c ∈ init, ended c.proto = true :=
    Uniq.ended_of_mem_init_linked init inc (by rw [← H.cs_nm]; exact hread.2.1)
  have oldLast : inc ∉ init := fun member =>
    Bool.false_ne_true (H.match0.not_ended.symm.trans (priorEnded inc member))
  have recipient : ∀ j r c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ evs) j r c →
      r.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ evs)) cs' (slotRecordId j r) c = true := by
    intro j r c active reopen
    rw [toHostLog_append]
    rcases active_after H hRows j r c active with ⟨sameIndex, sameRow, sameInc⟩ | ⟨different, old⟩
    · subst j
      subst r
      subst c
      rw [recordId_eq H]
      obtain ⟨_, rowLive, _, matchNew⟩ := active
      have newLast : inc2 ∉ init := fun member =>
        Bool.false_ne_true (matchNew.not_ended.symm.trans (priorEnded inc2 member))
      apply TcpLayerTopRecoverable.hostHandedOff_append_extend_last
        H.cs_nm H.cs'_nm oldLast newLast H.carried_eq H.agreed_eq H.pair_eq ownAppend currentFrame recordFrame
      exact hRows.handoff_recipient at_ row inc (active_before H live) ((retainedReopen rowLive reopen) ▸ reopen)
    · have same := H.cs'_other (slotRecordId j r) (other_id_ne j r different)
      rw [hostHandedOff_append_same same
        (fun i donor close t _ got closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hRows.handOffs_complete ordinary i donor close t got closes)
        (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
        (fun i _ n _ => congrArg (·.listening) (recordFrame i n))
        c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
      exact hRows.handoff_recipient j r c old reopen
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ evs) := by
    refine TcpLayerTopRecoverable.handoffIsnFloor_append_cases hRows.handoff_isn_floor
      hRows.handOffs_complete (toHostLog_append l evs) (fun i n _ _ _ _ => currentFrame i n) ?_ ?_
    · intro j r c active i donor x time y close closed paired chosen missing
      let k := (subLog (slotRecordId j r) ((toHostLog l).take (i + 1))).length
      have bound : k < (subLog (slotRecordId j r) (toHostLog l)).length :=
        TcpLayerTopRecoverable.subLog_take_length_lt_of_conn paired
      change incAt (cs' (slotRecordId j r)) k = some c at chosen
      rcases active_after H hRows j r c active with ⟨sameIndex, sameRow, sameInc⟩ | ⟨different, old⟩
      · subst j
        subst r
        subst c
        obtain ⟨_, rowLive, _, matchNew⟩ := active
        have newLast : inc2 ∉ init := fun member =>
          Bool.false_ne_true (matchNew.not_ended.symm.trans (priorEnded inc2 member))
        rw [recordId_eq H, length] at bound
        rw [recordId_eq H, H.cs'_nm,
          TcpLayerTopRecoverable.incAt_snoc_of_lt init inc2 k (by rw [ownAppend, List.length_append]; omega)] at chosen
        have beyond : ¬ k < TcpLayerTopRecoverable.total init := by
          intro early
          rw [ite_eq_left early] at chosen
          exact newLast (incAt_mem init k inc2 chosen)
        have oldRead : incAt (cs nm) k = some inc := by
          rw [H.cs_nm, TcpLayerTopRecoverable.incAt_snoc_of_lt init inc k bound, ite_eq_right beyond]
        refine ⟨at_, row, inc, active_before H live, recordId_eq H, missingIssReopen rowLive missing, ?_, oldRead⟩
        intro missing
        rw [H.agreed_eq, protoAppend] at missing
        revert missing
        induction proj (entries tail) using List.reverseRecOn with
        | nil =>
          intro missing
          simpa only [List.append_nil] using missing
        | append_singleton rest event ih =>
          intro missing
          rw [← List.append_assoc] at missing
          exact ih (TcpProtoSpec.SendStream.iss_none_before missing)
      · rw [H.cs'_other (slotRecordId j r) (other_id_ne j r different)] at chosen
        exact ⟨j, r, c, old, rfl, rfl, id, chosen⟩
    · intro i after donor x t _ _ _ _ _ close closed
      rw [toHostLog_append, List.getElem?_append_right after] at close
      exact (ordinary donor x t (List.mem_of_getElem? close) closed).elim
  refine hRows.keep (gen := H.host_generation) (complete := complete) (recipient := recipient) (floor := floor)
    (paws := hRows.paws_used.last (fun n => (names_after H n).mp) H.cs_nm H.cs'_nm
      (fun n ne _ => H.cs'_other n ne) H.agreed_eq)
    (sends := TcpLayerTopFrameSends.sendsCovered_step hRows.sends_covered hR' H.match0 live
      (fun n => (names_after H n).mp) H.cs_nm H.cs'_nm (fun n ne _ => H.cs'_other n ne) H.agreed_eq
      protoAppend (way.record nm))
    (kept := grows (hRows.timers_kept.records_key currentFrame))
    (firsts := hRows.first_values.last (fun n => (names_after H n).mp) H.cs_nm H.cs'_nm
      (fun n ne _ => H.cs'_other n ne) fun old => by
        rw [H.agreed_eq, protoAppend]; exact (way.record nm).takesFirst old)
    (fun _ hnm => (names_after H _).mp hnm)
    { count_ok := ?_, rows := ?_, reopen_no_syn_data := hreop_clean',
      listen_start_clean := listenClean, all_syns_ws := ?_, slot_wf := ?_,
      closed_inc_ended := ?_,
      ungiven_places := hRows.ungiven_places.of_slot H.slot (.inl H.generation_eq)
        (fun j r hs => (slot_after H j r hs).imp_left (.imp .symm .symm))
        (H.host_generation.ge),
      unique_tcb := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [H.count]; exact hc, hle⟩
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.toRowClauses
    · exact hRows.rows i r0 hs
  · intro nm0 hnm0 inc0 hinc0 hcr
    have hnm_l := (names_after H nm0).mp hnm0
    rcases mem_cs' H hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨_, hold⟩
    · exact hRows.all_syns_ws _ hnm_l inc0 (mem_init H hp) hcr
    · exact C.all_syns_ws hcr
    · exact hRows.all_syns_ws _ hnm_l inc0 hold hcr
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
    · exact C.slot_wf
    · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        H.cs'_other _ (other_id_ne i r0 hne_i)
      have a1 := (hRows.slot_wf i r0 hs).recv_ring
      have a2 := (hRows.slot_wf i r0 hs).send_ring
      have a3 := (hRows.slot_wf i r0 hs).recv_storage
      have a4 := (hRows.slot_wf i r0 hs).send_storage
      have a5 := (hRows.slot_wf i r0 hs).early_rows
      have a6 := (hRows.slot_wf i r0 hs).sacked_rows
      have a7 := (hRows.slot_wf i r0 hs).sack_board
      have a8 := (hRows.slot_wf i r0 hs).early_runs
      have a9 := (hRows.slot_wf i r0 hs).ack_delay_le
      have a10 := (hRows.slot_wf i r0 hs).challenge_le
      have a11 := (hRows.slot_wf i r0 hs).keep_alive_ms_ok
      have a12 := (hRows.slot_wf i r0 hs).user_timeout_ms_ok
      have a13 := (hRows.slot_wf i r0 hs).idle_off_iff
      have hli := (hRows.slot_wf i r0 hs).listener
      have hft0 := (hRows.slot_wf i r0 hs).connected
      refine { (hRows.slot_wf i r0 hs) with
          listener := fun hl => ?_
          connected := fun hf => ?_ }
      · obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hli hl
        exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, match_other H i r0 inc0 hne_i hm0, hg⟩
      · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, inc0, hgl, hm0, hg⟩ := hft0 hf
        exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
          f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, inc0, by rw [hcs_eq]; exact hgl,
          match_other H i r0 inc0 hne_i hm0, hg⟩
  · intro nm0 hnm0 inc0 hinc0 hno
    have hnm_l := (names_after H nm0).mp hnm0
    rcases mem_cs' H hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨hne_nm, hold⟩
    · -- An earlier log of the changed record has ended, so no row matches it.
      have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l (slotRecordId at_ row) inc0 := by
        rintro ⟨_, _, _, _, _, hm0⟩
        have hlk := (hR.1 _ H.match0.in_names).2.1
        rw [H.cs_nm] at hlk
        have hend := linked_init_ended hlk inc0 hp
        rw [hm0.not_ended] at hend; cases hend
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended _ hnm_l inc0 (mem_init H hp) hno_l
      exact ⟨hend, hunt,
        closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' listenClean hnm0 hinc0 hend⟩
    · rw [← recordId_eq H] at hno ⊢
      exact C.closed_inc_ended hno
    · have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        rcases slot_before H i r0 hs with ⟨rfl, rfl⟩ | ⟨hi, hs'⟩
        · exact hne_nm hnm_i.symm
        · subst hnm_i
          exact hno ⟨i, r0, hs', hne0, rfl, match_other H i r0 inc0 hi hm0⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hold hno_l
      exact ⟨hend, hunt,
        closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' listenClean hnm0 hinc0 hend⟩
  · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
    rcases slot_after H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · exact P.unique_tcb j r2 hne_ij hs2 hf1 hf2
    · rcases slot_after H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact fun he => P.unique_tcb i r1 (Ne.symm hne_ij) hs1 hf2 hf1 he.symm
      · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
  · intro i r0 inc0 hact_i hftw
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨hne_i, hact0⟩
    · exact C.reopen_saved_sync hact_i hftw
    · exact hRows.reopen_saved_sync i r0 inc0 hact0 hftw

theorem rowsInv_after
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ evs))
    (C : ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) at_ row' inc2)
    (P : ChangedPairs mem s' at_ row')
    (live : row.state ≠ .Closed)
    (stillReopen : row'.state ≠ .Closed → row'.reopen = row.reopen)
    (ordinary : ∀ n x t, HostEv.conn n x ∈ toHostLog evs → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (way : HostOneWay inc.proto (toHostLog evs) := by
      first | exact Or.inl rfl | assumption)
    (grows : TimerRunsWhileKept cs' l → TimerRunsWhileKept cs' (l ++ evs) := by first | exact (·.append) | assumption) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) :=
  rowsInv_after_handoff H hR hRows hR' hclk' C P live
    (fun rowLive _ => congrArg conn.ReopenState.from_tw (stillReopen rowLive))
    (fun rowLive _ => stillReopen rowLive) ordinary way grows

/-- `ChangedRows` for a row that changes only its clock `now` (forward) and `owes`:
every slot clause reads neither or holds for a later clock, the record's earlier
reopen arrival is unchanged, and the row matches `inc2`. -/
theorem changedRows_now_owes {n' : U64} {ow : Bool}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row { row with now := n', owes := ow }
      init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hlive : row.state ≠ .Closed)
    (hnow : row.now.val ≤ n'.val)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row)
      { row with now := n', owes := ow } inc2)
    (hsyns : TcpProtoSpec.crossingSyns inc2.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) :
    ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ evs) at_ { row with now := n', owes := ow } inc2 := by
  have hwf := hRows.slot_wf at_ row H.slot
  refine
    { cold_mask_sound := hRows.cold_mask_sound at_ row H.slot
      live_no_reset := hRows.live_no_reset at_ row H.slot
      live_no_close_report := hRows.live_no_close_report at_ row H.slot
      est_fin_none := hRows.est_fin_none at_ row H.slot
      est_recv_fin := hRows.est_recv_fin at_ row H.slot
      closed_fin_none := hRows.closed_fin_none at_ row H.slot
      iss_lt := hRows.iss_lt at_ row H.slot
      rx_shift_eq := hRows.rx_shift_eq at_ row H.slot
      retrans_limits_wf := hRows.retrans_limits_wf at_ row H.slot
      next_rtt_default := hRows.next_rtt_default at_ row H.slot
      syn_una_iss_sync := hRows.syn_una_iss_sync at_ row H.slot
      ts_offset_sync := hRows.ts_offset_sync at_ row H.slot
      receive_shift_sync := hRows.receive_shift_sync at_ row H.slot
      pre_sync_clean := hRows.pre_sync_clean at_ row H.slot
      send_max_le_buf := hRows.send_max_le_buf at_ row H.slot
      reopen_no_syn_data := fun y m0 hcar =>
        hRows.reopen_no_syn_data _ H.match0.in_names inc (inc_mem H) y m0
          (by rw [← H.start_eq, ← H.carried_eq]; exact hcar)
      listen_start_clean := fun next => (nextStart_ne_listen _ hmatch'.not_ended next).elim
      all_syns_ws := hsyns
      slot_wf := ?_
      closed_inc_ended := fun hno => (hno ⟨at_, _, slot_at H, hlive, rfl, hmatch'⟩).elim
      reopen_saved_sync := ?_ }
  · refine { hwf with
        closed := fun hc => (hlive hc).elim
        listener := fun hl => ?_
        connected := fun hf => ?_ }
    · obtain ⟨hwk, -, -, -, hg⟩ := hwf.listener hl
      exact ⟨hwk, inc2, getLast_at H, hmatch', hg⟩
    · have w := hwf.connected hf
      obtain ⟨-, -, -, hg⟩ := w.matched
      exact { w with
        keep_alive_from := le_trans w.keep_alive_from hnow
        una_since := le_trans w.una_since hnow
        retry_since := le_trans w.retry_since hnow
        last_heard := le_trans w.last_heard hnow
        probe_since := w.probe_since.imp_right (fun hp => le_trans hp hnow)
        matched := ⟨inc2, getLast_at H, hmatch', hg⟩ }
  · intro _ hftw
    obtain ⟨state, opened, seat⟩ := hRows.reopen_saved_sync at_ row inc (active_before H hlive) hftw
    exact ⟨state, opened, by reopen_seat seat⟩

end

end TcpLayerTopFrameHostRows
