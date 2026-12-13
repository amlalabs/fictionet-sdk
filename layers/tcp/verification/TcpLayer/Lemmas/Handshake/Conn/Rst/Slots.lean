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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 (`Handshake`): the slots around a bad ACK and its queued reset

A SYN-SENT or SYN-RECEIVED row in slot `at_` takes a bad ACK (RFC 9293
§3.10.7.3 / §3.10.7.4); the Rust leaves the row as it was but for `owes`
(`{ row with owes := ow }`) and queues the reset on the host. `ConnRstStep`
gathers what the step says about the slots, the record's logs and the one new
call-layer event `ev`, whose host events are non-OPEN events of the row's
record (`QuietOf`). From it:

* `slot_after` / `slot_before`: the slots of the host after the step against
  those before;
* `names_after`: the step adds no record name;
* `match_other`: every other row's `RowMatchesInc` survives the event;
* `active_after`: an active row after the step is the changed row with its
  record's new last log, or an active row from before;
* `rowMatchesInc_owes`: `RowMatchesInc` does not read `owes`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeConnRstSlots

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
  cases h
  constructor <;> assumption

variable {M Bf Rn Rw Ow : Type}

/-- The slots and the record's logs before and after a bad ACK on slot `at_`
and the call-layer event `ev` it logs at time `tq`. -/
structure ConnRstStep (deviceMtu : Aeneas.Std.U32) (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s s' : Tcp M Bf Rn Rw Ow)
    (cs cs' : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (ev : CallsEv Msg) (tq : Nat)
    (at_ : Usize) (row : conn.Conn Bf Rn) (ow : Bool) (init : List (Inc Msg))
    (inc inc2 : Inc Msg) : Prop where
  slot : SlotSome mem s at_ row
  syn : row.state = .SynSent ∨ row.state = .SynReceived
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  cs'_nm : cs' (slotRecordId at_ row) = init ++ [inc2]
  cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n
  match0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  match' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId at_ row) row inc2
  quiet : ∀ h0 ∈ toHostLog [ev], QuietOf (slotRecordId at_ row) tq h0
  clk_le : s.clock.val ≤ s'.clock.val
  reports_owed : s'.reports_owed = s.reports_owed
  host_generation : s'.generation = s.generation := by first | rfl | assumption
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
    ok (some { row with owes := ow })
  owes_mono : row.owes = true → ow = true
  start_eq : inc2.start = inc.start
  pair_eq : inc2.pair = inc.pair
  carried_eq : inc2.carried = inc.carried
  agreed_eq : inc2.agreed = inc.agreed
  owed_eq : owedReplies inc2.agreed inc2.proto = owedReplies inc.agreed inc.proto
  snd_eq : sndState inc2.agreed inc2.proto = sndState inc.agreed inc.proto
  proto_ext : ∃ x tx, x.d.action ≠ .process ∧ inc2.proto = inc.proto ++ [.received x, .sent tx]
  /-- The record's last log grows by the bad ACK and the reset that answers it. -/
  log_ext : ∃ x m tx more, tx.seg.header.flags.rst = true ∧
    entries inc2.log = entries inc.log ++ [.received x m, .sent tx more]
  syns : TcpProtoSpec.crossingSyns inc2.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc2.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {ev : CallsEv Msg} {tq : Nat} {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem ft (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    HasFourTuple row.state := by
  rcases H.syn with h | h <;> rw [h] <;> trivial

theorem not_closed (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    row.state ≠ .Closed := by
  rcases H.syn with h | h <;> rw [h] <;> intro h0 <;> cases h0

theorem not_listen (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    row.state ≠ .Listen := by
  rcases H.syn with h | h <;> rw [h] <;> intro h0 <;> cases h0

theorem not_tw (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    row.state ≠ .TimeWait := by
  rcases H.syn with h | h <;> rw [h] <;> intro h0 <;> cases h0

theorem slot_at (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    SlotSome mem s' at_ { row with owes := ow } := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem slot_after (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s' i r0) :
    (i = at_ ∧ r0 = { row with owes := ow }) ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem slot_before (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s i r0) :
    (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

theorem other_id_ne (i : Usize) (r0 : conn.Conn Bf Rn) (hi : i ≠ at_) :
    slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

theorem names_after (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (n : Nat) : n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
  rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
  constructor
  · rintro (hn | hn)
    · exact hn
    · rw [names_of_quiet H.quiet n hn]; exact H.match0.in_names
  · exact Or.inl

theorem match_other (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg) (hi : i ≠ at_)
    (hm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc0 := by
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

theorem getLast_at (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    (cs' (slotRecordId at_ { row with owes := ow })).getLast? = some inc2 := by
  show (cs' (slotRecordId at_ row)).getLast? = some inc2
  rw [H.cs'_nm]; simp

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem match_of_last {config : memory.Config} {key : Std.Array U8 32#usize}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 :=
  TcpLayerTopDataGeneralProcHost.activeRowInc_old hRows hs hne hgl

theorem active_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg)
    (ha : ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) i r0 inc0) :
    (i = at_ ∧ r0 = { row with owes := ow } ∧ inc0 = inc2) ∨
      (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0) := by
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

theorem active_before (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    ActiveRowInc deviceMtu mem laws s cs l at_ row inc :=
  ⟨H.slot, not_closed H, by rw [H.cs_nm]; simp, H.match0⟩

theorem active_at (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2) :
    ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev]) at_ { row with owes := ow } inc2 :=
  ⟨slot_at H, fun hc => not_closed H hc, getLast_at H, rowMatchesInc_owes ow H.match'⟩

theorem ready_mono (H : ConnRstStep deviceMtu mem laws s s' cs cs' l ev tq at_ row ow init inc inc2)
    (h : RowReadyOrDeferred row) : RowReadyOrDeferred { row with owes := ow } := by
  rcases h with ho | hd
  · exact Or.inl (H.owes_mono ho)
  · exact Or.inr hd

end

end TcpLayerTopHandshakeConnRstSlots
