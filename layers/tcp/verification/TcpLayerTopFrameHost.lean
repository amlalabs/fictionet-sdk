import TcpLayerTopDataGeneralProcHost
import TcpLayerTopTimersTickSlot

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
  `at_`; `changedPairs_of_same` gives them when `row'` keeps the ends, the
  state and the bound of `row`.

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

namespace TcpLayerTopFrameHost

open TcpLayerArrive (ok_inj)

/-- `RowMatchesInc` reads no `owes`. -/
theorem rowMatchesInc_owes {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} (ow : Bool)
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with owes := ow } inc := by
  cases h
  constructor <;> assumption

/-- A host step that changes slot `at_` from `row` to `row'`, the last log of its
record from `inc` to `inc2`, and logs the call events `evs` at time `tq`. -/
structure SlotStep {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (s s' : Tcp M Bf Rn Rw Ow)
    (cs cs' : Nat → List (Inc Msg)) (l evs : List (CallsEv Msg)) (tq : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg))
    (inc inc2 : Inc Msg) : Prop where
  slot : SlotSome mem s at_ row
  at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')
  count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j
  generation_eq : row'.generation = row.generation
  cs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  cs'_nm : cs' (slotRecordId at_ row) = init ++ [inc2]
  cs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n
  start_eq : inc2.start = inc.start
  pair_eq : inc2.pair = inc.pair
  carried_eq : inc2.carried = inc.carried
  agreed_eq : inc2.agreed = inc.agreed
  match0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  quiet : ∀ h0 ∈ toHostLog evs, QuietOf (slotRecordId at_ row) tq h0
  clk_le : s.clock.val ≤ s'.clock.val
  reports_owed : s.reports_owed = true → s'.reports_owed = true

/-- The clauses of `RowsInv` over two slots (`unique_tcb`, `unique_listen`) for the
pairs of slot `at_`, holding `row'` on host `s'`, with another slot. -/
structure ChangedPairs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s' : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row' : conn.Conn Bf Rn) : Prop where
  unique_tcb : ∀ j r2, at_ ≠ j → SlotSome mem s' j r2 →
    HasFourTuple row'.state → HasFourTuple r2.state → row'.ends ≠ r2.ends
  unique_listen_left : ∀ j r2, at_ ≠ j → SlotSome mem s' j r2 →
    row'.state = .Listen → r2.state = .Listen →
    row'.ends.local_port = r2.ends.local_port →
    bounds_overlap row'.bound r2.bound = ok false
  unique_listen_right : ∀ i r1, i ≠ at_ → SlotSome mem s' i r1 →
    r1.state = .Listen → row'.state = .Listen →
    r1.ends.local_port = row'.ends.local_port →
    bounds_overlap r1.bound row'.bound = ok false

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem recordId_eq (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    slotRecordId at_ row' = slotRecordId at_ row := by
  unfold slotRecordId; rw [H.generation_eq]

theorem slot_at (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    SlotSome mem s' at_ row' := by
  obtain ⟨n, hn, hlt, _⟩ := H.slot
  exact ⟨n, by rw [H.count]; exact hn, hlt, H.at_row⟩

theorem slot_after (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s' i r0) :
    (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; rw [H.at_row] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · rw [H.other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← H.count]; exact hn, hlt, hr⟩

theorem slot_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (hs : SlotSome mem s i r0) :
    (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
  obtain ⟨n, hn, hlt, hr⟩ := hs
  by_cases hi : i = at_
  · subst hi; obtain ⟨_, _, _, hr0⟩ := H.slot; rw [hr0] at hr
    exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
  · exact Or.inr ⟨hi, n, by rw [H.count]; exact hn, hlt, by rw [H.other i hi]; exact hr⟩

/-- Another slot after the step held the same row before it. -/
theorem slot_other_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {j : Usize} {r0 : conn.Conn Bf Rn} (hj : at_ ≠ j) (hs : SlotSome mem s' j r0) :
    SlotSome mem s j r0 :=
  ((slot_after H j r0 hs).resolve_left (fun h0 => hj h0.1.symm)).2

theorem other_id_ne (i : Usize) (r0 : conn.Conn Bf Rn) (hi : i ≠ at_) :
    slotRecordId i r0 ≠ slotRecordId at_ row := by
  intro heq
  have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
      { row := at_, generation := row.generation } := tcpNameId_inj heq
  exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)

theorem names_after (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (n : Nat) : n ∈ names (toHostLog (l ++ evs)) ↔ n ∈ names (toHostLog l) := by
  rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
  constructor
  · rintro (hn | hn)
    · exact hn
    · rw [names_of_quiet H.quiet n hn]; exact H.match0.in_names
  · exact Or.inl

theorem match_other (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg) (hi : i ≠ at_)
    (hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId i r0) r0 inc0 := by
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
    syn_recv_listen_carried := fun received passive restored => by
      have carried := hm0.syn_recv_listen_carried received passive restored
      rw [toHostLog_append, awaitsAt_append_quiet H.quiet]
      exact carried }

theorem getLast_at (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    (cs' (slotRecordId at_ row')).getLast? = some inc2 := by
  rw [recordId_eq H, H.cs'_nm]; simp

/-- A log of a record after the step is a log of that record from before the step,
or the changed record's new last log `inc2`. -/
theorem mem_cs' (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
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

theorem mem_init (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    {inc0 : Inc Msg} (hp : inc0 ∈ init) : inc0 ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; exact List.mem_append_left _ hp

theorem inc_mem (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2) :
    inc ∈ cs (slotRecordId at_ row) := by
  rw [H.cs_nm]; simp

/-- A live row's last log matches it (`RowsInv.slot_wf`). -/
theorem match_of_last {config : memory.Config} {key : Std.Array U8 32#usize}
    (hRows : RowsInv mem laws config key s cs l)
    {i : Usize} {r0 : conn.Conn Bf Rn} {inc0 : Inc Msg}
    (hs : SlotSome mem s i r0) (hne : r0.state ≠ .Closed)
    (hgl : (cs (slotRecordId i r0)).getLast? = some inc0) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
  have wf := hRows.slot_wf i r0 hs
  cases state : r0.state with
  | Closed => exact absurd state hne
  | Listen =>
    obtain ⟨_, actual, last, matched, _⟩ := wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 state
    rw [last] at hgl
    cases Option.some.inj hgl
    exact matched
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have full : HasFourTuple r0.state := by rw [state]; trivial
    have fields := wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 full
    repeat (first
      | (obtain ⟨actual, last, matched, _⟩ := fields
         rw [last] at hgl
         cases Option.some.inj hgl
         exact matched)
      | replace fields := fields.2)

theorem active_after {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (i : Usize) (r0 : conn.Conn Bf Rn) (inc0 : Inc Msg)
    (ha : ActiveRowInc mem laws s' cs' (l ++ evs) i r0 inc0) :
    (i = at_ ∧ r0 = row' ∧ inc0 = inc2) ∨ (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0) := by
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
theorem active_before (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hne : row.state ≠ .Closed) : ActiveRowInc mem laws s cs l at_ row inc :=
  ⟨H.slot, hne, by rw [H.cs_nm]; simp, H.match0⟩

/-- `ChangedPairs` when the changed row keeps the ends, the state and the bound. -/
theorem changedPairs_of_same {config : memory.Config} {key : Std.Array U8 32#usize}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hends : row'.ends = row.ends) (hstate : row'.state = row.state)
    (hbound : row'.bound = row.bound) :
    ChangedPairs mem s' at_ row' where
  unique_tcb := fun j r2 hj hs2 hf1 hf2 => by
    rw [hends]
    exact hRows.unique_tcb at_ j row r2 hj H.slot (slot_other_before H hj hs2)
      (by rw [← hstate]; exact hf1) hf2
  unique_listen_left := fun j r2 hj hs2 hl1 hl2 hport => by
    rw [hbound]
    exact hRows.unique_listen at_ j row r2 hj H.slot (slot_other_before H hj hs2)
      (by rw [← hstate]; exact hl1) hl2 (by rw [← hends]; exact hport)
  unique_listen_right := fun i r1 hi hs1 hl1 hl2 hport => by
    rw [hbound]
    exact hRows.unique_listen i at_ r1 row hi (slot_other_before H (Ne.symm hi) hs1) H.slot
      hl1 (by rw [← hstate]; exact hl2) (by rw [← hends]; exact hport)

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
  keeps its clauses from before the step; `gen_mono` of the changed slot comes
  from its unchanged generation.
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

/-- The clauses of `RowsInv` for slot `at_` holding `row'` on host `s'`, logs `cs'`
and call log `l'`, and for the record's last log `inc2`. -/
structure ChangedRows {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (cs' : Nat → List (Inc Msg)) (l' : List (CallsEv Msg))
    (at_ : Usize) (row' : conn.Conn Bf Rn) (inc2 : Inc Msg) : Prop where
  cold_mask_sound : ColdMaskSound row'
  live_no_reset : row'.state ≠ .Closed → row'.reset = conn.Reset.None
  live_no_close_report : row'.state ≠ .Closed → row'.reports.close = conn.CloseReport.None
  est_fin_none : row'.state = .Established → row'.send.fin = .None
  est_recv_fin : row'.state = .Established → row'.recv.fin = false
  rx_shift_eq :
    tcpShiftFor ((bufLaw laws).view row'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val
  retrans_limits_wf : row'.retrans.r2_syn_ms = 180000#u64
  syn_una_iss_sync : HasFourTuple row'.state →
    ((row'.state = .SynSent ∨ row'.state = .SynReceived) → row'.send.una = row'.send.iss) ∧
    (row'.send.una = row'.send.iss →
      row'.state = .SynSent ∨ row'.state = .SynReceived ∨ row'.state = .FinWait1 ∨ row'.state = .Closing)
  ts_offset_sync : HasFourTuple row'.state →
    let net := match row'.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    row'.send_cold.ts_offset.val =
      (tcpTsOffset key net (UInt16.ofNat row'.ends.local_port.val)
        (UInt16.ofNat row'.ends.remote_port.val)) % 4294967296
  receive_shift_sync : HasFourTuple row'.state →
    row'.agreed.receive_shift.val =
      (match row'.state, row'.agreed.scaling with
       | .SynSent, _ => tcpShiftFor config.receive_bytes.val
       | _, .On => tcpShiftFor config.receive_bytes.val
       | _, .Off => 0)
  pre_sync_clean :
    (row'.state = .Closed →
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
    (row'.state = .Listen →
      row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
      row'.recv_buffer.len = 0#usize ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
    (row'.state = .SynSent →
      row'.recv.fin = false ∧ row'.recv_buffer.len = 0#usize ∧
      row'.send.max.val ≤ row'.send.iss.val + 1 ∧
      row'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
      row'.early.len = 0#usize)
  send_max_le_buf : HasFourTuple row'.state →
    row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
      (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0)
  reopen_no_syn_data : ∀ y m, (inc2.start = .reopened ∧
    inc2.carried.getLast? = some (.entry (.received y m))) →
    y.d.queued = [] ∧ y.seg.header.flags.fin = false
  listen_start_clean : TcpProtoSpec.nextStart inc2.toConn = .listen →
    TcpProtoSpec.proj (TcpProtoSpec.entries (TcpProtoSpec.startPrefix inc2.agreed inc2.log)) = []
  all_syns_ws : TcpProtoSpec.crossingSyns inc2.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc2.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  slot_wf :
    RingWf (bufLaw laws) row'.recv_buffer ∧
    RingWf (bufLaw laws) row'.send_buffer ∧
    config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv_buffer.storage).length ∧
    config.send_bytes.val ≤ ((bufLaw laws).view row'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.early.rows).length ∧
    config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
    TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
      (min row'.recv.edge.val
        (row'.recv.next.val +
          (((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val))) ∧
    row'.ack_delay_ms.val ≤ 200 ∧
    row'.challenge.count.val ≤ row'.settings.challenge_limit.val ∧
    (row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (row'.idle = conn.Idle.Off ↔
      (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)) ∧
    (row'.state = .Closed →
      row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row'.timers.wake = seq.FAR ∧
      (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
    (row'.state = .Listen →
      row'.timers.wake = seq.FAR ∧
      ∃ inc, (cs' (slotRecordId at_ row')).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc ∧
        row'.generation.val > 0) ∧
    (HasFourTuple row'.state →
      seq.CYCLE.val ≤ row'.send.iss.val ∧
      row'.send.iss.val ≤ row'.send.una.val ∧
      row'.send.una.val ≤ row'.send.next.val ∧
      row'.send.next.val ≤ row'.send.max.val ∧
      row'.send.max.val < seq.LIMIT.val ∧
      (row'.send.max.val - row'.send.una.val + finRoom row'.send.fin ≤ 1073741826 ∧ sendEnd row' + 3 + isnRoom row' ≤ seq.LIMIT.val) ∧
      row'.send.window.val ≤ 1073741824 ∧
      row'.send.max_window.val ≤ 1073725440 ∧
      row'.agreed.send_shift.val ≤ 14 ∧
      row'.agreed.receive_shift.val ≤ 14 ∧
      seq.CYCLE.val ≤ row'.recv.irs.val ∧
      row'.recv.irs.val ≤ row'.recv.next.val ∧
      row'.recv.next.val ≤ row'.recv.edge.val ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
      row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
      row'.recv.edge.val < seq.LIMIT.val - 1 ∧
      (RttProofs.config row'.rtt_config).Valid ∧
      (RttProofs.tcp row'.rtt).Bounded ∧
      1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
      row'.keep_alive_from.val ≤ row'.now.val ∧
      row'.retrans.una_since.val ≤ row'.now.val ∧
      row'.outstanding_since.val ≤ row'.now.val ∧
      row'.last_heard.val ≤ row'.now.val ∧
      TxChecksumAndMtuOk row' ∧
      CongestionWf row'.congestion row'.cc.cubic ∧
      (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
        (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send_buffer.len.val) ∧
        (at'.val < row'.send.una.val → row'.send_buffer.len.val = 0)) ∧
      row'.recv.edge.val - row'.recv.next.val ≤
        ((bufLaw laws).view row'.recv_buffer.storage).length - row'.recv_buffer.len.val ∧
      (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val) ∧
      ∃ inc, (cs' (slotRecordId at_ row')).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row') row' inc ∧
        row'.generation.val > 0)
  closed_inc_ended : ¬ ActiveRowOwns mem laws s' l' (slotRecordId at_ row') inc2 →
    ended inc2.proto = true ∧
    (∃ net, network inc2.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc2.agreed (entries inc2.log) inc2.start.isReopened ∧
      owedReplies inc2.agreed inc2.proto = [] ∧
      pendingAbort inc2.agreed inc2.proto = false ∧
      (((lastAck inc2.agreed inc2.proto && ourFinAcked inc2.agreed inc2.proto) ||
        timeWait inc2.agreed inc2.proto) = true → ended inc2.proto = true) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc2.agreed
        (entries inc2.log) inc2.start.isReopened ∧
      ((entries inc2.log).any Entry.closeCall = true →
        (ourFinSeq inc2.proto).isSome = true ∨ ended inc2.proto = true) ∧
      ((entries inc2.log).any Entry.abortCall = true → ended inc2.proto = true) ∧
      RetransmittedOnExpiry inc2.agreed (entries inc2.log) ∧
      ActiveOpenSentOk net inc2.agreed (entries inc2.log)) ∧
    ((tcpHostForm config.receive_bytes key).Recoverable l'
        ((tcpHostForm config.receive_bytes key).latest l') →
      AckDeadlinesOkCalls l' (slotRecordId at_ row') inc2.agreed inc2.proto ∧
      FinishedAckOkCalls l' (slotRecordId at_ row') inc2.agreed inc2.proto)
  reopen_saved_sync : ActiveRowInc mem laws s' cs' l' at_ row' inc2 →
    row'.reopen.from_tw = true →
    row'.state = .SynReceived ∧
    inc2.start = .reopened ∧
    ∃ saved pre prev, row'.reopen.saved = some saved ∧
      cs' (slotRecordId at_ row') = pre ++ [prev, inc2] ∧
      TcpLayerTopTimersTickSlot.ReopenBody config key inc2 prev saved row'.settings
        row'.reopen.prev_max row'.ends ((bufLaw laws).view row'.recv_buffer.storage).length
        row'.now.val ∧
      TcpLayerTopInv.ReopenSeatIss row'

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
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)}
  {tq : Nat} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc2 : Inc Msg}

theorem rowsInv_after
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) cs')
    (hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ evs))
    (C : ChangedRows mem laws config key s' cs' (l ++ evs) at_ row' inc2)
    (P : ChangedPairs mem s' at_ row') :
    RowsInv mem laws config key s' cs' (l ++ evs) := by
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
  refine
    { count_ok := ?_, gen_mono := ?_, cold_mask_sound := ?_, live_no_reset := ?_,
      live_no_close_report := ?_, est_fin_none := ?_, est_recv_fin := ?_, rx_shift_eq := ?_, retrans_limits_wf := ?_,
      syn_una_iss_sync := ?_, ts_offset_sync := ?_, receive_shift_sync := ?_,
      pre_sync_clean := ?_, send_max_le_buf := ?_, reopen_no_syn_data := hreop_clean',
      listen_start_clean := listenClean, all_syns_ws := ?_, slot_wf := ?_,
      closed_inc_ended := ?_, unique_tcb := ?_, unique_listen := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [H.count]; exact hc, hle⟩
  · intro i r0 g hs0 hnm
    have hnm_l := (names_after H _).mp hnm
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.generation_eq]; exact hRows.gen_mono _ row g H.slot hnm_l
    · exact hRows.gen_mono i r0 g hs hnm_l
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.cold_mask_sound
    · exact hRows.cold_mask_sound i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.live_no_reset
    · exact hRows.live_no_reset i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.live_no_close_report
    · exact hRows.live_no_close_report i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.est_fin_none
    · exact hRows.est_fin_none i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.est_recv_fin
    · exact hRows.est_recv_fin i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.rx_shift_eq
    · exact hRows.rx_shift_eq i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.retrans_limits_wf
    · exact hRows.retrans_limits_wf i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.syn_una_iss_sync
    · exact hRows.syn_una_iss_sync i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.ts_offset_sync
    · exact hRows.ts_offset_sync i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.receive_shift_sync
    · exact hRows.receive_shift_sync i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.pre_sync_clean
    · exact hRows.pre_sync_clean i r0 hs
  · intro i r0 hs0
    rcases slot_after H i r0 hs0 with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact C.send_max_le_buf
    · exact hRows.send_max_le_buf i r0 hs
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
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hcl, hli, hft0⟩ :=
        hRows.slot_wf i r0 hs
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hcl, fun hl => ?_,
        fun hf => ?_⟩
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
      have hno_l : ¬ ActiveRowOwns mem laws s l (slotRecordId at_ row) inc0 := by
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
    · have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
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
  · intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
    rcases slot_after H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
    · exact P.unique_listen_left j r2 hne_ij hs2 hl1 hl2
    · rcases slot_after H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact P.unique_listen_right i r1 hne_ij hs1 hl1 hl2
      · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
  · intro i r0 inc0 hact_i hftw
    rcases active_after H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨hne_i, hact0⟩
    · exact C.reopen_saved_sync hact_i hftw
    · obtain ⟨state, start, saved, pre, prev, found, history, body, bodySeat⟩ :=
        hRows.reopen_saved_sync i r0 inc0 hact0 hftw
      exact ⟨state, start, saved, pre, prev, found,
        by rw [H.cs'_other _ (other_id_ne i r0 hne_i)]; exact history, body, bodySeat⟩

/-- `ChangedRows` for a row that changes only its clock `now` (forward) and `owes`:
every slot clause reads neither or holds for a later clock, the record's earlier
reopen arrival is unchanged, and the row matches `inc2`. -/
theorem changedRows_now_owes {n' : U64} {ow : Bool}
    (H : SlotStep mem laws s s' cs cs' l evs tq at_ row { row with now := n', owes := ow }
      init inc inc2)
    (hRows : RowsInv mem laws config key s cs l)
    (hlive : row.state ≠ .Closed)
    (hnow : row.now.val ≤ n'.val)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId at_ row)
      { row with now := n', owes := ow } inc2)
    (hsyns : TcpProtoSpec.crossingSyns inc2.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns inc2.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)) :
    ChangedRows mem laws config key s' cs' (l ++ evs) at_ { row with now := n', owes := ow } inc2 := by
  have hwf := hRows.slot_wf at_ row H.slot
  refine
    { cold_mask_sound := hRows.cold_mask_sound at_ row H.slot
      live_no_reset := hRows.live_no_reset at_ row H.slot
      live_no_close_report := hRows.live_no_close_report at_ row H.slot
      est_fin_none := hRows.est_fin_none at_ row H.slot
      est_recv_fin := hRows.est_recv_fin at_ row H.slot
      rx_shift_eq := hRows.rx_shift_eq at_ row H.slot
      retrans_limits_wf := hRows.retrans_limits_wf at_ row H.slot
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
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, -, hli, hft0⟩ := hwf
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
      fun hc => (hlive hc).elim, fun hl => ?_, fun hf => ?_⟩
    · obtain ⟨hwk, -, -, -, hg⟩ := hli hl
      exact ⟨hwk, inc2, getLast_at H, hmatch', hg⟩
    · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
        f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, -, -, -, hg⟩ := hft0 hf
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
        f19, f20, le_trans f21 hnow, le_trans f22 hnow, le_trans f23 hnow,
        le_trans f24 hnow, f25, f26, f27, f28, f29.imp_right (fun hp => le_trans hp hnow),
        inc2, getLast_at H, hmatch', hg⟩
  · intro _ hftw
    obtain ⟨state, start, saved, pre, prev, found, hcs_pre, oldBody, oldBodySeat⟩ :=
      hRows.reopen_saved_sync at_ row inc (active_before H hlive) hftw
    have hinit : init = pre ++ [prev] := by
      have h0 : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
        rw [← H.cs_nm, hcs_pre]; simp
      exact List.append_cancel_right h0
    have body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev saved row.settings
        row.reopen.prev_max row.ends ((bufLaw laws).view row.recv_buffer.storage).length row.now.val :=
      oldBody
    have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono body hnow
    refine ⟨state, by rw [H.start_eq]; exact start, saved, pre, prev, found, ?_, ?_, by reopen_seat oldBodySeat⟩
    · rw [recordId_eq H, H.cs'_nm, hinit]; simp
    · have current := hmatch'.settings_sync
      have prior := H.match0.settings_sync
      obtain ⟨nag, cub, r2, user, alive, interval, reports, tos, ttl, _⟩ := current
      obtain ⟨nag0, cub0, r20, user0, alive0, interval0, reports0, tos0, ttl0, _⟩ := prior
      have nagEq := nag.trans nag0.symm
      have cubEq := cub.trans cub0.symm
      have r2Eq := r2.trans r20.symm
      have userEq := user.trans user0.symm
      have aliveEq := alive.trans alive0.symm
      have intervalEq := Iff.intro (fun _ => interval0) (fun _ => interval)
      have reportEq := reports.trans reports0.symm
      have tosEq := tos.trans tos0.symm
      have ttlEq := ttl.trans ttl0.symm
      unfold TcpLayerTopTimersTickSlot.ReopenBody at retimed ⊢
      dsimp only at retimed ⊢
      rw [H.pair_eq, nagEq, cubEq, r2Eq, userEq, aliveEq, intervalEq, reportEq, tosEq, ttlEq]
      exact retimed

end

end TcpLayerTopFrameHostRows
