import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopTimersTickCloseIdle
import TcpLayerTopTimersTickCloseR2
import TcpLayerTopTimersTickCloseRel
import TcpLayerTopTimersTickCloseTw
import TcpLayerTopTimersTickReturnListenClose
import TcpLayerTopTimersTickReturnListenStep
import TcpLayerTopTimersTickReturnTwClose
import TcpLayerTopTimersTickReturnOut

/-! # `RowsInvPlus` over the timer steps that leave the slot without a four-tuple

The tick closes (user timeout, R2, TIME-WAIT expiry, the generic close), the
R2 returns that close the row or put it back in LISTEN, and the `TickRowOut`
forms of these. Each plain theorem ends with some record witness `cs'`
agreeing with `cs` off the slot's record; the slot's new row is CLOSED or
LISTEN, so its records hold against any log (`recordsInv_gone`), and every
other row keeps its records. The carried form takes the plain conclusion and
the old records. The `TickRowOut` forms take that the slot's row after the
tick has no four-tuple (`hgone`): `TickRowOut` alone also allows a row in its
old state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusTimers

section
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- One write at slot `at_` of a row without a four-tuple, flags raised. -/
theorem recordsInv_write_gone {s : Tcp M Bf Rn Rw Ow Ls} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row row1 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hold : RecordsInv laws s cs) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (gone : ¬ HasFourTuple row1.state)
    (off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws (TcpLayerTopTimersTickTake.raiseFlags row1 { s with rows := back (some row1) })
      cs' := by
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s
      (TcpLayerTopTimersTickTake.raiseFlags row1 { s with rows := back (some row1) }) at_ row1 :=
    TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) hmut
  exact recordsInv_gone hold hup.count hup.other hslot hup.at_row gone off

/-- Two writes at slot `at_` (the second on the table the first left), the
last row without a four-tuple, flags raised. -/
theorem recordsInv_write2_gone {s : Tcp M Bf Rn Rw Ow Ls} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row R row2 : conn.Conn Bf Rn} {back back2 : Option (conn.Conn Bf Rn) → Rw}
    (hold : RecordsInv laws s cs) (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hmut2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some R)) at_ =
      ok (some R, back2))
    (gone : ¬ HasFourTuple row2.state)
    (off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws (TcpLayerTopTimersTickTake.raiseFlags R { s with rows := back2 (some row2) })
      cs' := by
  obtain ⟨c1, r1⟩ := laws.rows.2.1 s.rows at_ row back hmut R
  obtain ⟨c2, r2⟩ := laws.rows.2.1 (back (some R)) at_ R back2 hmut2 row2
  refine recordsInv_gone (row' := row2) hold ?_ ?_ hslot ?_ gone off
  · change mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row2)) = _
    rw [c2, c1]
  · intro j hj
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) j = _
    rw [r2 j, r1 j]
    simp [hj]
  · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row2)) at_ = _
    rw [r2 at_]
    simp

/-- A `TickRowOut` step whose slot is left without a four-tuple. -/
theorem recordsInv_out_gone {s s' : Tcp M Bf Rn Rw Ow Ls} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn}
    {now : U64} {closed : Bool}
    (hold : RecordsInv laws s cs) (hslot : SlotSome mem s at_ row)
    (out : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s')
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state)
    (off : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) :
    RecordsInv laws s' cs' := by
  obtain ⟨_, _, _, _, frame, _, row', slot', _⟩ := out
  have gone := hgone row' slot'
  obtain ⟨_, _, _, at_row⟩ := slot'
  exact recordsInv_gone hold frame.count frame.other hslot at_row gone off

/-- `close_row` leaves a CLOSED row. -/
theorem closed_of_close_row {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {c row1 : conn.Conn B E}
    (hcl : arrive.Conn.close_row iR iM eR eM c = ok row1) : ¬ HasFourTuple row1.state := by
  rw [TcpLayerTopCloseSpec.close_row_spec] at hcl
  obtain rfl := TcpLayerScoreboard.ok_inj hcl
  exact fun h => h

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseIdle
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_timing`. -/
theorem tick_row_idle_rel_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeout
        (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeout
        (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseIdle
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseIdle.tick_row_idle_rel_with_reads`. -/
theorem tick_row_idle_rel_with_reads_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeout
        (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeout
        (if row.send.una.val < row.send.max.val then Report.userTimeout else Report.aborted)).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseR2
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing`. -/
theorem tick_row_r2_rel_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseR2
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_reads`. -/
theorem tick_row_r2_rel_with_reads_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val true
        (match row.retrans.r1_advised, row.settings.reports with
          | false, conn.ReportSwitch.On => true | _, _ => false) true .timeout .aborted).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseRel.tick_close_rel_with_timing`. -/
theorem tick_close_rel_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool}
    {cause : CloseCause}
    {r : Report}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row1.state = .Closed)
    (H :
      TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val)
    (hrec : RecordsInv laws s cs) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        ((closeEntries now.val adv fresh expired cause r).map
          (closeEv (slotRecordId at_ row) (endsToPair row.ends))) now.val now.val := by
  obtain ⟨a0, a1, a2, rest⟩ := H
  exact ⟨a0, a1, a2, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (by rw [hst]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickFrameLog
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseInc
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseRel.tick_close_rel`. -/
theorem tick_close_rel_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {adv fresh expired : Bool}
    {cause : CloseCause}
    {r : Report}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row1.state = .Closed)
    (H :
      TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) h ∧
    (tcpHostForm config.receive_bytes key).At now.val
      ((closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
    (∀ e ∈ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)),
      (tcpHostForm config.receive_bytes key).Own e) ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends)))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ (closeEntries now.val adv fresh expired cause r).map
        (closeEv (slotRecordId at_ row) (endsToPair row.ends))) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨a0, a1, a2, rest⟩ := H
  exact ⟨a0, a1, a2, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (by rw [hst]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersCloseRfc
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_timing`. -/
theorem tick_row_tw_rel_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersCloseRfc
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseTw.tick_row_tw_rel_with_reads`. -/
theorem tick_row_tw_rel_with_reads_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Closed ∧
      es = (closeEntries now.val false false false .timeWaitDone .closedNormally).map (closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, a0, a1, a2, a3, a4, a5, a6, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, a4, a5, a6, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (by rw [a5]; exact id) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopTimersTickReturnTwStep (return_tw_keep_step)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnTwClose
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnTwClose.return_tw_close_step_with_timing`. -/
theorem return_tw_close_step_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row rowI row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {saved : conn.Incarnation}
    {mask : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, lift_tuple_and (fun cs' off _ => recordsInv_write_gone hrec hslot hmut (closed_of_close_row hcl) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnListenStep (retEvs SynRetryMatches)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopTimersTickReturnTwStep (return_tw_keep_step)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnTwClose
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnTwClose.return_tw_close_step`. -/
theorem return_tw_close_step_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row rowI row1 : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {saved : conn.Incarnation}
    {mask : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { twOf rowI saved mask with
        reports := { (twOf rowI saved mask).reports with
          close := conn.CloseReport.Normal, pending := true } } = ok row1)
    (H :
      ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInv mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    ∃ es, TcpTopRel mem laws config key (raiseFlags row1 { s with rows := back (some row1) })
        (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      es = retEvs at_ row now (r1Fresh rowI) ++
        (TcpLayerTopTimersTickCloseRel.closeEntries now.val false false false .timeWaitDone .closedNormally).map
          (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row) (endsToPair row.ends)) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      NotBeforeInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧ DueInv mem laws (raiseFlags row1 { s with rows := back (some row1) }) cs' (l ++ es) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨es, a0, a1, a2, a3, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (closed_of_close_row hcl) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit rtoExpiryCount)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries)
open TcpLayerTopTimersTickReturnListenLog (listenAfter)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopTimersTickReturnListenStep
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnListenStep.return_listen_keep_step`. -/
theorem return_listen_keep_step_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row rowI : conn.Conn Bf Rn}
    {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw}
    {rs : conn.ReopenState}
    {cm : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (H :
      TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back (some (listenOf rowI rs cm)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨a0, a1, a2, rest⟩ := H
  exact ⟨a0, a1, a2, lift_tuple (fun cs' off => recordsInv_write_gone hrec hslot hmut (fun h => h) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEntry_time closeEntry_quiet)
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs listen_record SynRetryMatches)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopTimersTickReturnListenClose
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnListenClose.return_listen_close_step_with_timing`. -/
theorem return_listen_close_step_with_timing_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row rowI : conn.Conn Bf Rn}
    {now : U64}
    {back back2 : Option (conn.Conn Bf Rn) → Rw}
    {rs rs2 : conn.ReopenState}
    {cm : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hmut2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some (listenOf rowI rs cm)))
      at_ = ok (some (listenOf rowI rs cm), back2))
    (H :
      TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        (retEvs at_ row now (r1Fresh rowI)) now.val now.val)
    (hrec : RecordsInv laws s cs) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
      OnTime (tcpHostForm config.receive_bytes key) l
        (retEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨a0, a1, a2, rest⟩ := H
  exact ⟨a0, a1, a2, lift_tuple_and (fun cs' off _ => recordsInv_write2_gone hrec hslot hmut hmut2 (fun h => h) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame closeEntry_time closeEntry_quiet)
open TcpLayerTopTimersTickReads (extendMany csAppend tickTag)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs listen_record SynRetryMatches)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopTimersTickReturnListenClose
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnListenClose.return_listen_close_step`. -/
theorem return_listen_close_step_plus
    {s : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row rowI : conn.Conn Bf Rn}
    {now : U64}
    {back back2 : Option (conn.Conn Bf Rn) → Rw}
    {rs rs2 : conn.ReopenState}
    {cm : U8}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hmut2 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut (back (some (listenOf rowI rs cm)))
      at_ = ok (some (listenOf rowI rs cm), back2))
    (H :
      TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs) :
    TcpTopRel mem laws config key
        (raiseFlags (listenOf rowI rs cm)
          { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInvPlus mem laws config key (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      DueInv mem laws (raiseFlags (listenOf rowI rs cm) { s with rows := back2 (some (closedOf (listenOf rowI rs cm) rs2)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨a0, a1, a2, rest⟩ := H
  exact ⟨a0, a1, a2, lift_tuple (fun cs' off => recordsInv_write2_gone hrec hslot hmut hmut2 (fun h => h) off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseIdle
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing`. -/
theorem tick_row_out_close_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, lift_tuple_and (fun cs' off _ => recordsInv_out_gone hrec slot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseTw
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRelCalm
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseIdle
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_reads`. -/
theorem tick_row_out_close_with_reads_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, a0, a1, a2, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, lift_tuple (fun cs' off => recordsInv_out_gone hrec slot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseR2
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing`. -/
theorem tick_row_out_r2_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
        OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, lift_tuple_and (fun cs' off _ => recordsInv_out_gone hrec slot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseRel
open TcpLayerTopTimersTickCloseRow
open TcpLayerTopTimersTickCloseR2Row
open TcpLayerTopTimersCloseRfc
open TcpLayerTopTimersTickRow (idleUtAtFar)
open TcpLayerTopTimersTickReturnRun (R1Hit R2Hit)
open TcpLayerTopTimersTickRto (rtoExpiryCount)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickCloseR2
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_reads`. -/
theorem tick_row_out_r2_with_reads_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (slot : SlotSome mem s at_ row)
    (H :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInv mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
        RowsInvPlus mem laws config key (s') cs' (l ++ es) ∧
        NotBeforeInv mem laws (s') cs' (l ++ es) ∧
        DueInv mem laws (s') cs' (l ++ es) ∧
        ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, a0, a1, a2, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, lift_tuple (fun cs' off => recordsInv_out_gone hrec slot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnOut
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_of_run_with_timing`. -/
theorem tick_row_out_return_listen_of_run_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple_and (fun cs' off _ => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnOut
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_of_run_with_reads`. -/
theorem tick_row_out_return_listen_of_run_with_reads_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple (fun cs' off => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnOut
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing`. -/
theorem tick_row_out_return_listen_with_timing_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple_and (fun cs' off _ => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end

section
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopHandshakeSynRecvSettle
open TcpLayerTopTimersTickReturnListenStep (SynRetryMatches)
open TcpLayerScoreboard (ok_inj)
open TcpLayerTopTimersTickReturnOut
open TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried** `TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_reads`. -/
theorem tick_row_out_return_listen_with_reads_plus
    {s s' : Tcp M Bf Rn Rw Ow Ls}
    {l : List (CallsEv Msg)}
    {h : List LayerEv}
    {at_ : Usize}
    {row : conn.Conn Bf Rn}
    {now : U64}
    {closed : Bool}
    {cs : Nat → List (Inc Msg)}
    (hslot : SlotSome mem s at_ row)
    (H :
      TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hrec : RecordsInv laws s cs)
    (hgone : ∀ r, SlotSome mem s' at_ r → ¬ HasFourTuple r.state) :
    TickRowOut mem laws config key s l h at_ row now closed s' ∧
      ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
        (tcpHostForm config.receive_bytes key).At now.val es ∧
        (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
        es = TcpLayerTopTimersTickReturnListenStep.retEvs at_ row now
          (TcpLayerTopTimersTickReturnRows.r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInvPlus mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨out, es, a0, a1, a2, a3, rest⟩ := H
  exact ⟨out, es, a0, a1, a2, a3, lift_tuple (fun cs' off => recordsInv_out_gone hrec hslot out hgone off) rest⟩

end


#print axioms recordsInv_write_gone
#print axioms recordsInv_write2_gone
#print axioms recordsInv_out_gone
#print axioms closed_of_close_row
#print axioms tick_row_idle_rel_with_timing_plus
#print axioms tick_row_idle_rel_with_reads_plus
#print axioms tick_row_r2_rel_with_timing_plus
#print axioms tick_row_r2_rel_with_reads_plus
#print axioms tick_close_rel_with_timing_plus
#print axioms tick_close_rel_plus
#print axioms tick_row_tw_rel_with_timing_plus
#print axioms tick_row_tw_rel_with_reads_plus
#print axioms return_tw_close_step_with_timing_plus
#print axioms return_tw_close_step_plus
#print axioms return_listen_keep_step_plus
#print axioms return_listen_close_step_with_timing_plus
#print axioms return_listen_close_step_plus
#print axioms tick_row_out_close_with_timing_plus
#print axioms tick_row_out_close_with_reads_plus
#print axioms tick_row_out_r2_with_timing_plus
#print axioms tick_row_out_r2_with_reads_plus
#print axioms tick_row_out_return_listen_of_run_with_timing_plus
#print axioms tick_row_out_return_listen_of_run_with_reads_plus
#print axioms tick_row_out_return_listen_with_timing_plus
#print axioms tick_row_out_return_listen_with_reads_plus

end TcpLayerTopRowsInvPlusTimers
