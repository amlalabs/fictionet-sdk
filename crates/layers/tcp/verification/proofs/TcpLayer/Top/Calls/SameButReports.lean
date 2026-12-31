import FictionetLayerTcp.Groups.memory_BufferSizes
import FictionetLayerTcp.Groups.stream_Tcp_read_refusal
import FictionetLayerTcp.Groups.stream_Tcp_readable
import FictionetLayerTcp.Groups.stream_Tcp_row_can_send
import FictionetLayerTcp.Groups.stream_Tcp_row_may_recv
import FictionetLayerTcp.Groups.stream_Tcp_row_may_send
import FictionetLayerTcp.Groups.stream_Tcp_row_ready
import FictionetLayerTcp.Groups.stream_Tcp_row_state
import FictionetLayerTcp.Groups.stream_Tcp_row_syn_acknowledged
import FictionetLayerTcp.Groups.stream_Tcp_status
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Top.Join.SettleOthers

/-! # A place that changed in its reports alone reads as it did

A call about one row leaves the others (`OthersSame`), and a pull takes the reports a row owes its user. Neither changes
what the reads of another place answer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open TcpProtoSpec.HostCalls (rowPlaces)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {a b before after : Tcp M Bf Rn Rw Ow} {at_ slot : Usize}

local notation "rowOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (mem) in
/-- A table that could count its places still can, and the one at `slot` holds the row it held, or none as before. The row
may owe other reports. -/
structure SameButReports (slot : Usize) (before after : Tcp M Bf Rn Rw Ow) : Prop where
  count : ∀ {n}, (rowOps).count before.rows = ok n → ∃ m, (rowOps).count after.rows = ok m
  row : ∀ {n}, (rowOps).count before.rows = ok n →
    ∃ (found : Option (conn.Conn Bf Rn)) (reports : conn.Conn Bf Rn → conn.Reports),
      (rowOps).row before.rows slot = ok found ∧
      (rowOps).row after.rows slot = ok (found.map fun row => { row with reports := reports row })

namespace SameButReports

theorem trans (first : SameButReports mem slot a before) (second : SameButReports mem slot before b) :
    SameButReports mem slot a b where
  count counted := (first.count counted).elim fun _ => second.count
  row counted := by
    obtain ⟨found, reports, read, now⟩ := first.row counted
    obtain ⟨_, reports', read', now'⟩ := second.row (first.count counted).choose_spec
    cases Library.ok_inj (now.symm.trans read')
    exact ⟨found, fun row => reports' { row with reports := reports row }, read, now'.trans (by cases found <;> rfl)⟩

/-- A step that keeps the row. -/
theorem of_row (laws : TcpStorageLaws mem)
    (count : ∀ {n}, (rowOps).count before.rows = ok n → ∃ m, (rowOps).count after.rows = ok m)
    (same : (rowOps).row after.rows slot = (rowOps).row before.rows slot) : SameButReports mem slot before after where
  count := count
  row _ := by
    obtain ⟨found, _, read, -⟩ := laws.rows.1 before.rows slot
    exact ⟨found, (·.reports), read, same.trans (read.trans (by cases found <;> rfl))⟩

/-- A step that changes the reports of a row alone. -/
theorem of_rel (laws : TcpStorageLaws mem) {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (rel : RowsRel mem R before after) (here : ∀ old row, R slot old row → ∃ reports, row = { old with reports }) :
    SameButReports mem slot before after where
  count counted := ⟨_, rel.count.trans counted⟩
  row counted := by
    obtain ⟨found, _, read, -⟩ := laws.rows.1 before.rows slot
    obtain ⟨now, _, readNow, -⟩ := laws.rows.1 after.rows slot
    cases found with
    | none =>
      cases now with
      | none => exact ⟨none, (·.reports), read, readNow⟩
      | some row =>
        obtain ⟨old, held, -⟩ := rel.back slot row (slotSome_of_read laws ⟨_, rel.count.trans counted⟩ readNow)
        cases Library.ok_inj (read.symm.trans held.choose_spec.2.2)
    | some old =>
      obtain ⟨row, held, step⟩ := rel.forth slot old (slotSome_of_read laws ⟨_, counted⟩ read)
      obtain ⟨reports, rfl⟩ := here old row step
      exact ⟨some old, fun _ => reports, read, held.choose_spec.2.2⟩

/-- A step about another row. -/
theorem of_others (laws : TcpStorageLaws mem) (others : OthersSame mem at_ before after) (other : slot ≠ at_) :
    SameButReports mem slot before after :=
  of_rel laws others fun old _ same => ⟨old.reports, same other⟩

theorem of_pull (laws : TcpStorageLaws mem) {now : U64} {up} (run : (tcpTakes mem).pull before now = ok (up, after)) :
    SameButReports mem slot before after :=
  of_rel laws (RowsRel.of_pull laws run) fun _ _ => id

/-! ## The reads -/

variable {n : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
include counted

section place

variable (same : SameButReports mem slot before after)
include same

theorem row_state : stream.Tcp.row_state mem after slot = stream.Tcp.row_state mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_state, read, now, Std.bind_ok]; cases found <;> rfl

theorem row_syn_acknowledged :
    stream.Tcp.row_syn_acknowledged mem after slot = stream.Tcp.row_syn_acknowledged mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_syn_acknowledged, read, now, Std.bind_ok]; cases found <;> rfl

theorem row_unread : stream.Tcp.row_unread mem after slot = stream.Tcp.row_unread mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_unread, read, now, Std.bind_ok]; cases found <;> rfl

theorem row_ready : stream.Tcp.row_ready mem after slot = stream.Tcp.row_ready mem before slot := by
  simp only [stream.Tcp.row_ready, row_unread counted same]

theorem row_may_send : stream.Tcp.row_may_send mem after slot = stream.Tcp.row_may_send mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_may_send, read, now, Std.bind_ok]; cases found <;> rfl

theorem row_may_recv : stream.Tcp.row_may_recv mem after slot = stream.Tcp.row_may_recv mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_may_recv, read, now, Std.bind_ok]; cases found <;> rfl

theorem row_can_send : stream.Tcp.row_can_send mem after slot = stream.Tcp.row_can_send mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.row_can_send, read, now, Std.bind_ok]; cases found <;> rfl

theorem buffer_sizes : Tcp.buffer_sizes mem after slot = Tcp.buffer_sizes mem before slot := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [Tcp.buffer_sizes, read, now, Std.bind_ok]; cases found <;> rfl

theorem places (laws : TcpStorageLaws mem) :
    rowPlaces mem after.rows slot.val = rowPlaces mem before.rows slot.val := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  cases found with
  | none => rw [TcpLayerTopStart.rowPlaces_of_none read, TcpLayerTopStart.rowPlaces_of_none now]
  | some _ => rw [TcpLayerTopStart.rowPlaces_of_read laws read, TcpLayerTopStart.rowPlaces_of_read laws now]; rfl

end place

variable {who : TcpName} (same : SameButReports mem who.row before after)
include same

theorem status : stream.Tcp.status mem after who = stream.Tcp.status mem before who := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.status, read, now, Std.bind_ok]; cases found <;> rfl

theorem readable : stream.Tcp.readable mem after who = stream.Tcp.readable mem before who := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.readable, stream.Tcp.named, read, now, Std.bind_ok, conn.Conn.matches_name_eq]
  cases found with
  | none => rfl
  | some =>
    dsimp only [Option.map]
    split <;> simp only [Std.bind_ok]
    rfl

theorem read_refusal : stream.Tcp.read_refusal mem after who = stream.Tcp.read_refusal mem before who := by
  obtain ⟨found, _, read, now⟩ := same.row counted
  simp only [stream.Tcp.read_refusal, stream.Tcp.named, read, now, Std.bind_ok, conn.Conn.matches_name_eq]
  cases found with
  | none => rfl
  | some =>
    dsimp only [Option.map]
    split <;> simp only [Std.bind_ok]
    rfl

end SameButReports

end TcpTop
