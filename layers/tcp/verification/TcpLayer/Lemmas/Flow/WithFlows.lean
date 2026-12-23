import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cookie.Tag

/-! # The host relation reads no flow table

`flows` is a hint the fast path of `take` reads; no clause of any group of
`TcpTopRel` reads it. Each group holds of a host exactly when it holds of the
host with another table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {receiveBytes : Usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv}

/-- The flow table of a host, replaced. -/
abbrev FlowTable := Array (Array Std.U32 4#usize) 256#usize

theorem ClockInv.with_flows (inv : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) (f : FlowTable) :
    ClockInv mem laws receiveBytes key cookieKey deviceMtu { s with flows := f } l := by
  cases inv; constructor <;> assumption

theorem HostQueueInv.with_flows (inv : HostQueueInv mem laws s l) (f : FlowTable) :
    HostQueueInv mem laws { s with flows := f } l := by
  cases inv; constructor <;> assumption

theorem RowsBody.with_flows (inv : RowsBody mem laws config key cookieKey deviceMtu s cs l) (f : FlowTable) :
    RowsBody mem laws config key cookieKey deviceMtu { s with flows := f } cs l := by
  cases inv; constructor <;> assumption

theorem RowsInv.with_flows (inv : RowsInv mem laws config key cookieKey deviceMtu s cs l) (f : FlowTable) :
    RowsInv mem laws config key cookieKey deviceMtu { s with flows := f } cs l :=
  { toRowsBody := inv.toRowsBody.with_flows f
    names_given := inv.names_given
    gen_given := inv.gen_given
    handOffs_complete := inv.handOffs_complete
    handoff_recipient := inv.handoff_recipient
    handoff_isn_floor := inv.handoff_isn_floor
    paws_used := inv.paws_used
    sends_covered := inv.sends_covered
    first_values := inv.first_values }

theorem NotBeforeInv.with_flows (inv : NotBeforeInv deviceMtu mem laws s cs l) (f : FlowTable) :
    NotBeforeInv deviceMtu mem laws { s with flows := f } cs l := by
  cases inv; constructor <;> assumption

theorem DueInv.with_flows (inv : DueInv deviceMtu mem laws s cs l) (f : FlowTable) :
    DueInv deviceMtu mem laws { s with flows := f } cs l := by
  cases inv; constructor <;> assumption

theorem TcpTopInv.with_flows (rel : TcpTopInv mem laws config key cookieKey deviceMtu s l h) (f : FlowTable) :
    TcpTopInv mem laws config key cookieKey deviceMtu { s with flows := f } l h :=
  { rel with
    clock_inv := rel.clock_inv.with_flows f
    host_queue := rel.host_queue.with_flows f
    witness := by
      obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
      exact ⟨cs, reads, rows.with_flows f, notBefore.with_flows f, due.with_flows f⟩ }

/-! Each group, both ways: a host with its table put back is the host. -/

theorem clockInv_with_flows_iff (f : FlowTable) :
    ClockInv mem laws receiveBytes key cookieKey deviceMtu { s with flows := f } l ↔
      ClockInv mem laws receiveBytes key cookieKey deviceMtu s l :=
  ⟨fun inv => inv.with_flows s.flows, fun inv => inv.with_flows f⟩

theorem hostQueueInv_with_flows_iff (f : FlowTable) :
    HostQueueInv mem laws { s with flows := f } l ↔ HostQueueInv mem laws s l :=
  ⟨fun inv => inv.with_flows s.flows, fun inv => inv.with_flows f⟩

theorem rowsInv_with_flows_iff (f : FlowTable) :
    RowsInv mem laws config key cookieKey deviceMtu { s with flows := f } cs l ↔ RowsInv mem laws config key cookieKey deviceMtu s cs l :=
  ⟨fun inv => inv.with_flows s.flows, fun inv => inv.with_flows f⟩

theorem notBeforeInv_with_flows_iff (f : FlowTable) :
    NotBeforeInv deviceMtu mem laws { s with flows := f } cs l ↔ NotBeforeInv deviceMtu mem laws s cs l :=
  ⟨fun inv => inv.with_flows s.flows, fun inv => inv.with_flows f⟩

theorem dueInv_with_flows_iff (f : FlowTable) :
    DueInv deviceMtu mem laws { s with flows := f } cs l ↔ DueInv deviceMtu mem laws s cs l :=
  ⟨fun inv => inv.with_flows s.flows, fun inv => inv.with_flows f⟩

theorem tcpTopRel_with_flows_iff (f : FlowTable) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with flows := f } l h ↔ TcpTopRel mem laws config key cookieKey deviceMtu s l h :=
  ⟨fun rel => TcpTopInv.with_flows rel s.flows, fun rel => TcpTopInv.with_flows rel f⟩

/-- `TcpTopRel` moves to the host with another flow table. -/
theorem TcpTopRel.with_flows (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (f : FlowTable) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with flows := f } l h :=
  TcpTopInv.with_flows rel f

/-- The relation and the record groups of a host with another flow table
hold of the host. -/
theorem relRecords_of_flows {a : Tcp M Bf Rn Rw Ow} {f : FlowTable}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu { a with flows := f } l h ∧
      RowsInv mem laws config key cookieKey deviceMtu { a with flows := f } cs l ∧
      NotBeforeInv deviceMtu mem laws { a with flows := f } cs l ∧ DueInv deviceMtu mem laws { a with flows := f } cs l) :
    TcpTopRel mem laws config key cookieKey deviceMtu a l h ∧ RowsInv mem laws config key cookieKey deviceMtu a cs l ∧
      NotBeforeInv deviceMtu mem laws a cs l ∧ DueInv deviceMtu mem laws a cs l :=
  ⟨TcpTopInv.with_flows rel.1 a.flows, rel.2.1.with_flows a.flows, rel.2.2.1.with_flows a.flows,
    rel.2.2.2.with_flows a.flows⟩

end TcpLayerTopInv
