import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance

/-! # The native UDP table over one `InterfaceOf.sync_sockets_slow`

Row by row: the entries dropped, the entries left with their source checks, and
the fields no step writes. This reads no model. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncTable

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The UDP host `s'` that a sync installing `live` returns from `s`, when
`drops` are the entries that went. -/
structure UdpSyncedTable (mem : memory.Memory UM U P Rows Addr) (live : UdpLiveCfg)
    (drops : List ColdWildcardManyDrop) (s s' : UdpState) : Prop where
  fields : s' = { s with
    rows := s'.rows, source4 := live.s4, source6 := live.s6, addresses := s'.addresses
    size4_max := live.z4, size6_max := live.z6
    send_error := none, send_error_at := s'.send_error_at, deferred_at := core.num.U64.MAX }
  addresses : UdpEffect.ReadsAs mem.AddressListInst s'.addresses live.addrs
  count : (uRowsSt mem).count s'.rows = (uRowsSt mem).count s.rows
  empty : ∀ i, (uRowsSt mem).row s.rows i = ok none → (uRowsSt mem).row s'.rows i = ok none
  /-- The old queue is the entries dropped from this row, in order, and then the
  ones left. Those keep their places and are rechecked over the same octets. -/
  row : ∀ i sock es met pay, (uRowsSt mem).row s.rows i = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay →
    ∃ sock' left es' met', (uRowsSt mem).row s'.rows i = ok (some sock') ∧
      es = (coldWildcardDropsAt drops i).map (·.entry) ++ left ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      List.Forall₂ (QueueRechecked live.s4 live.s6 live.addrs) left es' ∧
      sock' = { sock with
        tx := sock'.tx, wait_v6 := sock'.wait_v6
        checked4 := sock'.checked4, checked6 := sock'.checked6
        deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false } ∧
      (coldWildcardDropsAt drops i = [] → sock'.wait_v6 = sock.wait_v6)

/-- A place that holds no socket holds none after the drops. -/
theorem ColdWildcardDrops.row_none {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize}
    (hRow : (uRowsSt mem).row rows i = ok none) : (uRowsSt mem).row rows' i = ok none := by
  induction gone with
  | nil => exact hRow
  | cons first _ ih =>
    refine ih ((first.other i fun h => ?_).trans hRow)
    obtain ⟨_, _, _, _, _, old, _⟩ := first.head
    rw [← h, hRow] at old
    cases Library.ok_inj old

/-- The table from the native steps: drops at the old limits, drops at the new
ones, the source check, and the cleared marks. -/
theorem udpSyncedTable_of_steps {mem : memory.Memory UM U P Rows Addr} {a4 a6 b4 b6 : Usize}
    {s drained checked next : UdpState} {rows₁ : Rows} {live : UdpLiveCfg}
    {tracked tracked₁ tracked₂ : List ColdWildcardTracked} {pre post : List ColdWildcardManyDrop}
    (first : ColdWildcardDrops mem a4 a6 s.rows tracked pre rows₁ tracked₁)
    (second : ColdWildcardDrops mem b4 b6 rows₁ tracked₁ post drained.rows tracked₂)
    (installed : drained = { s with
      rows := drained.rows, source4 := drained.source4, source6 := live.s6
      addresses := drained.addresses, size4_max := live.z4, size6_max := live.z6
      send_error := none, send_error_at := drained.send_error_at })
    (source4 : UdpEffect.source4Of drained.source4 live.addrs = live.s4)
    (reads : UdpEffect.ReadsAs mem.AddressListInst drained.addresses live.addrs)
    (check : UdpTableChecked mem live.addrs drained checked)
    (unblocked : UdpUnblocked mem checked next) :
    UdpSyncedTable mem live (pre ++ post) s next := by
  have drainedDeferred : drained.deferred_at = s.deferred_at := by rw [installed]
  have drainedSource6 : drained.source6 = live.s6 := by rw [installed]
  have checkedDeferred : checked.deferred_at = s.deferred_at := by rw [check.fields]; exact drainedDeferred
  have nextAddresses : next.addresses = drained.addresses := by rw [unblocked.fields, check.fields]
  have noneNext : ∀ i, (uRowsSt mem).row checked.rows i = ok none →
      (uRowsSt mem).row next.rows i = ok none := fun i h => by
    rw [unblocked.row, h, Std.bind_ok, Option.map_none]
  have someNext : ∀ i sock, (uRowsSt mem).row checked.rows i = ok (some sock) →
      (uRowsSt mem).row next.rows i = ok (some { sock with
        deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false }) := fun i sock h => by
    rw [unblocked.row, h, Std.bind_ok, Option.map_some, checkedDeferred]
  have split : ∀ i, coldWildcardDropsAt (pre ++ post) i =
      coldWildcardDropsAt pre i ++ coldWildcardDropsAt post i := fun i => by simp [coldWildcardDropsAt]
  refine ⟨?_, nextAddresses ▸ reads, ?_, fun i h => ?_, fun i sock es met pay hRow view => ?_⟩
  · have f1 := unblocked.fields
    have f2 := check.fields
    rw [installed] at f2
    rw [f2] at f1
    rw [f1]
    simp only [source4]
  · exact unblocked.count.trans (check.count.trans (second.table.1.trans first.table.1))
  · exact noneNext i (check.empty i (second.row_none (first.row_none h)))
  · obtain ⟨sock₁, es₁, hRow₁, rfl, view₁, same₁, quiet₁⟩ := first.row hRow view
    obtain ⟨sock₂, left, hRow₂, rfl, view₂, same₂, quiet₂⟩ := second.row hRow₁ view₁
    obtain ⟨sock₃, _, hRow₃, checked₃⟩ := check.row i sock₂ hRow₂
    obtain ⟨es', met', view₃, rechecked⟩ := checked₃.entries left met pay view₂
    have same₃ := checked₃.fields
    refine ⟨_, left, es', met', someNext i sock₃ hRow₃, ?_, view₃, ?_, ?_, fun quiet => ?_⟩
    · rw [split, List.map_append, List.append_assoc]
    · rw [← source4, ← drainedSource6]; exact rechecked
    · rw [same₃, same₂, same₁]
    · rw [split] at quiet
      obtain ⟨none₁, none₂⟩ := List.append_eq_nil_iff.mp quiet
      rw [same₃, quiet₂ none₂, quiet₁ none₁]

end ColdWildcardManySyncTable

#print axioms udpSyncedTable_of_steps

end StackGlue.Poll
