import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows
import StackProofs.Top.Glue.PollUdpUnblocked
import UdpLayer.Top.Form.LiveSettings

/-! # The native UDP table over one `InterfaceOf.sync_sockets_slow`

Row by row: the queued entries with their source checks, and the fields no step
writes. The sync stores the size limits and takes nothing off a queue. This reads no
model. -/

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

/-- The UDP host `s'` that a sync installing `live` returns from `s`. A report `s`
owes is still owed. -/
structure UdpSyncedTable (mem : memory.Memory UM U P Rows Addr) (live : UdpLiveCfg)
    (s s' : UdpState) : Prop where
  fields : s' = { s with
    rows := s'.rows, source4 := live.s4, source6 := live.s6, addresses := s'.addresses
    size4_max := live.z4, size6_max := live.z6, deferred_at := core.num.U64.MAX }
  addresses : UdpEffect.ReadsAs mem.AddressListInst s'.addresses live.addrs
  count : (uRowsSt mem).count s'.rows = (uRowsSt mem).count s.rows
  empty : ∀ i, (uRowsSt mem).row s.rows i = ok none → (uRowsSt mem).row s'.rows i = ok none
  /-- Every queued entry keeps its place and is rechecked over the same octets. An
  entry too long for the new limits stays too: `pull` refuses it at its socket's turn. -/
  row : ∀ i sock es met pay, (uRowsSt mem).row s.rows i = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay →
    ∃ sock' es' met', (uRowsSt mem).row s'.rows i = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      List.Forall₂ (QueueRechecked live.s4 live.s6 live.addrs) es es' ∧
      sock' = { sock with
        tx := sock'.tx, checked4 := sock'.checked4, checked6 := sock'.checked6
        deferred := if s.deferred_at = core.num.U64.MAX then sock.deferred else false }

/-- The table from the native steps: the stored settings, the source check, and the
cleared marks. -/
theorem udpSyncedTable_of_steps {mem : memory.Memory UM U P Rows Addr}
    {s stored checked next : UdpState} {live : UdpLiveCfg}
    (installed : stored = { s with
      source4 := stored.source4, source6 := live.s6, addresses := stored.addresses
      size4_max := live.z4, size6_max := live.z6 })
    (source4 : UdpEffect.source4Of stored.source4 live.addrs = live.s4)
    (reads : UdpEffect.ReadsAs mem.AddressListInst stored.addresses live.addrs)
    (check : UdpTableChecked mem live.addrs stored checked)
    (unblocked : UdpUnblocked mem checked next) :
    UdpSyncedTable mem live s next := by
  have rows : stored.rows = s.rows := by rw [installed]
  have source6 : stored.source6 = live.s6 := by rw [installed]
  have deferred : checked.deferred_at = s.deferred_at := by rw [check.fields, installed]
  have addresses : next.addresses = stored.addresses := by rw [unblocked.fields, check.fields]
  refine ⟨?_, addresses ▸ reads, unblocked.count.trans (check.count.trans (by rw [rows])), fun i none_ => ?_,
    fun i sock es met pay read view => ?_⟩
  · have after := unblocked.fields
    have before := check.fields
    rw [installed] at before
    rw [before] at after
    rw [after]
    simp only [source4]
  · rw [unblocked.row, check.empty i (rows ▸ none_), Std.bind_ok, Option.map_none]
  · obtain ⟨sock₁, _, read₁, one⟩ := check.row i sock (rows ▸ read)
    obtain ⟨es', met', view', rechecked⟩ := one.entries es met pay view
    have same₁ := one.fields
    have read' : (uRowsSt mem).row next.rows i = ok (some { sock₁ with
        deferred := if s.deferred_at = core.num.U64.MAX then sock₁.deferred else false }) := by
      rw [unblocked.row, read₁, Std.bind_ok, Option.map_some, deferred]
    refine ⟨_, es', met', read', view', ?_, ?_⟩
    · rw [← source4, ← source6]; exact rechecked
    · rw [same₁]

end ColdWildcardManySyncTable

#print axioms udpSyncedTable_of_steps

end StackGlue.Poll
