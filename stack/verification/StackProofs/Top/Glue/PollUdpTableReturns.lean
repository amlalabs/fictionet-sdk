import StackProofs.Top.Glue.PollUdpUnblocked
import UdpLayer.Top.CheckSources

/-! # What the UDP table must read for `check_sources` to return

The rows, a FIFO view of each send queue, the address list and the bootstrap mode. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev rowsRt (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What these calls read of a table. -/
structure UdpTableReads (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState) : Prop where
  count : (rowsRt mem).count u.rows = ok n
  views : ∀ i sock, i.val < n.val → (rowsRt mem).row u.rows i = ok (some sock) → ∃ es met pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay
  addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst u.addresses a
  bootstrap : ∃ b, mem.BOOTSTRAP = ok b ∧ u.bootstrap.mode = b

/-- The check of the queued sources returns, at any sources the layer holds. -/
theorem udp_check_sources_returns {mem : memory.Memory UM U P Rows Addr}
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk (rowsRt mem)) {u : UdpState} {n : Usize} (table : UdpTableReads mem n u) :
    ∃ next, Udp.check_sources mem u = ok next ∧ UdpTableReads mem n next := by
  obtain ⟨a, reads⟩ := table.addresses
  obtain ⟨rows, run, checked⟩ := UdpLayerTop.udp_check_sources metas laws table.count reads table.views
  refine ⟨_, run, checked.count, fun i sock' lt read => ?_, table.addresses, table.bootstrap⟩
  obtain ⟨old, _, acc⟩ := laws.law.agree u.rows i
  cases old with
  | none => cases Library.ok_inj ((checked.empty i (by simp) lt acc.row).symm.trans read)
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock lt acc.row
    obtain ⟨new, es', met', read', out⟩ := checked.row i sock es met pay (by simp) lt acc.row view
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨es', met', pay, out.view⟩

#print axioms udp_check_sources_returns

end StackGlue.Poll
