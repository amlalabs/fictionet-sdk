import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFrame

/-! # Native `Udp.refuse` on a row with queued cold UDP wildcards

`refuse_takes_head` reads the native call. `ColdWildcardManyBody.pop_wildcard`
and `.pop_ordinary` give the many-wildcard table after it, by whether the head
was a tracked wildcard. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizePop

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizePop (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Udp.refuse` takes the first entry off row `i` and clears its IPv6 wait. -/
structure UdpRefuseHead (mem : memory.Memory UM U P Rows Addr) (s s' : UdpState) (i : Usize)
    (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (tx' : Queue U P) :
    Prop where
  frame : s' = { s with rows := s'.rows }
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    tx' es met pay
  count : (uRowsSizePop mem).count s'.rows = (uRowsSizePop mem).count s.rows
  rowAt : (uRowsSizePop mem).row s'.rows i = ok (some { sock with tx := tx', wait_v6 := .None })
  rowOther : ∀ j, j ≠ i → (uRowsSizePop mem).row s'.rows j = (uRowsSizePop mem).row s.rows j

theorem refuse_takes_head {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSizePop mem))
    {s s' : UdpState} {i : Usize} {sock : Socket U P} {m : Meta} {es : List Meta}
    {met : Slice Meta} {pay : Slice U8}
    (hRow : (uRowsSizePop mem).row s.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: es) met pay)
    (run : Udp.refuse mem s i = ok s') :
    ∃ tx', UdpRefuseHead mem s s' i sock es met pay tx' := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, hMut, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, hRead, hMut'⟩ := rows.law.agree s.rows i
  cases (Library.ok_pair_inj (hMut'.symm.trans hMut)).1
  rw [hRow] at hRead; obtain rfl := (Library.ok_inj hRead).symm
  obtain ⟨tx', hPop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨popped, hPop', vPop⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
  obtain rfl : popped = tx' := Library.ok_inj (hPop'.symm.trans hPop)
  have written := rows.law.write s.rows i sock back hMut { sock with tx := popped, wait_v6 := .None }
  exact ⟨_, rfl, vPop, written.count, by simpa using written.rows i,
    fun j hj => by simpa [hj] using written.rows j⟩

end ColdWildcardManySizePop

#print axioms refuse_takes_head
end StackGlue.Poll
