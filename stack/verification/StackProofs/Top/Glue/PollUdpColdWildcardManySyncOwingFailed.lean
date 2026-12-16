import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark

/-! # A failed head leaves before a drain ends

When a run of native head drops ends with no failed head queued, each row whose
head had failed lost that head first, with the report that its IPv6 address was
unreachable. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySyncOwingFailed

variable {UM U P Rows Addr : Type}
private abbrev uRowsOf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The first entry of `drops` on row `i` is the head `sock` had, an ordinary
packet whose IPv6 lookup failed. -/
def FailedHeadReported (mem : memory.Memory UM U P Rows Addr)
    (drops : List ColdWildcardManyDrop) (i : Usize) (sock : Socket U P) : Prop :=
  ∃ d later es met pay, coldWildcardDropsAt drops i = d :: later ∧
    d.slot = i ∧ d.occ = none ∧ d.report = .IpResult (some i) (.Refused .AddressUnreachable6) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay

/-- A failed head is still queued after the drops, or it was the first to leave
its row. -/
theorem ColdWildcardDrops.failed_head {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize}
    {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    {i : Usize} {sock : Socket U P}
    (read : (uRowsOf mem).row rows i = ok (some sock)) (failed : sock.wait_v6 = .Failed) :
    (uRowsOf mem).row rows' i = ok (some sock) ∨ FailedHeadReported mem drops i sock := by
  induction gone with
  | nil => exact .inl read
  | @cons _ _ _ _ _ _ d later first _ ih =>
    by_cases here : d.slot = i
    · subst here
      obtain ⟨old, _, es, met, pay, hOld, _, cause, view, _⟩ := first.head
      obtain rfl := Option.some.inj (Library.ok_inj (hOld.symm.trans read))
      cases cause with
      | unfit notFailed => exact (notFailed failed).elim
      | unresolved _ ordinary report =>
        exact .inr ⟨d, _, es, met, pay, by rw [coldWildcardDropsAt_cons, ite_eq_left rfl],
          rfl, ordinary, report, view⟩
    · refine (ih ((first.other i (Ne.symm here)).trans read)).imp id ?_
      rintro ⟨e, rest, es, met, pay, at_, others⟩
      exact ⟨e, rest, es, met, pay, by rw [coldWildcardDropsAt_cons, ite_eq_right here, at_], others⟩

end ColdWildcardManySyncOwingFailed

#print axioms ColdWildcardDrops.failed_head

end StackGlue.Poll
