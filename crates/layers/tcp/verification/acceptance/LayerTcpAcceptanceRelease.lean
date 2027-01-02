import RfcAcceptance
import LayerTcpAcceptance.ReleaseMutants
import LayerTcpAcceptance.BelowProof
import LayerTcpAcceptance.CallAnswersProof
import LayerTcpAcceptance.ClosedWindowAck
import LayerTcpAcceptance.EphemeralPort
import LayerTcpAcceptance.HeapStorage
import LayerTcpAcceptance.ConstructorMeets
import LayerTcpAcceptance.HeldNamesProof
import LayerTcpAcceptance.InUseHold
import LayerTcpAcceptance.LetGoProof
import LayerTcpAcceptance.PlaceCallsProof
import LayerTcpAcceptance.SettleAnswersHold
import LayerTcpAcceptance.StackCallsMutants
import LayerTcpAcceptance.StackCallsProof
import LayerTcpAcceptance.MemoryOfEachCall
import LayerTcpAcceptance.OneSizeHolds
import LayerTcpAcceptance.WrongSizes
import LayerTcpAcceptance.CallAnswersWrong
import LayerTcpAcceptance.RefitKeepsBuffer
import LayerTcpAcceptance.ConstructorWrong

/-! # RFC acceptance: TCP's release theorem

`TcpTop.tcp_meets_rfc`: from any configuration and arenas the constructor takes, on lawful storage
whose row table can say how many places it has, what the translated layer does in its two traits,
in the host calls of RFC 9293 3.9.1 and in the pull of the reports TCP owes is allowed by RFC 9293.
It does not cover when the constructor gives a host, the answer of `Tcp::settle` and `Tcp::refit`, a device MTU
changed after the start, CLOSE and ABORT as the stack makes them, nor the other calls, reads and
answers listed at the head of `TcpLayer/Top/Calls/MeetsRfc.lean`.

* The witness is `net`'s borrowed storage; `borrow_gives_host` starts a host there, with the limits
  of `net`'s crate example on a device of IP MTU 1500.
* `borrow_meets_rfc_release` and `heap_meets_rfc_release` are the theorem on the two storages that
  run, `net`'s borrowed one and its vectors, with every premise proven.
* The mutant drops every arrival without a word.
* `startTcp_gives_hosts` says when the constructor gives a host (`LayerTcpAcceptance/Constructor.lean`).

`LayerTcpAcceptance/ReleaseMutants.lean` proves more about what the theorem sees of `Tcp::settle`
and `Tcp::refit`: false when one of them does not return (`failing_settle_refused`, `failing_refit_refused`), still true
of a `Tcp::settle` that answers `true` and clears nothing (`settle_yes_unchecked`), and when both always answer `false`
(`settle_no_unchecked`).
A `Tcp::refit` that answers `true` and leaves the old memory in the place is refused by the answers of the calls
(`kept_memory_refused`, in `LayerTcpAcceptance/RefitKeepsMemory.lean`), and so is one that keeps only the send or only the
receive buffer (`kept_send_buffer_refused`, `kept_receive_buffer_refused`, in `LayerTcpAcceptance/RefitKeepsBuffer.lean`).

`#stack_shape` refuses the theorem; `#guard_msgs` fails this file if what it says changes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpLayerAcceptance

/-- The row table of `net`'s borrowed storage says how many places it has. -/
theorem borrow_counts : TcpTop.Counts borrowMem := TcpTop.borrowed_slices_count

/-- What `net`'s crate example gives a new TCP host, on a device of IP MTU 1500. -/
noncomputable def borrowInit : TcpTop.TcpInit Unit (Slice U8) (Slice assemble.Run)
    (Slice (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { config := borrowConfig, arenas := borrowArenas, key := borrowKey
    cookieKey := none, deviceMtu := ⟨1500#u32, .inr ⟨by decide, by decide⟩⟩ }

/-- The constructor gives a host for it. -/
theorem borrow_gives_host :
    TcpTop.startTcp borrowMem borrowInit = ok (some { borrowHost with device_mtu := 1500#u32 }) := by
  have made : Tcp.new borrowMem borrowInit.config borrowInit.arenas borrowInit.key =
      ok (some borrowHost) := borrow_new
  have placed : Tcp.set_device_mtu borrowMem borrowHost borrowInit.deviceMtu.val =
      ok { borrowHost with device_mtu := 1500#u32 } := rfl
  have unkeyed : borrowInit.cookieKey = none := rfl
  simp only [TcpTop.startTcp, made, unkeyed, placed, bind_ok]

/-- The release theorem on that storage. -/
theorem borrow_meets_rfc_release : type_of% (TcpTop.tcp_meets_rfc borrowMem borrow_buf_lawful
    borrow_runs_lawful borrow_rows_lawful borrow_owed_lawful borrow_more borrow_counts) :=
  TcpTop.tcp_meets_rfc borrowMem borrow_buf_lawful borrow_runs_lawful borrow_rows_lawful
    borrow_owed_lawful borrow_more borrow_counts

/-- The release theorem on vectors, `net`'s heap storage (`heap_gives_host` starts a host there). -/
theorem heap_meets_rfc_release : type_of% (TcpTop.tcp_meets_rfc heapMem heap_laws.buf
    heap_laws.runs heap_laws.rows heap_laws.owed heap_laws.more heap_counts) :=
  TcpTop.tcp_meets_rfc heapMem heap_laws.buf heap_laws.runs heap_laws.rows heap_laws.owed heap_laws.more
    heap_counts

#print axioms borrow_gives_host
#print axioms heap_gives_host
#print axioms heap_meets_rfc_release
#print axioms borrow_meets_rfc_release
#print axioms release_as_it_runs
#print axioms dropped_arrival_refused
#print axioms failing_settle_refused
#print axioms settle_yes_unchecked
#print axioms settle_no_unchecked
#print axioms startTcp_gives_hosts

end TcpLayerAcceptance

#rfc_acceptance TcpTop.tcp_meets_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Slice (conn.Conn (Slice U8) (Slice assemble.Run)),
    Slice Owed, TcpLayerAcceptance.borrowMem, TcpLayerAcceptance.borrow_buf_lawful,
    TcpLayerAcceptance.borrow_runs_lawful, TcpLayerAcceptance.borrow_rows_lawful,
    TcpLayerAcceptance.borrow_owed_lawful, TcpLayerAcceptance.borrow_more, TcpLayerAcceptance.borrow_counts, trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple :=
    fun mem => TcpLayerAcceptance.dropsArrivals mem)
  (refutes := fun claim => TcpLayerAcceptance.dropped_arrival_refused fun mem laws counts => by
    simpa only [TcpLayerAcceptance.settlesBy_runs] using
      (TcpTop.written_out_iff mem (TcpLayerAcceptance.dropsArrivals mem)
        (TcpLayerTopJoin.tcpHostApiWithSettleOn mem)).mpr
          (claim mem laws.buf laws.runs laws.rows laws.owed laws.more counts))
  (pin := 5292210477070672395)

/-- `borrow_gives_host`, as `#stack_shape` takes it. -/
theorem TcpLayerAcceptance.release_starts :
    ∃ s, TcpTop.startTcp TcpLayerAcceptance.borrowMem TcpLayerAcceptance.borrowInit = ok (some s) :=
  ⟨_, TcpLayerAcceptance.borrow_gives_host⟩

/--
error: #stack_shape TcpTop.tcp_meets_rfc refused:
B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built
B1 (hypotheses): buf is a storage form on [mem], which is not storage the constructor or the layer takes: Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
B1 (hypotheses): runs is a storage form on [mem], which is not storage the constructor or the layer takes: Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
B1 (hypotheses): rows is a storage form on [mem], which is not storage the constructor or the layer takes: Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
B1 (hypotheses): owed is a storage form on [mem], which is not storage the constructor or the layer takes: Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst
B1 (hypotheses): more names [mem] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: ∀ (table : Rw) (size : Usize), ∃ answer table', mem.more_sent table size = ok (answer, table') ∧ Machines.Storage.RowsAg …
B1 (hypotheses): counts names [mem] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, Machines.Storage.GrowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: ∀ (t : Rw), ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t = ok n
B2 (a configuration the constructor accepts): TcpLayerAcceptance.release_starts cannot be checked: the statement has no constructor answer
C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of [Machines.Calls.MeetsRfc, Machines.Calls.StackMeetsRfc]: it is written by hand, with 0 antecedents of its own
-/
#guard_msgs in
#stack_shape TcpTop.tcp_meets_rfc (starts := TcpLayerAcceptance.release_starts)
