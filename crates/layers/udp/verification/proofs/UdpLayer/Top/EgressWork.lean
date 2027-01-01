import UdpLayer.Effect.Emit
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.Unsent
import UdpLayer.Top.PullWork

/-! # The work of a prepared datagram

From any table that reads back, `prepare` keeps it readable and does not raise `pullWork`. What
becomes of the datagram it offers lowers `pullWork`: it is deferred, waits for a lookup and is
deferred, is refused (`unsent`), or is sent (`emit`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpLayerSim UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {n : Usize} {now : U64} {s v next : Udp X M P R AD}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}

/-- `prepare` keeps a readable table and never raises `pullWork`. -/
theorem udp_prepare_work_le (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {o : Prepared}
    (table : TableReads mem n s) (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (o, v)) :
    TableReads mem n v ∧ pullWork mem n now v ≤ pullWork mem n now s := by
  have after {s1 : Udp X M P R AD} {turn : Option Usize} (next : NextTurn mem s now turn s1) (chosen : Usize) :
      TableReads mem n { s1 with chosen } ∧ pullWork mem n now { s1 with chosen } ≤ pullWork mem n now s :=
    have turned := table.turned (rows_ok rows) next
    ⟨turned.table.chosen chosen, pullWork_le turned.burst_le turned.send_error turned.free_le⟩
  cases prepares_of_prepare mem run with
  | owed => exact ⟨table.chosen _, le_refl _⟩
  | idle _ turn | empty _ turn | unfit _ turn | ready _ turn => exact after turn _

/-- What `prepare` offers is the next datagram of the socket it chose. -/
private structure Offered (mem : memory.Memory X M P R AD) (n : Usize) (now : U64) (s v : Udp X M P R AD) (len : Usize) :
    Prop where
  table : TableReads mem n v
  burst_le : burst mem n v ≤ burst mem n s
  free_le : free mem n now v ≤ free mem n now s
  quiet : v.send_error = none
  free_ : s.send_error = none
  queued : QueuedAt mem v.rows n v.chosen
  sized : ∃ m, Udp.first mem v v.chosen = ok (some m) ∧ HEADER + m.len = ok len

private theorem offered (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, v)) : Offered mem n now s v hd.len := by
  cases prepares_of_prepare mem run with
  | @ready at_ _ m s1 _ _ _ free_ turn first _ _ _ total _ =>
    have turned := table.turned (rows_ok rows) turn
    exact ⟨turned.table.chosen _, turned.burst_le, turned.free_le, turned.send_error.trans free_, free_, turned.next _ rfl,
      m, first, total⟩

/-- A step that keeps what is queued and readies fewer lowers the work of a prepared datagram. -/
private theorem Offered.lowered {len : Usize} (offer : Offered mem n now s v len) (queued : burst mem n next ≤ burst mem n v)
    (owed : next.send_error = v.send_error) (ready : free mem n now next < free mem n now v) :
    pullWork mem n now next < pullWork mem n now s := by
  have errors : errs next = errs s := by unfold errs; rw [owed, offer.quiet, offer.free_]
  have := offer.burst_le
  have := offer.free_le
  unfold pullWork
  omega

private theorem before_end (early : now.val < U64.max) : now < core.num.U64.MAX := by
  change now.val < core.num.U64.MAX.val
  simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using early

/-- Deferring a prepared datagram before the end of time keeps the table readable and lowers `pullWork`. -/
theorem udp_deferred_work_lt (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : TableReads mem n s) (early : now.val < U64.max) (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, v))
    (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem v now = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have offer := offered rows table run
  obtain ⟨_, ran, drains, owed, less⟩ := deferred_step (rows_ok rows) offer.table offer.queued (before_end early)
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at defer
  obtain rfl := Library.ok_inj (ran.symm.trans defer)
  exact ⟨drains.reads offer.table, offer.lowered drains.burst_le owed less⟩

/-- Marking a prepared datagram as waiting for IPv6 lookup and then deferring it before the end of
time keeps the table readable and lowers `pullWork`. -/
theorem udp_waiting_v6_deferred_work_lt
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {marked : Udp X M P R AD} {hop : U128}
    (table : TableReads mem n s) (early : now.val < U64.max) (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, v))
    (waits : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem v hop = ok marked) (defer : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem marked now = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have offer := offered rows table run
  obtain ⟨_, ran, drains, queued⟩ := waiting_step (rows_ok rows) (.of_chain metas) offer.table offer.queued hop
  obtain rfl := Library.ok_inj (ran.symm.trans waits)
  obtain ⟨_, ran, later, owed, less⟩ := deferred_step (rows_ok rows) (drains.reads offer.table) queued (before_end early)
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at defer
  obtain rfl := Library.ok_inj (ran.symm.trans defer)
  exact ⟨later.reads (drains.reads offer.table), offer.lowered (later.burst_le.trans drains.burst_le) owed
    (less.trans_le (drains.free_le (.inl rfl)))⟩

/-- Refusing a prepared datagram (`unsent`) keeps the table readable and lowers `pullWork`. -/
theorem udp_unsent_work_lt
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {why : fictionet_interface_datagrams.SendRefusal}
    (table : TableReads mem n s) (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, v))
    (refuse : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent mem v now why = ok next) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have offer := offered rows table run
  obtain ⟨_, _, _, _, refused, _, rfl⟩ := (unsent_effect ..).1 refuse
  obtain ⟨_, ran, drains, fewer⟩ := refuse_step (rows_ok rows) (.of_chain metas) (.of_chain payload)
    (offer.table.chosen core.num.Usize.MAX) offer.queued
  obtain rfl := Library.ok_inj (ran.symm.trans refused)
  have after := drains.reads (offer.table.chosen _)
  exact ⟨⟨after.count, after.views, after.addresses, after.bootstrap⟩,
    pullWork_lt (fewer.trans_le offer.burst_le) ((drains.free_le (.inl rfl)).trans offer.free_le)⟩

/-- Emitting a prepared datagram keeps the table readable and lowers `pullWork`. -/
theorem udp_emit_work_lt
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {out out' : Slice U8}
    (table : TableReads mem n s) (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (some hd, v)) (size : out.length = hd.len.val)
    (emit : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem v now out = ok (next, out')) :
    TableReads mem n next ∧ pullWork mem n now next < pullWork mem n now s := by
  have offer := offered rows table run
  have laws := rows_ok rows
  obtain ⟨inside, sock, read, more⟩ := offer.queued
  obtain ⟨_, _, access⟩ := laws.law.agree v.rows v.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨_, _, rfl, left_, _⟩ := emit_run mem emit
  cases left_ with
  | kept chosen misfit =>
    obtain ⟨m, first, total⟩ := offer.sized
    cases (first_effect mem _ _ _).1 first with
    | socket row next =>
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj (access.row_mut.symm.trans chosen)
      obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans read))
      have whole : Slice.len out = hd.len := UScalar.eq_of_val_eq ((Slice.len_val out).trans size)
      exact (misfit _ m rfl next (whole ▸ total)).elim
  | sent chosen taken =>
    obtain ⟨is, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans chosen)
    cases is
    obtain ⟨_, ran, drains⟩ := drop_step laws (.of_chain metas) (.of_chain payload) inside
      (offer.table.views _ sock inside read) access.row_mut more
    obtain rfl := Library.ok_inj (ran.symm.trans taken)
    obtain ⟨drains, fewer⟩ := drains sock.waiting (by simp)
    have after := drains.reads offer.table
    exact ⟨⟨after.count, after.views, after.addresses, after.bootstrap⟩,
      pullWork_lt (fewer.trans_le offer.burst_le) ((drains.free_le (.inl rfl)).trans offer.free_le)⟩

#print axioms udp_prepare_work_le
#print axioms udp_deferred_work_lt
#print axioms udp_waiting_v6_deferred_work_lt
#print axioms udp_unsent_work_lt
#print axioms udp_emit_work_lt

end UdpLayerTop
