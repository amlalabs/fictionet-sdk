import UdpLayer.Effect.Refuse
import UdpLayer.Effect.Unsendable
import UdpLayer.Effect.Pull
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Lemmas.QueueWait
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Top.QueueFailedV6

/-! # A UDP table that reads back, and the steps on it

`TableReads`: the rows, send queues, address list and bootstrap mode of a table read back. From such
a table each small step of UDP returns, and gives no socket more to send (`Drains`): the choice of a
socket (`next_turn_returns`, `TableReads.turned`), a datagram dropped (`drop_step`, `refuse_step`),
the sources of a socket checked again (`rechecked_step`), a failed lookup reported
(`queue_failed_step`), a datagram that waits for a lookup (`waiting_step`) and a deferral
(`deferred_step`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The send queue of `sock` reads back as a FIFO. -/
def SendsRead (sock : Socket M P) : Prop :=
  ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay

/-- What a pull reads of a UDP table: `n` rows, a FIFO view of each occupied send queue, a readable
address list, and a bootstrap mode matching the memory. -/
structure TableReads (n : Usize) (s : Udp X M P R AD) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  views : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    SendsRead mem sock
  addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst s.addresses a
  bootstrap : ∃ b, mem.BOOTSTRAP = ok b ∧ s.bootstrap.mode = b

/-- `new` still reads back when `old` does, and holds no more datagrams, nor more that do not wait. -/
structure NoMore (new old : Socket M P) : Prop where
  reads : SendsRead mem old → SendsRead mem new
  queued : new.tx.len.val ≤ old.tx.len.val
  ready : new.tx.len.val - new.waiting.val ≤ old.tx.len.val - old.waiting.val

theorem NoMore.refl (sock : Socket M P) : NoMore mem sock sock := ⟨id, le_refl _, le_refl _⟩

/-- The step from `s` to `s'` gives no socket more to send. -/
structure Drains (n : Usize) (s s' : Udp X M P R AD) : Prop where
  rows : EachSocket mem (NoMore mem) s.rows s'.rows n
  addresses : s'.addresses = s.addresses
  bootstrap : s'.bootstrap = s.bootstrap

variable {mem} {n i : Usize} {now : U64} {s s' : Udp X M P R AD}

/-- Which row is chosen is not read. -/
theorem TableReads.chosen (table : TableReads mem n s) (chosen : Usize) : TableReads mem n { s with chosen } :=
  ⟨table.count, table.views, table.addresses, table.bootstrap⟩

theorem Drains.reads (h : Drains mem n s s') (table : TableReads mem n s) : TableReads mem n s' where
  count := h.rows.count.trans table.count
  views i _ inside read :=
    let ⟨old, was, less⟩ := h.rows.back inside read
    less.reads (table.views i old inside was)
  addresses := h.addresses ▸ table.addresses
  bootstrap := h.bootstrap ▸ table.bootstrap

theorem Drains.burst_le (h : Drains mem n s s') : burst mem n s' ≤ burst mem n s :=
  total_le h.rows fun _ _ => NoMore.queued

/-- No more datagrams are ready at `now` when what is deferred stays so, or is deferred at `now`. -/
theorem Drains.free_le (h : Drains mem n s s') (when_ : s'.deferred_at = s.deferred_at ∨ s'.deferred_at = now) :
    free mem n now s' ≤ free mem n now s := by
  refine total_le h.rows fun new old less => ?_
  have := less.queued
  have := less.ready
  unfold UdpLayerNoHangs.ready
  rcases when_ with same_ | at_
  · rw [same_]
    split <;> omega
  · rw [ite_eq_left at_]
    split <;> omega

variable (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include laws

/-- One socket written back drains the table when it holds no more than it did. -/
theorem Drains.write {old new : Socket M P} {put : Option (Socket M P) → R}
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows i = ok (some old, put)) (less : NoMore mem new old) :
    Drains mem n s { s with rows := put (some new) } :=
  ⟨.write laws (NoMore.refl mem) edit less, rfl, rfl⟩

/-- What the choice of a socket at `now` leaves of a table that reads back. -/
structure Turned (mem : memory.Memory X M P R AD) (n : Usize) (now : U64) (s s1 : Udp X M P R AD) (turn : Option Usize) :
    Prop where
  table : TableReads mem n s1
  burst_le : burst mem n s1 ≤ burst mem n s
  free_le : free mem n now s1 ≤ free mem n now s
  send_error : s1.send_error = s.send_error
  same_turn : s1.turn = s.turn
  /-- The socket chosen holds a datagram that does not wait. -/
  next : ∀ i, turn = some i → QueuedAt mem s1.rows n i

/-- The choice of a socket returns. -/
theorem next_turn_returns (table : TableReads mem n s) (now : U64) : ∃ s1 turn, NextTurn mem s now turn s1 := by
  obtain ⟨s1, retried, left_, _⟩ := retry_at_spec laws table.count now
  obtain ⟨turn, next, _⟩ := next_sender_spec mem s1 n ((left_.rewaits laws).count.trans table.count) fun i =>
    let ⟨slot, _, access⟩ := laws.law.agree s1.rows i
    ⟨slot, access.row⟩
  exact ⟨s1, turn, retried, next⟩

theorem TableReads.turned (table : TableReads mem n s) {s1 : Udp X M P R AD} {turn : Option Usize}
    (next : NextTurn mem s now turn s1) : Turned mem n now s s1 turn := by
  obtain ⟨_, retried, left_, _⟩ := retry_at_spec laws table.count now
  obtain rfl := Library.ok_inj (retried.symm.trans next.retried)
  have rewaits := left_.rewaits laws
  have count := rewaits.count.trans table.count
  obtain ⟨_, found, seen⟩ := next_sender_spec mem _ n count fun i =>
    let ⟨slot, _, access⟩ := laws.law.agree _ i
    ⟨slot, access.row⟩
  obtain rfl := Library.ok_inj (found.symm.trans next.next)
  have free_le := free_le_of_retried left_
  obtain ⟨_, _, rfl, _⟩ := retry_at_writes next.retried
  refine ⟨⟨count, fun i sock inside read => ?_, table.addresses, table.bootstrap⟩,
    total_le rewaits fun _ _ same_ => (congrArg (·.len.val) same_.tx).le, free_le, rfl, rfl, ?_⟩
  · obtain ⟨old, was, same_⟩ := rewaits.back inside read
    unfold SendsRead
    rw [same_.tx]
    exact table.views i old inside was
  · rintro i rfl
    exact seen

/-- A datagram taken out of a socket's send queue: one fewer is queued, and no more are ready. -/
theorem drop_step
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {sock : Socket M P} {put : Option (Socket M P) → R} (inside : i.val < n.val) (reads : SendsRead mem sock)
    (edit : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows i = ok (some sock, put))
    {before : Usize} (here : before < sock.tx.len) :
    ∃ tx, Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx before = ok tx ∧
      ∀ waiting : Usize, waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0) →
        Drains mem n s { s with rows := put (some { sock with tx, waiting }) } ∧
          burst mem n { s with rows := put (some { sock with tx, waiting }) } < burst mem n s := by
  obtain ⟨es, met, pay, view⟩ := reads
  have len := view.len
  have here : before.val < sock.tx.len.val := here
  obtain ⟨tx, es', met', pay', out⟩ := remove_view _ _ _ _ metas payload view (before := before) (by omega)
  have fewer : tx.len.val = sock.tx.len.val - 1 := by
    have others := congrArg List.length out.others
    rw [List.length_map, List.length_eraseIdx, List.length_map, ite_eq_left (by omega)] at others
    rw [out.view.len, len, others]
  refine ⟨tx, out.call, fun waiting left_ => ⟨.write laws edit ⟨fun _ => ⟨_, _, _, out.view⟩, ?_, ?_⟩, ?_⟩⟩
  · simp only
    omega
  · have : before < sock.waiting ↔ before.val < sock.waiting.val := Iff.rfl
    simp only
    split at left_ <;> omega
  · obtain ⟨_, _, access⟩ := laws.law.agree s.rows i
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans edit)
    have wrote := laws.law.write s.rows i sock _ edit { sock with tx, waiting }
    refine total_lt laws inside access.row ((wrote.rows i).trans (ite_eq_left rfl)) ?_
      (fun j other => (wrote.rows j).trans (ite_eq_right other)) fun _ => le_refl _
    simp only
    omega

/-- `refuse` drops the datagram a socket sends next. -/
theorem refuse_step
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (table : TableReads mem n s) (queued : QueuedAt mem s.rows n i) :
    ∃ rows, Udp.refuse mem s i = ok { s with rows } ∧ Drains mem n s { s with rows } ∧
      burst mem n { s with rows } < burst mem n s := by
  obtain ⟨inside, sock, read, more⟩ := queued
  obtain ⟨_, put, access⟩ := laws.law.agree s.rows i
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨tx, drop, drains⟩ := drop_step laws metas payload inside (table.views i sock inside read) access.row_mut more
  exact ⟨_, (refuse_effect mem s i _).2 (.dropped access.row_mut drop), drains sock.waiting (by simp)⟩

/-- The sources of a socket are checked again. -/
theorem rechecked_step
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (table : TableReads mem n s) (inside : i.val < n.val) :
    ∃ rows, Rechecked mem s i rows ∧ Drains mem n s { s with rows } := by
  obtain ⟨slot, put, access⟩ := laws.law.agree s.rows i
  cases slot with
  | none =>
    refine ⟨put none, .none access.row_mut, ?_⟩
    rw [laws.none_back s.rows i put access.row_mut]
    exact ⟨.refl laws (NoMore.refl mem), rfl, rfl⟩
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock inside access.row
    obtain ⟨a, addresses⟩ := table.addresses
    obtain ⟨found, _, _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      metas sock view s.source4 s.source6 s.addresses a addresses
    refine ⟨put (some found), .some access.row_mut out.call, .write laws access.row_mut
      ⟨fun _ => ⟨_, _, _, out.view⟩, ?_, ?_⟩⟩
    · rw [out.tx_len]
    · rw [out.tx_len, out.waiting]

/-- With the report slot free, `queue_failed_v6` leaves it so, or drops the datagram it reports. -/
theorem queue_failed_step
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (table : TableReads mem n s) :
    ∃ next, Udp.queue_failed_v6 mem s = ok next ∧ Drains mem n s next ∧ next.deferred_at = s.deferred_at ∧
      (next = s ∨ burst mem n next < burst mem n s) := by
  obtain ⟨next, run, report⟩ := queue_failed_v6_spec mem metas payload laws table.count table.views
  refine ⟨next, run, ?_⟩
  cases report with
  | full | none => exact ⟨⟨.refl laws (NoMore.refl mem), rfl, rfl⟩, rfl, .inl rfl⟩
  | dropped _ inside read write view failed out fewer =>
    have here := (List.getElem?_eq_some_iff.1 (Option.map_eq_some_iff.1 failed).choose_spec.1).1
    obtain ⟨tx, call, drains⟩ := drop_step laws metas payload inside (table.views _ _ inside read) write
      (before := _) (show _ < _ from view.len ▸ here)
    obtain rfl := Library.ok_inj (call.symm.trans out.call)
    obtain ⟨drains, less⟩ := drains _ fewer
    exact ⟨⟨drains.rows, rfl, rfl⟩, rfl, .inr less⟩

/-- The datagram the chosen socket sends next waits for a lookup: as many are queued, and ready. -/
theorem waiting_step
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (table : TableReads mem n s) (queued : QueuedAt mem s.rows n s.chosen) (token : U128) :
    ∃ rows, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6 mem s token = ok { s with rows } ∧
      Drains mem n s { s with rows } ∧ QueuedAt mem rows n s.chosen := by
  obtain ⟨inside, sock, read, more⟩ := queued
  obtain ⟨_, put, access⟩ := laws.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨es, met, pay, view⟩ := table.views _ sock inside read
  obtain ⟨tx, _, run, _, waits⟩ := set_wait_view _ _ _ _ metas view sock.waiting (.Resolving token)
  have len : tx.len = sock.tx.len := UScalar.eq_of_val_eq (by rw [waits.len, view.len, List.length_mapIdx])
  refine ⟨_, waiting_for_v6_at mem access.row_mut run, .write laws access.row_mut ⟨fun _ => ⟨_, _, _, waits⟩, ?_, ?_⟩,
    inside, { sock with tx }, ((laws.law.write _ _ _ _ access.row_mut _).rows _).trans (ite_eq_left rfl), len ▸ more⟩
  all_goals simp only [len]; exact le_refl _

/-- One more datagram of the chosen socket waits at `now`: as many are queued, and one fewer is ready. -/
theorem deferred_step (table : TableReads mem n s) (queued : QueuedAt mem s.rows n s.chosen) (early : now < core.num.U64.MAX) :
    ∃ next, Udp.deferred_chosen mem s now = ok next ∧ Drains mem n s next ∧ next.send_error = s.send_error ∧
      free mem n now next < free mem n now s := by
  obtain ⟨inside, sock, read, more⟩ := queued
  obtain ⟨_, put, access⟩ := laws.law.agree s.rows s.chosen
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨_, one, run⟩ := UdpEffect.deferred_active mem table.count inside early access.row_mut
  cases one with
  | @socket _ new one =>
    have wrote := laws.law.write _ _ _ _ access.row_mut new
    have waits := one.waiting
    have less : NoMore mem new sock := by
      rw [one.others]
      refine ⟨id, le_refl _, ?_⟩
      simp only
      split at waits <;> omega
    exact ⟨_, run, ⟨(Drains.write laws access.row_mut less).rows, rfl, rfl⟩, rfl,
      free_lt laws inside rfl read ((wrote.rows _).trans (ite_eq_left rfl)) one more
        fun j other => (wrote.rows j).trans (ite_eq_right other)⟩

end UdpLayerTop
