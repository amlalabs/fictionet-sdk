import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateQueues
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper

/-! # The next native recheck leaves no late entry

`configure` and a change of an IPv6 address change the stack's stamp. The next poll then
runs `sync_sockets_slow`, which ends in `Udp.check_sources` over the whole table.
`set_any_ip` alone does not change the stamp: see `stack_set_any_ip_keeps_stamp`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Layer

variable {UM U P Rows Addr : Type}

/-- Every queue reads as a ring of datagrams, each from an address of its remote's
family. Every accepted send queues one so. -/
def UdpQueuesPlain (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) : Prop :=
  ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) → ∃ es met pay,
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst row.tx es met pay ∧
    ∀ m ∈ es, same_family m.local m.remote = ok true

/-- Each row of `u'` was a row of `u`. -/
theorem UdpRowsAged.back {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {before after : Rows}
    (aged : UdpRowsAged mem before after) {i : Usize} {row' : Socket U P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some row')) :
    ∃ row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row before i = ok (some row) ∧ UdpRowAged mem row row' := by
  obtain ⟨o, _, here, _⟩ := law.1 before i
  cases o with
  | none => cases Library.ok_inj (read.symm.trans (aged.none_ i here))
  | some row =>
    obtain ⟨next, there, one⟩ := aged.some_ i row here
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans there))
    exact ⟨row, here, one⟩

/-- Aging keeps the family of every datagram that stays. -/
theorem UdpTxAged.plain {mem : memory.Memory UM U P Rows Addr} {q q' : Queue U P} (aged : UdpTxAged mem q q')
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (plain : ∀ m ∈ es, same_family m.local m.remote = ok true) :
    ∃ es' met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      q' es' met' pay' ∧ ∀ m ∈ es', same_family m.local m.remote = ok true := by
  induction aged with
  | refl => exact ⟨es, met, pay, view, plain⟩
  | popped _ ran ih =>
    obtain ⟨es', met', pay', mid, all⟩ := ih
    exact ⟨_, _, _, udpTxPop_view ran mid, fun m h => all m (List.mem_of_mem_drop h)⟩
  | @reread mid next _ read ih =>
    obtain ⟨es', met', pay', mid_, all⟩ := ih
    obtain ⟨es'', met'', now, runs⟩ := read.view mid_
    refine ⟨es'', met'', pay', now, fun m h => ?_⟩
    obtain ⟨old, new, readOld, readNew, size, each⟩ := read.entries
    obtain rfl := Library.ok_inj (mid_.hmeta.symm.trans readOld)
    obtain rfl := Library.ok_inj (now.hmeta.symm.trans readNew)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
    have same_ : es''.length = es'.length := by simpa using congrArg List.length runs
    have hk' : k < es'.length := same_ ▸ hk
    obtain ⟨entry, there⟩ := each _ _ (mid_.slots k hk')
    have here := now.slots k hk
    have start : next.start = mid.start := by rw [read.queue]
    rw [start, size, there] at here
    rw [← Option.some.inj here]
    have one := all _ (List.getElem_mem hk')
    exact one

theorem UdpQueuesPlain.aged {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {u u' : Udp UM U P Rows Addr}
    (plain : UdpQueuesPlain mem u) (aged : UdpRowsAged mem u.rows u'.rows) : UdpQueuesPlain mem u' := by
  intro i row' read
  obtain ⟨row, before, one⟩ := aged.back law read
  obtain ⟨es, met, pay, view, all⟩ := plain i row before
  exact one.tx.plain view all

/-- The same queues and the same host fields: what is late does not change. -/
theorem UdpNoLate.same {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {u u' : Udp UM U P Rows Addr}
    (none_ : UdpNoLate mem u) (same_ : UdpSameQueues mem u.rows u'.rows) (s4 : u'.source4 = u.source4)
    (s6 : u'.source6 = u.source6) (list : u'.addresses = u.addresses) : UdpNoLate mem u' := by
  rintro i k m ⟨row', es, met, pay, read, view, here⟩ late
  obtain ⟨o, _, before, _⟩ := law.1 u.rows i
  cases o with
  | none => cases Library.ok_inj (read.symm.trans ((same_ i).1 before))
  | some row =>
    obtain ⟨d, after⟩ := (same_ i).2 row before
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans after))
    refine none_ i k m ⟨row, es, met, pay, before, view, here⟩ ⟨late.toUdpHeldEntry, ?_⟩
    have gone := late.gone
    unfold udpCheckNow at gone ⊢
    rw [← s4, ← s6, ← list]; exact gone

/-- An entry that is not marked `.Held` does not become late in a recheck. -/
theorem queueRechecked_not_late {mem : memory.Memory UM U P Rows Addr} {u' : Udp UM U P Rows Addr} {m m' : Meta}
    {a : AddressLists} (family : same_family m.local m.remote = ok true)
    (reads : ReadsAs mem.AddressListInst u'.addresses a) (checked : QueueRechecked u'.source4 u'.source6 a m m') :
    ¬ UdpLateEntry mem u' m' := by
  intro late
  obtain ⟨port, tos, hop, df, marked⟩ := late.entry
  have gone := late.gone
  obtain ⟨rest, written⟩ := checked
  have place : m'.local = m.local := by rw [rest]
  unfold udpCheckNow at gone
  rw [check_eq reads, place] at gone
  cases entry : m.entry with
  | Datagram => rw [entry, marked] at written; cases written
  | Outbound sp sc tos' hl df' =>
    rw [entry] at written
    cases sc with
    | Unspecified | Revoked => rw [marked] at written; cases written
    | Unchecked | Held | Withdrawn =>
      obtain ⟨now, written, is_⟩ := written
      rw [← is_ family, Library.ok_inj gone, marked] at written
      injection written with _ written
      by_cases named : namedSource m.local = true <;> simp [recheckOf, named] at written

/-- The whole-table recheck: the same datagrams at the same places, each entry checked
again at the host fields `u'` has, and none late. -/
theorem udpCheckSources_no_late {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {u u' : Udp UM U P Rows Addr} {a : AddressLists} (plain : UdpQueuesPlain mem u)
    (reads : ReadsAs mem.AddressListInst u.addresses a) (ran : Udp.check_sources mem u = ok u') :
    UdpNoLate mem u' ∧ UdpQueuesPlain mem u' ∧
      ∀ i k m, UdpQueuedAt mem u i k m → ∃ m', UdpQueuedAt mem u' i k m' ∧
        QueueRechecked u'.source4 u'.source6 a m m' := by
  have aged := udpCheckSources_aged storage ran
  have each : ∀ i row, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some row) →
      ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        row.tx es met pay → u'.addresses = u.addresses ∧ ∃ row' es' met',
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u'.rows i = ok (some row') ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          row'.tx es' met' pay ∧ List.Forall₂ (QueueRechecked u'.source4 u'.source6 a) es es' := by
    intro i row read es met pay view
    obtain ⟨fields, row', checked, after⟩ := udpCheckSources_row storage.rows reads ran read
    obtain ⟨es', met', view', all⟩ := socketCheckSource_entries (UdpLayerRfc.Lawful.of_chain storage.metas) view reads checked
    have s4 : u'.source4 = source4Of u.source4 a := by rw [fields]
    have s6 : u'.source6 = u.source6 := by rw [fields]
    exact ⟨by rw [fields], row', es', met', after, view', by rw [s4, s6]; exact all⟩
  refine ⟨?_, plain.aged storage.rows aged, ?_⟩
  · rintro i k m' ⟨row', es', met', pay', read', view', here⟩ late
    obtain ⟨row, read, _⟩ := aged.back storage.rows read'
    obtain ⟨es, met, pay, view, family⟩ := plain i row read
    obtain ⟨list, row₂, es₂, met₂, read₂, view₂, all⟩ := each i row read es met pay view
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read₂))
    obtain rfl := Library.ok_inj (view'.hmeta.symm.trans view₂.hmeta)
    obtain ⟨lt₁, rfl⟩ := List.getElem?_eq_some_iff.mp here
    have lt : k < es₂.length := (view'.len.symm.trans view₂.len) ▸ lt₁
    rw [Option.some.inj ((view'.slots k lt₁).symm.trans (view₂.slots k lt))] at late
    have lt' : k < es.length := all.length_eq ▸ lt
    have one := (List.forall₂_iff_get.mp all).2 k lt' lt
    simp only [List.get_eq_getElem] at one
    exact queueRechecked_not_late (family _ (List.getElem_mem lt')) (by rw [list]; exact reads) one late
  · rintro i k m ⟨row, es, met, pay, read, view, here⟩
    obtain ⟨_, row', es', met', read', view', all⟩ := each i row read es met pay view
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp here
    have lt' : k < es'.length := all.length_eq ▸ lt
    have one := (List.forall₂_iff_get.mp all).2 k lt lt'
    simp only [List.get_eq_getElem] at one
    exact ⟨es'[k], ⟨row', es', met', pay, read', view', List.getElem?_eq_getElem lt'⟩, one⟩

end Layer

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp

private theorem udpSetSizesAll_aged {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    {before sized : sockets.udp.UdpSockets UM UE U P Rows Addr} {s4 s6 : Usize} {now : U64}
    (sizes : sockets.udp.UdpSockets.set_sizes udp before s4 s6 now = ok sized) :
    UdpRowsAged (memOf udp) before.udp.rows sized.udp.rows := by
  unfold sockets.udp.UdpSockets.set_sizes at sizes
  obtain ⟨out0, loop0, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨mid, resized, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, _, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨_, _, sizes⟩ := Library.bind_ok_inv sizes
  obtain ⟨out1, loop1, sizes⟩ := Library.bind_ok_inv sizes
  cases Library.ok_inj sizes
  obtain ⟨drain0, _⟩ := set_sizes_loop0_to_drain udp _ _ out0 loop0
  obtain ⟨drain1, _⟩ := set_sizes_loop1_to_drain udp _ mid out1 loop1
  exact (udpErrorDrain_aged storage drain0).trans ((udpSetSizes_aged storage resized).trans (udpErrorDrain_aged storage drain1))

/-- A sync that runs: no entry is late when it returns. -/
theorem udpSyncSlow_no_late {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp))
    (lists : ∀ x : Addr, ∃ a, ReadsAs (memOf udp).AddressListInst x a)
    {cfg : iface.InterfaceOf R MB} {before after : Socks} (plain : UdpQueuesPlain (memOf udp) before.udp.udp)
    (ran : iface.InterfaceOf.sync_sockets_slow tcp udp cfg before = ok after) :
    UdpNoLate (memOf udp) after.udp.udp ∧ UdpQueuesPlain (memOf udp) after.udp.udp := by
  have aged := (udpSyncSlow_aged storage ran).rows
  refine ⟨?_, plain.aged storage.rows aged⟩
  unfold iface.InterfaceOf.sync_sockets_slow at ran
  obtain ⟨⟨v4, v6⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨addresses, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨sized, sizes, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨checked, checks, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at ran
  rw [Std.bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨open_, unblocked, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have first := udpSetSizesAll_aged storage sizes
  have sizedPlain : UdpQueuesPlain (memOf udp) sized.udp := plain.aged storage.rows first
  obtain ⟨a, reads⟩ := lists sized.udp.addresses
  have none_ := (udpCheckSources_no_late storage sizedPlain reads checks).1
  unfold sockets.udp.UdpSockets.unblock at unblocked
  split at unblocked
  · unfold sockets.udp.UdpSockets.unblock_cold at unblocked
    obtain ⟨cleared, clears, unblocked⟩ := Library.bind_ok_inv unblocked
    cases Library.ok_inj unblocked
    change Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked (memOf udp) checked = ok cleared at clears
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at clears
    split at clears
    all_goals
      obtain ⟨fields, same_⟩ := udpClearDeferred_queues storage.rows clears
      exact none_.same storage.rows same_ (by rw [fields]) (by rw [fields]) (by rw [fields])
  · cases Library.ok_inj unblocked; exact none_

end StackGlue.Poll
