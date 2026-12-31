import UdpLayer.Effect.CheckSource
import UdpLayer.Effect.QueueArrival
import UdpLayer.Lemmas.QueueWait
import UdpLayer.Top.EachRow
import UdpLayer.Top.PullWork
import UdpLayer.Top.TxAged
import UdpLayer.Top.Waiting

/-! # What a call that queues nothing to send does to the rows

`UdpRowsAged mem table after`: every row keeps the ends its socket is bound to and its permission to send from no
address, its send queue aged (`UdpTxAged`), and what waits to be received waits on, with arrivals behind it
(`UdpRxGrown`). `UdpAged` says it of UDP, and that a row with no port and nothing to send (`UdpRowIdle`) stays so. The
calls are in `Top/AgedCalls.lean`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What waits in the receive queue `q` waits in `q'`, in its order and with its octets, before what arrived since. -/
def UdpRxGrown (q q' : Queue M P) : Prop :=
  Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
  Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst →
  ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay →
    ∃ old more met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      q' (old ++ more) met' pay' ∧ old.map (waitingOf pay'.val) = es.map (waitingOf pay.val)

/-- The socket keeps its port, its addresses and its permission, and its send queue aged. -/
structure UdpRowAged (old new : Socket M P) : Prop where
  port : new.port = old.port
  address : new.address = old.address
  remote : new.remote = old.remote
  tx : UdpTxAged mem old.tx new.tx

/-- It keeps a permission it has, and its receive queue only grew. -/
structure UdpRowPolled (old new : Socket M P) : Prop extends UdpRowAged mem old new where
  permit : old.bootstrap = .Acquiring → new.bootstrap = .Acquiring
  rx : UdpRxGrown mem old.rx new.rx
  rxSizes : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst →
    Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst →
    SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.rx new.rx

abbrev UdpRowsAged : R → R → Prop := EachRow mem (UdpRowPolled mem)

/-- The row at `i`, if there is one, has no port and nothing to send, and UDP holds no refusal for it. -/
structure UdpRowIdle (s : Udp X M P R AD) (i : Usize) : Prop where
  read : ∃ held, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok held ∧
    ∀ sock ∈ held, sock.port = 0#u16 ∧ sock.tx.len = 0#usize
  unowed : s.send_error.isSome → s.send_error_at ≠ i

/-- A datagram is queued to send on the row at `i`. -/
def UdpRowWaits (s : Udp X M P R AD) (i : Usize) : Prop :=
  ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize

/-- The rows aged, and an idle one stays idle. -/
structure UdpAged (s s' : Udp X M P R AD) : Prop where
  rows : UdpRowsAged mem s.rows s'.rows
  idle : ∀ i, UdpRowIdle mem s i → UdpRowIdle mem s' i

variable {mem}

theorem UdpRxGrown.refl (q : Queue M P) : UdpRxGrown mem q q :=
  fun _ _ es met pay view => ⟨es, [], met, pay, by rwa [List.append_nil], rfl⟩

theorem UdpRxGrown.trans {a b c : Queue M P} (first : UdpRxGrown mem a b) (second : UdpRxGrown mem b c) :
    UdpRxGrown mem a c := by
  intro metas payloads es met pay view
  obtain ⟨old, more, _, _, view, kept⟩ := first metas payloads es met pay view
  obtain ⟨old', later, met', pay', view, kept'⟩ := second metas payloads _ _ _ view
  refine ⟨old'.take old.length, old'.drop old.length ++ later, met', pay', ?_, ?_⟩
  · rwa [← List.append_assoc, List.take_append_drop]
  · rw [List.map_take, kept', List.map_append, List.take_left' (by simp)]
    exact kept

/-- An arrival goes behind what waits, or changes nothing. -/
theorem UdpRxGrown.pushed {sock : Socket M P} {octets options ends port specific checksum taken q}
    (push : QueueArrivalPush mem sock octets options ends port specific checksum taken q) : UdpRxGrown mem sock.rx q := by
  intro metas payloads es met pay view
  cases push with
  | @mk payload _ _ _ push =>
    obtain ⟨b, _, out⟩ := push_view _ _ _ _ metas payloads view (UdpBuild.queueMeta ends.2 ends.1 port 0#usize 0#usize
      (.Datagram specific checksum (Slice.len options))) options payload
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans (queue_push_parts_of_run push))
    cases b with
    | false =>
      obtain ⟨rfl, _⟩ := out.full rfl
      exact UdpRxGrown.refl _ metas payloads es met pay view
    | true =>
      obtain ⟨_, done⟩ := out.queued rfl
      refine ⟨_, _, _, _, done.view, ?_⟩
      rw [List.map_map]
      exact List.map_congr_left fun e here => waitingOf_placedAt (done.keeps e here)

/-- Only the send queue of the socket changes, if anything does. -/
theorem UdpRowPolled.of_tx {sock : Socket M P} {tx waiting checked4 checked6} (aged : UdpTxAged mem sock.tx tx) :
    UdpRowPolled mem sock { sock with tx, waiting, checked4, checked6 } :=
  ⟨⟨rfl, rfl, rfl, aged⟩, id, .refl _, fun _ _ => .refl _⟩

theorem UdpRowPolled.refl (sock : Socket M P) : UdpRowPolled mem sock sock := .of_tx (.refl _)

theorem UdpRowPolled.trans {a b c : Socket M P} (first : UdpRowPolled mem a b) (second : UdpRowPolled mem b c) :
    UdpRowPolled mem a c :=
  ⟨⟨second.port.trans first.port, second.address.trans first.address, second.remote.trans first.remote,
    first.tx.trans second.tx⟩, second.permit ∘ first.permit, first.rx.trans second.rx,
    fun metas payloads => (first.rxSizes metas payloads).trans (second.rxSizes metas payloads)⟩

theorem UdpRowsAged.refl (table : R) : UdpRowsAged mem table table := EachRow.refl .refl table

theorem UdpRowsAged.trans {a b c : R} (first : UdpRowsAged mem a b) (second : UdpRowsAged mem b c) : UdpRowsAged mem a c :=
  EachRow.trans .trans first second

/-- One row is written back. -/
theorem UdpRowsAged.write (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {table : R} {at_ : Usize}
    {slot slot' : Option (Socket M P)} {back : Option (Socket M P) → R}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut table at_ = ok (slot, back))
    (edited : Option.Rel (UdpRowPolled mem) slot slot') : UdpRowsAged mem table (back slot') :=
  EachRow.write (rows_ok rows) .refl row edited

/-- The sources of its datagrams are checked again. -/
theorem UdpRowPolled.checked {sock new : Socket M P} {s4 s6 ad}
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok new) :
    UdpRowPolled mem sock new := by
  obtain ⟨_, _, _, checks, rfl⟩ := socket_check_source_writes run
  refine .of_tx (.rewritten (check_sources_rest _ _ _ _ _ checks) (fun metas => check_sources_sizes metas _ checks) fun metas _ _ _ view => ?_)
  obtain ⟨_, _, view, size, runs, _⟩ := check_sources_run _ _ _ _ _ metas view checks
  exact ⟨_, _, view, size, runs⟩

/-- The permission to send its datagrams from no address ends. -/
theorem UdpTxAged.revoked {q q' : Queue M P} {port : U16}
    (run : Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q port = ok q') :
    UdpTxAged mem q q' := .rewritten (revoke_rest _ _ _ _ run) (fun metas => revoke_unspecified_sizes metas _ run) fun metas _ _ _ view => by
  obtain ⟨_, _, out⟩ := revoke_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view port
  obtain rfl := Library.ok_inj (out.call.symm.trans run)
  exact ⟨_, _, out.view, out.room _ view.hmeta, by
    rw [List.map_map]; exact List.map_congr_left fun m _ => by rw [Function.comp_apply, revokeMeta_rest]; rfl⟩

/-- A neighbour lookup is written to one of its datagrams. -/
theorem UdpTxAged.marked {q q' : Queue M P} {before : Usize} {wait : WaitV6}
    (run : Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q before wait = ok q') :
    UdpTxAged mem q q' := .rewritten (set_wait_rest _ _ _ _ run) (fun metas => set_wait_sizes metas _ run) fun metas _ _ _ view => by
  obtain ⟨_, _, ran, size, view⟩ := set_wait_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view before wait
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact ⟨_, _, view, size, mapIdx_runs fun _ _ => by split <;> rfl⟩

/-- The datagrams that waited for a lookup are marked: it failed. -/
theorem UdpTxAged.failed {q q' : Queue M P} {hop : U128}
    (run : Queue.fail_v6 mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q hop = ok q') :
    UdpTxAged mem q q' := .rewritten (fail_v6_rest _ _ _ _ run) (fun metas => fail_v6_sizes metas _ run) fun metas _ _ _ view => by
  obtain ⟨_, _, ran, size, view⟩ := fail_v6_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view hop
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  exact ⟨_, _, view, size, by rw [List.map_map]; rfl⟩

theorem UdpRowWaits.not_idle {s : Udp X M P R AD} {i : Usize} (waits : UdpRowWaits mem s i) : ¬ UdpRowIdle mem s i := by
  rintro ⟨⟨_, read, quiet⟩, _⟩
  obtain ⟨sock, read', waits⟩ := waits
  obtain rfl := Library.ok_inj (read.symm.trans read')
  exact waits (quiet sock rfl).2

variable {a b c : Udp X M P R AD}

theorem UdpAged.of_unowed (aged : UdpRowsAged mem a.rows b.rows)
    (unowed : ∀ i, UdpRowIdle mem a i → b.send_error.isSome → b.send_error_at ≠ i) : UdpAged mem a b where
  rows := aged
  idle i was :=
    ⟨match was.read with
      | ⟨none, read, _⟩ => ⟨none, aged.none_ i read, nofun⟩
      | ⟨some sock, read, quiet⟩ =>
        have ⟨new, read, polled⟩ := aged.some_ i sock read
        have ⟨port, empty⟩ := quiet sock rfl
        ⟨some new, read, fun _ here => Option.some.inj here ▸ ⟨polled.port.trans port, polled.tx.empty empty⟩⟩,
      unowed i was⟩

/-- The refusal UDP holds stays. -/
theorem UdpAged.of_rows (aged : UdpRowsAged mem a.rows b.rows) (error : b.send_error = a.send_error := by rfl)
    (at_ : b.send_error_at = a.send_error_at := by rfl) : UdpAged mem a b :=
  .of_unowed aged fun _ was => by rw [error, at_]; exact was.unowed

theorem UdpAged.same (rows : b.rows = a.rows) (error : b.send_error = a.send_error := by rfl)
    (at_ : b.send_error_at = a.send_error_at := by rfl) : UdpAged mem a b :=
  .of_rows (rows ▸ .refl _) error at_

theorem UdpAged.refl (s : Udp X M P R AD) : UdpAged mem s s := .same rfl

theorem UdpAged.trans (first : UdpAged mem a b) (second : UdpAged mem b c) : UdpAged mem a c :=
  ⟨first.rows.trans second.rows, fun i was => second.idle i (first.idle i was)⟩

/-- UDP comes to hold a refusal for a row that had a datagram to send. -/
theorem UdpAged.owes (aged : UdpRowsAged mem a.rows b.rows) (waits : UdpRowWaits mem a b.send_error_at) : UdpAged mem a b :=
  .of_unowed aged fun _ was _ here => waits.not_idle (here ▸ was)

end UdpLayerTop
