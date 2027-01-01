import UdpLayer.Effect.CheckSource
import UdpLayer.Lemmas.QueueChecked
import UdpLayer.Lemmas.QueueRemove
import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Lemmas.QueueSend
import UdpLayer.Top.PutOffOnly
import UdpLayer.Top.SendQueue

/-! # What the steps on one socket keep of its send queue

A datagram taken out of the send queue (`removed_kept`), its sources checked again (`checked_kept`) or withdrawn
(`revoked_kept`), a lookup written to a datagram (`marked_kept`), and one more datagram queued (`sent_kept`,
`reserve_kept`) keep the size of the queue and put off nothing (`RowSendsKept`). -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {sock new : Socket M P}
  (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)

/-- As many datagrams wait, the queue keeps its size, and each queued datagram keeps its place and its ends. -/
theorem RowSendsKept.entries (waiting : new.waiting = sock.waiting)
    (each : ∀ {es : List Meta} {met : Slice Meta} {pay : Slice U8}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
      ∃ es' met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.tx es' met' pay' ∧
        (met'.length = met.length ∧ pay'.length = pay.length) ∧
        ∀ (k : Nat) m, es[k]? = some m → ∃ m', es'[k]? = some m' ∧ SameWay m m') : RowSendsKept mem sock new := by
  refine ⟨fun _ _ _ view => have ⟨_, _, _, view, size, _⟩ := each view; ⟨_, _, _, view, size⟩, fun on => ⟨waiting ▸ on, fun ⟨es, met, pay, view, le, is⟩ => ?_⟩⟩
  subst is
  obtain ⟨es', met', pay', view', -, each⟩ := each view
  rw [← waiting] at le ⊢
  have some_ : 0 < new.waiting.val := Nat.pos_of_ne_zero fun none_ => on (UScalar.eq_of_val_eq none_)
  refine ⟨_, ⟨es', met', pay', view', ?_, rfl⟩, fun m' here => ?_⟩
  · obtain ⟨_, last, _⟩ := each (new.waiting.val - 1) _ (List.getElem?_eq_getElem (by omega))
    have := (List.getElem?_eq_some_iff.1 last).1
    omega
  · obtain ⟨k, below, is⟩ := List.mem_take_iff_getElem.1 here
    have there : k < es.length := by omega
    obtain ⟨_, same_, alike⟩ := each k _ (List.getElem?_eq_getElem there)
    rw [List.getElem?_eq_getElem (by omega), is] at same_
    obtain rfl := Option.some.inj same_
    exact ⟨_, List.mem_take_iff_getElem.2 ⟨k, by omega, rfl⟩, alike⟩

private theorem same_way {pay pay' : List U8} {m m' : Meta} (same_ : waitingOf pay' m' = waitingOf pay m) : SameWay m m' :=
  ⟨congrArg Waiting.local same_, congrArg Waiting.remote same_, by
    unfold tosOf; rw [show m'.entry = m.entry from congrArg Waiting.entry same_]⟩

include metas

/-- The sources of its datagrams are checked again. -/
theorem checked_kept {s4 s6 ad}
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok new) :
    RowSendsKept mem sock new := by
  obtain ⟨_, _, _, checks, rfl⟩ := socket_check_source_writes run
  refine .entries rfl fun view => ?_
  obtain ⟨_, _, view', places, -, each⟩ := check_sources_run _ _ _ _ _ metas view checks
  refine ⟨_, _, _, view', ⟨places, rfl⟩, fun k m here => ?_⟩
  obtain ⟨m', there, only_⟩ := each k m here
  refine ⟨m', there, ?_⟩
  cases only_ with
  | kept => exact ⟨rfl, rfl, rfl⟩
  | sent is => exact ⟨rfl, rfl, by simp only [tosOf, is]⟩

/-- The permission to send its datagrams from no address ends. -/
theorem revoked_kept {tx : Queue M P} {port : U16}
    (run : Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx port = ok tx) :
    RowSendsKept mem sock { sock with tx } := .entries rfl fun view => by
  obtain ⟨_, _, out⟩ := revoke_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view port
  obtain rfl := Library.ok_inj (out.call.symm.trans run)
  refine ⟨_, _, _, out.view, ⟨out.room _ view.hmeta, rfl⟩, fun k m here => ⟨revokeMeta port m, by rw [List.getElem?_map, here]; rfl, ?_⟩⟩
  refine ⟨by rw [revokeMeta_rest], by rw [revokeMeta_rest], ?_⟩
  unfold revokeMeta
  split
  · next is =>
    split
    · simp [tosOf, is]
    · rfl
  · rfl

/-- A neighbour lookup is written to one of its datagrams. -/
theorem marked_kept {tx : Queue M P} {before : Usize} {wait : WaitV6}
    (run : Queue.set_wait mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx before wait = ok tx) :
    RowSendsKept mem sock { sock with tx } := .entries rfl fun view => by
  obtain ⟨_, _, ran, places, view'⟩ := set_wait_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view before wait
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  refine ⟨_, _, _, view', ⟨places, rfl⟩, fun k m here => ⟨_, by rw [List.getElem?_mapIdx, here]; rfl, ?_⟩⟩
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

omit metas in
/-- One more datagram is queued, however it came there. -/
theorem sent_kept {tx : Queue M P} {source destination port entry len data}
    (sends : ∀ {es : List Meta} {met : Slice Meta} {pay : Slice U8}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay → SendOut mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es pay source destination port entry len data true tx) :
    RowSendsKept mem sock { sock with tx } := .entries rfl fun view => by
  have out := sends view
  obtain ⟨_, _, _, _, joined⟩ := out.joined rfl
  obtain ⟨_, read, places⟩ := out.places _ view.hmeta
  obtain rfl := Library.ok_inj (read.symm.trans joined.view.hmeta)
  refine ⟨_, _, _, joined.view, ⟨places, joined.pay_len⟩, fun k m here => ?_⟩
  have older := congrArg (·[k]?) joined.older
  simp only [List.getElem?_map, here, Option.map_some] at older
  obtain ⟨m', there, same_⟩ := Option.map_eq_some_iff.1 older
  exact ⟨m', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 there).1]; exact there, same_way same_⟩

include payloads

/-- What `remove` leaves of a queue that reads back: the queue as it was when there is no such datagram, else the rest. -/
private theorem removed {q q' : Queue M P} {before : Usize} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (run : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q before = ok q')
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay) :
    (q' = q ∧ es.length ≤ before.val) ∨ before.val < es.length ∧ ∃ es' met' pay', RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst q es met pay before q' es' met' pay' := by
  by_cases here : before.val < es.length
  · obtain ⟨_, es', met', pay', out⟩ := remove_view _ _ _ _ metas payloads view here
    obtain rfl := Library.ok_inj (out.call.symm.trans run)
    exact .inr ⟨here, es', met', pay', out⟩
  · have past := remove_past mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
      (show q.len.val ≤ before.val by rw [view.len]; omega)
    exact .inl ⟨Library.ok_inj (run.symm.trans past), Nat.le_of_not_lt here⟩

/-- One of its datagrams, at any place, leaves the send queue. -/
theorem removed_kept {tx : Queue M P} {before waiting : Usize}
    (run : Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx before = ok tx)
    (fewer : waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0)) :
    RowSendsKept mem sock { sock with tx, waiting } := by
  refine ⟨fun es met pay view => ?_, fun on => ?_⟩
  · obtain ⟨rfl, -⟩ | ⟨-, _, _, _, out⟩ := removed metas payloads run view
    · exact ⟨_, _, _, view, rfl, rfl⟩
    · exact ⟨_, _, _, out.view, out.places, out.size⟩
  have some_ : waiting.val ≠ 0 := fun none_ => on (UScalar.eq_of_val_eq none_)
  refine ⟨fun none_ => some_ (by rw [fewer, none_]; exact Nat.zero_sub _), fun ⟨es, met, pay, view, le, is⟩ => ?_⟩
  subst is
  obtain ⟨rfl, past⟩ | ⟨here, es', met', pay', out⟩ := removed metas payloads run view
  · have : ¬ before < sock.waiting := show ¬ before.val < sock.waiting.val by omega
    rw [ite_eq_right this, Nat.sub_zero] at fewer
    obtain rfl := UScalar.eq_of_val_eq fewer
    exact ⟨_, ⟨es, met, pay, view, le, rfl⟩, fun m there => ⟨m, there, rfl, rfl, rfl⟩⟩
  · have length := congrArg List.length out.others
    rw [List.length_map, List.length_eraseIdx, List.length_map, ite_eq_left here] at length
    change waiting.val = sock.waiting.val - (if before.val < sock.waiting.val then 1 else 0) at fewer
    have less : waiting.val ≤ es'.length := by split at fewer <;> omega
    refine ⟨_, ⟨es', met', pay', out.view, less, rfl⟩, fun m' there => ?_⟩
    obtain ⟨k, below, rfl⟩ := List.mem_take_iff_getElem.1 there
    replace below : k < min waiting.val es'.length := below
    have was := congrArg (·[k]?) out.others
    simp only [List.getElem?_map, List.getElem?_eraseIdx, List.getElem?_eq_getElem (show k < es'.length by omega),
      Option.map_some] at was
    have among {j : Nat} (within : j < sock.waiting.val)
        (was : some (waitingOf pay'.val es'[k]) = es[j]?.map (waitingOf pay.val)) :
        ∃ m ∈ es.take sock.waiting.val, SameWay m es'[k] := by
      obtain ⟨m, at_, same_⟩ := Option.map_eq_some_iff.1 was.symm
      obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 at_
      exact ⟨_, List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩, same_way same_.symm⟩
    split at was
    · exact among (by split at fewer <;> omega) was
    · exact among (by split at fewer <;> omega) was

omit metas payloads in
/-- One more datagram is queued, if any. -/
private theorem joined_kept {tx : Queue M P}
    (joins : ∀ {es : List Meta} {met : Slice Meta} {pay : Slice U8}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay → tx = sock.tx ∨ ∃ gap last met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx (es.map (moved gap) ++ [last]) met' pay' ∧
        met'.length = met.length ∧ pay'.length = pay.length) :
    RowSendsKept mem sock { sock with tx } := .entries rfl fun view => by
  obtain rfl | ⟨gap, last, _, _, after, size⟩ := joins view
  · exact ⟨_, _, _, view, ⟨rfl, rfl⟩, fun _ m here => ⟨m, here, rfl, rfl, rfl⟩⟩
  · refine ⟨_, _, _, after, size, fun k m here => ⟨moved gap m, ?_, rfl, rfl, rfl⟩⟩
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 here).1), List.getElem?_map, here]
    rfl

omit metas payloads in
/-- A send offered to a socket's queue, by whichever call. -/
private theorem offered_kept {source destination port entry data taken tx} {ran : Result (Bool × Queue M P)}
    (offers : ∀ {es : List Meta} {met : Slice Meta} {pay : Slice U8}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay → ∃ taken tx,
        PushTxOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst ran sock.tx es
          pay source destination port entry data taken tx)
    (run : ran = ok (taken, tx)) : RowSendsKept mem sock { sock with tx } := joined_kept fun view => by
  obtain ⟨taken, _, out⟩ := offers view
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans run)
  cases taken with
  | false => exact .inl (out.full rfl).1
  | true =>
    obtain ⟨_, gap, _, _, queued⟩ := out.queued rfl
    obtain ⟨_, read, places⟩ := out.places _ view.hmeta
    obtain rfl := Library.ok_inj (read.symm.trans queued.view.hmeta)
    exact .inr ⟨gap, _, _, _, queued.view, places, queued.pay_len⟩

theorem push_kept {source destination port entry} {options data unit : Slice U8} {taken tx}
    (whole : unit.val = options.val ++ data.val)
    (run : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx source destination port entry options data = ok (taken, tx)) :
    RowSendsKept mem sock { sock with tx } :=
  offered_kept (mem := mem) (fun view => push_tx_view _ _ _ _ metas payloads view source destination port entry whole) run

theorem reserve_kept {source destination port entry len place tx}
    (run : Queue.reserve mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx source destination port entry len = ok (place, tx)) :
    RowSendsKept mem sock { sock with tx } := joined_kept fun view => by
  obtain ⟨place, _, out⟩ := reserve_view _ _ _ _ metas payloads view source destination port entry len
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans run)
  cases place with
  | none => exact .inl (out.full rfl).1
  | some _ =>
    obtain ⟨gap, _, _, queued⟩ := out.queued _ rfl
    obtain ⟨_, read, places⟩ := out.places _ view.hmeta
    obtain rfl := Library.ok_inj (read.symm.trans queued.view.hmeta)
    exact .inr ⟨gap, _, _, _, queued.view, places, queued.pay_len⟩

end UdpLayerTop
