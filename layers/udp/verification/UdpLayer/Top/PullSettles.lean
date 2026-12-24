import UdpLayer.Effect.Prepare
import UdpLayer.Lemmas.Sim.SelectCongr
import UdpLayer.Step.Wake
import UdpLayer.Top.UnsendableDropped

/-! # After a quiet pull UDP gives its next datagram, or wants no poll at once

A pull that hands nothing up found a first datagram that can go, or none to send now; or it checked
the source of the first datagram again, found it held, and kept it. Then the next `prepare` at that
clock gives a datagram, or UDP's wake is later. The one pull left is that of a datagram that waits
for an address: its socket is deferred. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- Asked for a datagram at `now`, UDP gives one, or it wants no poll at once. -/
def UdpSettled (mem : memory.Memory X M P R AD) (now : U64) (s : Udp X M P R AD) : Prop :=
  ∀ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = ok (none, next) →
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem next ≠ ok 0#u64

/-- Each first datagram was queued to send, and under a permission to send from the unspecified
address only in a memory whose sockets may hold one. -/
def FirstsOutbound (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) : Prop :=
  ∀ at_ m, Udp.first mem s at_ = ok (some m) → (∃ sp sc tos hl df, m.entry = .Outbound sp sc tos hl df) ∧
    (unspecOf m.entry = true → unspecified_source mem m s.bootstrap = ok true)

/-- The choice that keeps the state, by whether a socket waits. -/
private theorem next_turn_kept {s : Udp X M P R AD} {now : U64} {turn : Option Usize} :
    NextTurn mem s now turn s ↔
      (s.deferred_at = core.num.U64.MAX ∧ Udp.next_sender mem s = ok turn) ∨
        (s.deferred_at ≠ core.num.U64.MAX ∧ now = s.deferred_at ∧ Udp.next_sender_deferred mem s = ok turn) := by
  constructor
  · intro next
    cases next with
    | all none_waits found => exact .inl ⟨none_waits, found⟩
    | some_wait waits found =>
      unfold Udp.next_sender_maybe_deferred at found
      split at found
      · obtain ⟨cleared, clears, found⟩ := Library.bind_ok_inv found
        obtain ⟨_, _, found⟩ := Library.bind_ok_inv found
        obtain ⟨_, same_⟩ := Library.ok_pair_inj found
        obtain ⟨_, written⟩ := clear_deferred_writes mem clears
        exact absurd (congrArg Udp.deferred_at (same_.symm.trans written)) waits
      · rename_i equal
        obtain ⟨_, chosen, found⟩ := Library.bind_ok_inv found
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj found
        exact .inr ⟨waits, UScalar.eq_of_val_eq (by simpa using equal), chosen⟩
  · rintro (⟨none_waits, found⟩ | ⟨waits, equal, found⟩)
    · exact .all none_waits found
    · refine .some_wait waits ?_
      unfold Udp.next_sender_maybe_deferred
      rw [ite_eq_right (by simp [equal]), found, Std.bind_ok]

/-- The choice, made again at the same clock, is the same. -/
private theorem next_turn_again {s s1 : Udp X M P R AD} {now : U64} {turn : Option Usize}
    (next : NextTurn mem s now turn s1) : NextTurn mem s1 now turn s1 ∧ s1.send_error = s.send_error := by
  cases next with
  | all none_waits found => exact ⟨.all none_waits found, rfl⟩
  | some_wait waits found =>
    have whole := found
    unfold Udp.next_sender_maybe_deferred at found
    split at found
    · obtain ⟨cleared, clears, found⟩ := Library.bind_ok_inv found
      obtain ⟨_, chosen, found⟩ := Library.bind_ok_inv found
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj found
      obtain ⟨_, rfl⟩ := clear_deferred_writes mem clears
      exact ⟨.all rfl chosen, rfl⟩
    · obtain ⟨_, _, found⟩ := Library.bind_ok_inv found
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj found
      exact ⟨.some_wait waits whole, rfl⟩

private theorem next_turn_unique {s s1 s2 : Udp X M P R AD} {now : U64} {a b : Option Usize}
    (one : NextTurn mem s now a s1) (two : NextTurn mem s now b s2) : s1 = s2 ∧ a = b :=
  Library.ok_pair_inj ((one.select mem).symm.trans (two.select mem))

/-- Whom a choice that kept the state found: a socket with a datagram, or every datagram is deferred. -/
private theorem next_turn_found (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD}
    {now : U64} {turn : Option Usize} (next : NextTurn mem s now turn s) :
    ∃ n, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n ∧ match turn with
      | some i => ∃ sock, BusyRow mem s.rows n i sock
      | none => ∀ i sock, BusyRow mem s.rows n i sock → s.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true := by
  have reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, at_⟩ := laws.law.agree s.rows i; exact ⟨o, at_.row⟩
  obtain ⟨_, whole⟩ | ⟨waits, _, whole⟩ := next_turn_kept.mp next
  · have found := whole
    unfold Udp.next_sender at found
    obtain ⟨n, count, _⟩ := Library.bind_ok_inv found
    refine ⟨n, count, ?_⟩
    obtain ⟨r, run, meets⟩ := next_sender_spec mem s n count reads
    obtain rfl := Library.ok_inj (run.symm.trans whole)
    cases r with
    | none => exact fun i sock busy => absurd (meets i sock busy.lt busy.row) busy.nonempty
    | some i => obtain ⟨sock, row, queued⟩ := meets.queued; exact ⟨sock, meets.below, row, queued⟩
  · have found := whole
    unfold Udp.next_sender_deferred at found
    obtain ⟨n, count, _⟩ := Library.bind_ok_inv found
    refine ⟨n, count, ?_⟩
    obtain ⟨r, run, meets⟩ := next_sender_deferred_spec mem s n count reads
    obtain rfl := Library.ok_inj (run.symm.trans whole)
    cases r with
    | none => exact fun i sock busy => ⟨waits, (meets i sock busy.lt busy.row).resolve_left busy.nonempty⟩
    | some i => obtain ⟨inside, sock, row, queued, _⟩ := meets; exact ⟨sock, inside, row, queued⟩

/-- UDP is settled when the first datagram of the socket whose turn it is can go. -/
private theorem settled_of_turn (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD}
    {now : U64} {turn : Option Usize} (free : s.send_error = none) (again : NextTurn mem s now turn s)
    (goes : ∀ at_ m, turn = some at_ → Udp.first mem s at_ = ok (some m) → CanGo mem s m true) :
    UdpSettled mem now s := by
  intro last gives
  obtain ⟨other, s2, next2, rfl, stuck⟩ := UdpEffect.prepare_none free gives
  obtain ⟨rfl, rfl⟩ := next_turn_unique again next2
  obtain ⟨n, count, found⟩ := next_turn_found laws again
  cases turn with
  | none => exact wake_later mem laws (s := { s with chosen := core.num.Usize.MAX }) count found
  | some at_ =>
    obtain ⟨sock, busy⟩ := found
    rcases stuck at_ rfl with first | ⟨m, first, no⟩
    · cases (first_effect mem _ _ _).mp first with
      | noRow row => cases Library.ok_inj (row.symm.trans busy.row)
      | socket row front =>
        obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans busy.row))
        cases (UdpQueue.front_effect _ _ _ _ _ _).mp front with
        | empty none_ => exact absurd none_ busy.nonempty
    · cases goes at_ m rfl first with
      | acquiring source can => cases no with
        | acquiring _ cannot => cases Library.ok_inj (can.symm.trans cannot)
        | sourced other _ => cases Library.ok_inj (source.symm.trans other)
      | sourced source can => cases no with
        | acquiring other _ => cases Library.ok_inj (source.symm.trans other)
        | sourced _ cannot => cases Library.ok_inj (can.symm.trans cannot)

/-- What `front` answers is the head of the queue. -/
private theorem head_of {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (front : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q = ok (some m)) :
    es.head? = some m := by
  cases es with
  | nil =>
    cases (UdpQueue.front_effect _ _ _ _ _ _).mp front with
    | entry nonempty _ _ => exact absurd (UScalar.eq_of_val_eq (by simpa using view.len)) nonempty
  | cons head rest => exact Library.ok_inj ((front_view _ _ _ _ view).symm.trans front)

/-- A source found held is of its destination's family, `check` answers `Held` of it, and the datagram fits. -/
private theorem held_source_reads {s : Udp X M P R AD} {m : Meta} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a) (held : Udp.held_source mem s m = ok true) :
    same_family m.local m.remote = ok true ∧ UdpEffect.checkOf s.source4 s.source6 a m.local = .Held ∧
      fits_family m.remote m.len s.size4_max s.size6_max = ok true := by
  unfold Udp.held_source at held
  obtain ⟨family, same_, held⟩ := Library.bind_ok_inv held
  rw [UdpEffect.check_eq reads, Std.bind_ok] at held
  obtain ⟨found, checked, held⟩ := Library.bind_ok_inv held
  obtain ⟨fits, fit, held⟩ := Library.bind_ok_inv held
  have all := Library.ok_inj held
  simp only [Bool.and_eq_true] at all
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := all
  refine ⟨same_, ?_, fit⟩
  revert checked
  cases UdpEffect.checkOf s.source4 s.source6 a m.local <;> simp

/-- A first datagram whose source was found held can go once the sources of its socket are checked again. -/
private theorem rechecked_settles (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {now : U64} {at_ : Usize} {m : Meta} {t : R} {a : UdpEffect.AddressLists}
    (free : s.send_error = none) (turn : NextTurn mem s now (some at_) s) (first : Udp.first mem s at_ = ok (some m))
    (plain : unspecified_source mem m s.bootstrap = ok false) (held : Udp.held_source mem s m = ok true)
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (view : ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (again : UdpLayerSim.Rechecked mem s at_ t) (firsts : FirstsOutbound mem { s with rows := t }) :
    UdpSettled mem now { s with rows := t } := by
  cases (first_effect mem _ _ _).mp first with
  | socket row front =>
  cases again with
  | none place =>
    obtain ⟨_, _, acc⟩ := laws.law.agree s.rows at_
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (acc.row_mut.symm.trans place)
    cases Library.ok_inj (acc.row.symm.trans row)
  | @some back sock sock' place check =>
    obtain ⟨_, back', acc⟩ := laws.law.agree s.rows at_
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (acc.row_mut.symm.trans place)
    obtain rfl := Option.some.inj (Library.ok_inj (acc.row.symm.trans row))
    obtain ⟨es, met, pay, view⟩ := view _ row
    obtain ⟨found, es', _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
      metas _ view s.source4 s.source6 s.addresses a reads
    obtain rfl := Library.ok_inj (out.call.symm.trans check)
    have wrote := laws.law.write s.rows at_ _ back' acc.row_mut found
    have here := (wrote.rows at_).trans (ite_eq_left rfl)
    have same_ : SameTurns mem s.rows (back' (some found)) := by
      refine ⟨wrote.count, fun i => ?_⟩
      by_cases alike : i = at_
      · subst alike; exact .inr ⟨_, _, row, here, out.tx_len, out.deferred⟩
      · obtain ⟨o, _, other⟩ := laws.law.agree s.rows i
        have kept := ((wrote.rows i).trans (ite_eq_right alike)).trans other.row
        cases o with
        | none => exact .inl ⟨other.row, kept⟩
        | some sk => exact .inr ⟨_, _, other.row, kept, rfl, rfl⟩
    refine settled_of_turn (turn := some at_) laws free (next_turn_kept.mpr ((next_turn_kept.mp turn).imp
      (.imp_right (next_sender_same same_ s).trans)
      (.imp_right (.imp_right (next_sender_deferred_same same_ s).trans)))) ?_
    rintro _ m' ⟨⟩ first'
    obtain ⟨⟨_, _, _, _, _, outbound⟩, mark⟩ := firsts at_ m' first'
    cases (first_effect mem _ _ _).mp first' with
    | socket row' front' =>
    obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row'))
    cases es with
    | nil => cases head_of view front
    | cons head rest =>
    obtain rfl := Option.some.inj (head_of view front)
    have after := out.view
    have checked := out.rechecked
    cases checked with
    | cons checked _ =>
    obtain rfl := Option.some.inj (head_of after front').symm
    obtain ⟨family, answer, fits⟩ := held_source_reads reads held
    obtain ⟨rest_, entry⟩ := checked
    have source {x : Meta} (alike : x.entry = head.entry) : unspecified_source mem x s.bootstrap = ok false := by
      rw [← plain]; unfold unspecified_source; rw [alike]
    have done {sp tos hl df} (written : m'.entry = .Outbound sp .Held tos hl df) :
        CanGo mem { s with rows := back' (some found) } m' true := by
      refine .sourced (by simp [unspecified_source, written]) ?_
      obtain ⟨b, sendable, iff_⟩ := sendable_spec mem { s with rows := back' (some found) } m'
      rw [sendable, iff_.mpr ⟨.inl (by rw [written]; rfl), by rw [rest_]; exact fits⟩]
    cases was : head.entry with
    | Datagram _ _ _ =>
      rw [was] at entry
      cases outbound.symm.trans entry
    | Outbound sp sc tos hl df =>
      rw [was] at entry
      cases sc with
      | Unspecified | Revoked =>
        have kept : m'.entry = head.entry := entry.trans was.symm
        cases Library.ok_inj ((source kept).symm.trans (mark (by rw [entry]; rfl)))
      | Unchecked | Held | Withdrawn =>
        obtain ⟨_, written, tells⟩ := entry
        have tag := tells family
        rw [answer, recheckOf_held] at tag
        exact done (tag ▸ written)

/-- The datagram a socket gives first is the head of its queue. -/
theorem udp_first_is_head {s : Udp X M P R AD} {at_ : Usize} {m : Meta} (first : Udp.first mem s at_ = ok (some m)) :
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) ∧ ∀ {es met pay},
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
        es.head? = some m := by
  cases (first_effect mem _ _ _).mp first with
  | socket row front =>
  exact ⟨_, row, fun view => head_of view front⟩

/-- **A quiet pull settles UDP**, or it left the first datagram to wait for an address. -/
theorem udp_pull_settles (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {now : U64}
    (addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (views : ∀ s1 turn sock, NextTurn mem s now (some turn) s1 →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows turn = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Nothing, s'))
    (firsts : FirstsOutbound mem s') :
    UdpSettled mem now s' ∨ ∃ at_ s1, NextTurn mem s now (some at_) s1 ∧
      Udp.deferred_chosen mem { s1 with chosen := at_ } now = ok s' := by
  obtain ⟨agree, write, past, noneBack⟩ := rows
  have laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst := ⟨.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  cases pulls_of_pull mem run with
  | idle free turn =>
    obtain ⟨again, kept⟩ := next_turn_again turn
    exact .inl (settled_of_turn laws (kept.trans free) again nofun)
  | empty free turn first =>
    obtain ⟨again, kept⟩ := next_turn_again turn
    refine .inl (settled_of_turn laws (kept.trans free) again ?_)
    rintro _ m ⟨⟩ other
    cases Library.ok_inj (first.symm.trans other)
  | ready free turn first can =>
    obtain ⟨again, kept⟩ := next_turn_again turn
    refine .inl (settled_of_turn laws (kept.trans free) again ?_)
    rintro _ m ⟨⟩ other
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans other))
    exact can
  | @judged at_ m s1 _ _ free turn first cannot judged =>
    obtain ⟨again, kept⟩ := next_turn_again turn
    have from_ : s1.addresses = s.addresses := by
      cases turn with
      | all _ _ => rfl
      | some_wait _ found => obtain ⟨_, _, rfl⟩ := next_sender_maybe_deferred_writes mem found; rfl
    obtain ⟨_, _, _, _, put⟩ | ⟨held, _, mid, t, told, verdict, drop, checked, rfl⟩ :=
      udp_unsendable_head ((first_copy_ok mem _ _ _).mpr first) (unsendable_of_run mem judged)
    · exact .inr ⟨at_, s1, turn, put⟩
    cases held with
    | false => cases told
    | true =>
      cases drop with
      | kept =>
        obtain ⟨a, reads⟩ := addresses
        cases verdict with
        | specified _ plain found _ _ =>
          exact .inl (rechecked_settles (.of_chain metas) laws (kept.trans free) again first plain found (from_ ▸ reads)
            (fun sock row => views s1 at_ sock turn row) checked firsts)

#print axioms udp_first_is_head
#print axioms udp_pull_settles

end UdpLayerTop
