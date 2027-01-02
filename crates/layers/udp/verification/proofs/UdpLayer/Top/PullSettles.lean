import UdpLayer.Effect.Prepare
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.SelectCongr
import UdpLayer.Step.Wake
import UdpLayer.Top.UnsendableDropped

/-! # After a quiet pull UDP gives its next datagram, or wants no poll at once

A pull that hands nothing up found a next datagram that can go, or none to send now; or it checked
the source of the next datagram again, found it held, and kept it. Then the next `prepare` at that
clock gives a datagram, or UDP's wake is later. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines.Storage

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- Asked for a datagram at `now`, UDP gives one, or it wants no poll at once. -/
def UdpSettled (mem : memory.Memory X M P R AD) (now : U64) (s : Udp X M P R AD) : Prop :=
  ∀ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (none, next) →
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem next ≠ ok 0#u64

/-- Each datagram a socket sends next was queued to send, and under a permission to send from the unspecified
address only in a memory whose sockets may hold one. -/
def FirstsOutbound (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) : Prop :=
  ∀ at_ m, Udp.first mem s at_ = ok (some m) → (∃ sp sc tos hl df opts, m.entry = .Outbound sp sc tos hl df opts) ∧
    (unspecOf m.entry = true → unspecified_source mem m s.bootstrap = ok true)

/-- The choice, made again at the same clock, is the same. -/
private theorem next_turn_again {s s1 : Udp X M P R AD} {now : U64} {turn : Option Usize}
    (next : NextTurn mem s now turn s1) :
    NextTurn mem s1 now turn s1 ∧ s1.send_error = s.send_error ∧ s1.addresses = s.addresses := by
  refine ⟨⟨retry_at_current (retry_at_time next.retried), next.next⟩, ?_⟩
  obtain ⟨_, _, rfl, _⟩ := retry_at_writes next.retried
  exact ⟨rfl, rfl⟩

/-- **A settled UDP that was asked stays settled**: asked again at the same time, it answers the same and changes nothing. -/
theorem UdpSettled.again {s s' : Udp X M P R AD} {now : U64} {offered} (settled : UdpSettled mem now s)
    (gave : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare mem s now = ok (offered, s')) :
    UdpSettled mem now s' := by
  have turned {s1 : Udp X M P R AD} {turn : Option Usize} (chosen : Usize) (free : s.send_error = none)
      (next : NextTurn mem s now turn s1) : ({ s1 with chosen } : Udp X M P R AD).send_error = none ∧
      NextTurn mem { s1 with chosen } now turn { s1 with chosen } := by
    have time := retry_at_time next.retried
    exact ⟨(next_turn_again next).2.1.trans free, retry_at_current (s := { s1 with chosen }) time, next.next⟩
  have goes {s1 : Udp X M P R AD} {m : Meta} {may : Bool} (chosen : Usize) (can : CanGo mem s1 m may) :
      CanGo mem { s1 with chosen } m may := by
    cases can with
    | acquiring source can => exact .acquiring source can
    | sourced source can => exact .sourced source can
  have still : Prepares mem s' now offered s' := by
    cases prepares_of_prepare mem gave with
    | owed owes => exact .owed owes
    | idle free next => obtain ⟨free, next⟩ := turned core.num.Usize.MAX free next; exact (Prepares.idle free next :)
    | empty free next first => obtain ⟨free, next⟩ := turned core.num.Usize.MAX free next; exact (Prepares.empty free next first :)
    | unfit free next first cannot =>
      obtain ⟨free, next⟩ := turned core.num.Usize.MAX free next
      exact (Prepares.unfit free next first (goes _ cannot) :)
    | @ready at_ _ _ _ _ _ _ free next first can unspecified from_ total asked =>
      obtain ⟨free, next⟩ := turned at_ free next
      exact (Prepares.ready free next first (goes at_ can) unspecified from_ total asked :)
  intro next again
  cases Library.ok_inj ((prepare_of_prepares mem still).symm.trans again)
  exact settled _ gave

/-- UDP is settled when the next datagram of the socket whose turn it is can go. -/
private theorem settled_of_turn (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD}
    {now : U64} {turn : Option Usize} (free : s.send_error = none) (again : NextTurn mem s now turn s)
    (goes : ∀ at_ m, turn = some at_ → Udp.first mem s at_ = ok (some m) → CanGo mem s m true) :
    UdpSettled mem now s := by
  have same_ {other : Option Usize} {s2 : Udp X M P R AD} (next : NextTurn mem s now other s2) : s = s2 ∧ turn = other := by
    obtain rfl := Library.ok_inj (again.retried.symm.trans next.retried)
    exact ⟨rfl, Library.ok_inj (again.next.symm.trans next.next)⟩
  have counted := again.next
  unfold Udp.next_sender at counted
  obtain ⟨n, count, _⟩ := Library.bind_ok_inv counted
  obtain ⟨_, run, found⟩ := next_sender_spec mem s n count fun i =>
    let ⟨slot, _, access⟩ := laws.law.agree s.rows i
    ⟨slot, access.row⟩
  obtain rfl := Library.ok_inj (run.symm.trans again.next)
  intro last gives
  cases prepares_of_prepare mem gives with
  | owed owes => exact (owes free).elim
  | idle _ next =>
    obtain ⟨rfl, rfl⟩ := same_ next
    exact wake_later mem laws (s := { s with chosen := core.num.Usize.MAX }) count found
  | empty _ next first =>
    obtain ⟨rfl, rfl⟩ := same_ next
    obtain ⟨_, sock, row, more⟩ := found
    cases (first_effect mem _ _ _).mp first with
    | noRow none_ => cases Library.ok_inj (none_.symm.trans row)
    | socket row' none_ =>
      obtain rfl := Option.some.inj (Library.ok_inj (row'.symm.trans row))
      exact (Nat.not_lt.2 (at_none _ _ _ _ none_) more).elim
  | unfit _ next first cannot =>
    obtain ⟨rfl, rfl⟩ := same_ next
    cases goes _ _ rfl first with
    | acquiring source can => cases cannot with
      | acquiring _ cannot => cases Library.ok_inj (can.symm.trans cannot)
      | sourced other _ => cases Library.ok_inj (source.symm.trans other)
    | sourced source can => cases cannot with
      | acquiring other _ => cases Library.ok_inj (source.symm.trans other)
      | sourced _ cannot => cases Library.ok_inj (can.symm.trans cannot)

/-- What `at` answers is the entry there. -/
private theorem entry_of {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {before : Usize} {m : Meta}
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay)
    (read : Queue.at mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q before = ok (some m)) :
    es[before.val]? = some m :=
  Library.ok_inj ((at_view _ _ _ _ view before).symm.trans read)

/-- A source found held is of its destination's family, and `check` answers `Held` of it. -/
private theorem held_source_reads {s : Udp X M P R AD} {m : Meta} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst s.addresses a) (held : Udp.held_source mem s m = ok true) :
    same_family m.local m.remote = ok true ∧ UdpEffect.checkOf s.source4 s.source6 a m.local = .Held := by
  unfold Udp.held_source at held
  obtain ⟨family, same_, held⟩ := Library.bind_ok_inv held
  rw [UdpEffect.check_eq reads, Std.bind_ok] at held
  obtain ⟨found, checked, held⟩ := Library.bind_ok_inv held
  have all := Library.ok_inj held
  simp only [Bool.and_eq_true] at all
  obtain ⟨rfl, rfl⟩ := all
  refine ⟨same_, ?_⟩
  revert checked
  cases UdpEffect.checkOf s.source4 s.source6 a m.local <;> simp

/-- A datagram whose source was found held can go once the sources of its socket are checked again. -/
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
  | socket row next =>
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
      · subst alike; exact .inr ⟨_, _, row, here, out.tx_len, out.waiting⟩
      · obtain ⟨o, _, other⟩ := laws.law.agree s.rows i
        have kept := ((wrote.rows i).trans (ite_eq_right alike)).trans other.row
        cases o with
        | none => exact .inl ⟨other.row, kept⟩
        | some sk => exact .inr ⟨_, _, other.row, kept, rfl, rfl⟩
    refine settled_of_turn (turn := some at_) laws free
      ⟨retry_at_current (retry_at_time turn.retried :), (next_sender_same same_ s).trans turn.next⟩ ?_
    rintro _ m' ⟨⟩ first'
    obtain ⟨⟨_, _, _, _, _, _, outbound⟩, mark⟩ := firsts at_ m' first'
    cases (first_effect mem _ _ _).mp first' with
    | socket row' next' =>
    obtain rfl := Option.some.inj (Library.ok_inj (here.symm.trans row'))
    rw [out.waiting] at next'
    obtain ⟨here, rfl⟩ := List.getElem?_eq_some_iff.1 (entry_of view next)
    obtain ⟨there, rfl⟩ := List.getElem?_eq_some_iff.1 (entry_of out.view next')
    have checked := out.rechecked.get here there
    simp only [List.get_eq_getElem] at checked
    generalize es[sock.waiting.val] = head at *
    generalize es'[sock.waiting.val] = m' at *
    obtain ⟨family, answer⟩ := held_source_reads reads held
    obtain ⟨rest_, entry⟩ := checked
    have source {x : Meta} (alike : x.entry = head.entry) : unspecified_source mem x s.bootstrap = ok false := by
      rw [← plain]; unfold unspecified_source; rw [alike]
    have done {sp tos hl df opts} (written : m'.entry = .Outbound sp .Held tos hl df opts) :
        CanGo mem { s with rows := back' (some found) } m' true := by
      refine .sourced (by simp [unspecified_source, written]) ?_
      obtain ⟨b, sendable, iff_⟩ := sendable_spec mem { s with rows := back' (some found) } m'
      rw [sendable, iff_.mpr (.inl (by rw [written]; rfl))]
    cases was : head.entry with
    | Datagram _ _ _ =>
      rw [was] at entry
      cases outbound.symm.trans entry
    | Outbound sp sc tos hl df opts =>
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

/-- The datagram a socket gives next is the one behind those that wait. -/
theorem udp_first_is_next {s : Udp X M P R AD} {at_ : Usize} {m : Meta} (first : Udp.first mem s at_ = ok (some m)) :
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) ∧ ∀ {es met pay},
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
        es[sock.waiting.val]? = some m := by
  cases (first_effect mem _ _ _).mp first with
  | socket row next =>
  exact ⟨_, row, fun view => entry_of view next⟩

/-- **A quiet pull settles UDP.** -/
theorem udp_pull_settles (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst) (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s s' : Udp X M P R AD} {now : U64}
    (addresses : ∃ a, UdpEffect.ReadsAs mem.AddressListInst s.addresses a)
    (views : ∀ s1 turn sock, NextTurn mem s now (some turn) s1 →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows turn = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).pull s now = ok (.Nothing, s'))
    (firsts : FirstsOutbound mem s') :
    UdpSettled mem now s' := by
  obtain ⟨agree, write, past, noneBack⟩ := rows
  have laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst := ⟨.of_chain _ ⟨agree, write⟩, past, noneBack⟩
  cases pulls_of_pull mem run with
  | idle free turn =>
    obtain ⟨again, kept, _⟩ := next_turn_again turn
    exact settled_of_turn laws (kept.trans free) again nofun
  | empty free turn first =>
    obtain ⟨again, kept, _⟩ := next_turn_again turn
    refine settled_of_turn laws (kept.trans free) again ?_
    rintro _ m ⟨⟩ other
    cases Library.ok_inj (first.symm.trans other)
  | ready free turn first can =>
    obtain ⟨again, kept, _⟩ := next_turn_again turn
    refine settled_of_turn laws (kept.trans free) again ?_
    rintro _ m ⟨⟩ other
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans other))
    exact can
  | @judged at_ m s1 _ _ free turn first cannot judged =>
    obtain ⟨again, kept, from_⟩ := next_turn_again turn
    obtain ⟨held, _, mid, told, verdict, drop, checked, rfl⟩ :=
      udp_unsendable_head ((first_copy_ok mem _ _ _).mpr first) (unsendable_of_run mem judged)
    cases held with
    | false => cases told
    | true =>
      cases drop with
      | kept =>
        obtain ⟨a, reads⟩ := addresses
        cases verdict with
        | specified _ plain found =>
          exact rechecked_settles (.of_chain metas) laws (kept.trans free) again first plain found (from_ ▸ reads)
            (fun sock row => views s1 at_ sock turn row) checked firsts

#print axioms UdpSettled.again
#print axioms udp_first_is_next
#print axioms udp_pull_settles

end UdpLayerTop
