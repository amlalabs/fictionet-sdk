import CoreProofs.Lemmas.Loop.Admissible
import UdpLayer.Effect.Arrive
import UdpLayer.Effect.BindAt
import UdpLayer.Effect.CheckSource
import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Emit
import UdpLayer.Effect.PermitBootstrap
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.QueueFront
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Effect.SocketBind
import UdpLayer.Effect.Unblocked
import UdpLayer.Lemmas.QueueSend
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Top.PullWork
import UdpLayer.Top.PutOffOnly
import UdpLayer.Top.SendErrorKept

/-! # What the calls put off

`deferred` puts off the datagram `prepare` offered (`prepare_offers`, `PutOffOnly.deferred`), `unblocked` lets all go
(`PutOffOnly.unblocked`), and every other call keeps what is put off (`PutOffKept`). After a failed lookup only the
time is known (`Timed`) until `unblocked`. -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue
open Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal (prepare emit unsent deferred unblocked waiting_for_v6 failed_v6)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t : Nat} {Q : Address → Address → U8 → Prop}
  {s s' : Udp X M P R AD} {now : U64}

/-- A refusal takes the first datagram of a row that is not put off, or whose lookup failed. -/
private theorem refuse_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_}
    (gone : ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock) →
      sock.deferred = true → sock.wait_v6 = .Failed) (run : Udp.refuse mem s at_ = ok s') : PutOffKept mem s s' := by
  cases (refuse_effect mem s at_ s').mp run with
  | absent write => exact .of_rows rfl (laws.none_back _ _ _ write)
  | @popped sock _ _ write _ =>
    obtain ⟨_, _, access⟩ := laws.law.agree s.rows at_
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans write))
    exact .write laws.law write rfl rfl fun on => ⟨on, nofun, fun live => absurd (gone sock access.row on) live⟩

private theorem rechecked_tos {s4 s6 a} {m m' : Meta} (checked : QueueRechecked s4 s6 a m m') : tosOf m' = tosOf m := by
  obtain ⟨-, entry⟩ := checked
  unfold tosOf
  split at entry
  · next is =>
    split at entry
    · rw [entry]
    · rw [entry]
    all_goals obtain ⟨_, entry, -⟩ := entry; rw [entry, is]
  · rw [entry]

private theorem revoked_tos (port : U16) (m : Meta) : tosOf (revokeMeta port m) = tosOf m := by
  unfold revokeMeta
  split
  · next is =>
    split
    · simp [tosOf, is]
    · rfl
  · rfl

/-- A check of the sources changes no datagram's ends. -/
private theorem checked_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {sock sock' : Socket M P} {s4 s6 ad a} (reads : ReadsAs mem.AddressListInst ad a)
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok sock')
    (on : sock'.deferred = true) : RowPutOffKept mem sock sock' := by
  obtain ⟨_, _, _, rfl⟩ := socket_check_source_writes run
  refine ⟨on, id, fun _ _ _ _ ⟨m, later, _, _, view, source, destination, tos⟩ => ?_⟩
  obtain ⟨_, _, _, out⟩ := check_source_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst _ metas sock view s4 s6 ad a reads
  have after := out.view
  rw [Library.ok_inj (out.call.symm.trans run)] at after
  cases out.rechecked with
  | cons entry _ => exact ⟨_, _, _, _, after, by rw [entry.1]; exact source, by rw [entry.1]; exact destination, (rechecked_tos entry).trans tos⟩

/-- What the choice of the sender whose turn it is leaves. -/
private structure Turned (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) (now : U64) (turn : Option Usize)
    (s' : Udp X M P R AD) : Prop where
  kept : PutOffKept mem s s'
  fresh : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) → sock.deferred = true → s'.deferred_at = now
  free : ∀ i sock, turn = some i → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) → sock.deferred = false

private theorem turned (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {turn}
    (timed : Timed mem s) (next : NextTurn mem s now turn s') :
    Turned mem s now turn s' := by
  have none_ (free : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock) → sock.deferred = false) :
      Turned mem s now turn s' :=
    ⟨fun i _ read on => (nomatch (free i _ read).symm.trans on), fun i _ read on => (nomatch (free i _ read).symm.trans on),
      fun i _ _ => free i _⟩
  cases next with
  | all quiet _ => exact none_ fun i sock read => Bool.eq_false_iff.mpr fun on => timed i sock read on quiet
  | some_wait _ next =>
    rcases next_sender_maybe_deferred_run mem next with ⟨rfl, at_, chosen⟩ | cleared
    · refine ⟨.of_rows rfl rfl, fun _ _ _ _ => at_.symm, fun i sock some_ read => ?_⟩
      have counted := chosen
      unfold Udp.next_sender_deferred at counted
      obtain ⟨n, count, -⟩ := Library.bind_ok_inv counted
      obtain ⟨_, found, meets⟩ := next_sender_deferred_spec mem s' n count fun j =>
        have ⟨o, _, access⟩ := laws.law.agree s'.rows j
        ⟨o, access.row⟩
      obtain rfl := Library.ok_inj (found.symm.trans (some_ ▸ chosen))
      obtain ⟨_, _, there, _, free⟩ := meets
      exact Option.some.inj (Library.ok_inj (there.symm.trans read)) ▸ free
    · exact none_ fun _ _ => clear_deferred_free mem laws cleared

/-- At `now` UDP offers a datagram from `source` to `destination` with the octet `tos`: the first of the chosen row,
which is not put off. What is put off was put off then. -/
structure Offers (mem : memory.Memory X M P R AD) (now : U64) (source destination : Address)
    (tos : U8) (s : Udp X M P R AD) : Prop where
  fresh : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.deferred = true → s.deferred_at = now
  asks : ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) ∧
    sock.deferred = false ∧ sock.wait_v6 ≠ .Failed ∧ HeadGoes mem sock source destination tos

/-- While no error waits, no socket's first datagram is one whose lookup failed. -/
def FailuresTold (mem : memory.Memory X M P R AD) (s : Udp X M P R AD) : Prop :=
  s.send_error = none → ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed

theorem arrive_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {below up}
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).arrive s now below = ok (up, s')) : PutOffKept mem s s' := by
  have queued {at_ d octets p port specific} (run : QueueArrivalRun mem s at_ d octets p port specific s') :
      PutOffKept mem s s' := by
    cases run with
    | queued _ row _ => exact .write laws.law row rfl rfl (.same · rfl rfl rfl)
    | _ => exact .of_rows rfl (laws.none_back _ _ _ (by assumption))
  cases (arrive_effect mem s now below _).mp run with
  | error _ _ => exact .of_rows rfl rfl
  | probe_due => exact .of_rows rfl rfl
  | transport took =>
    cases took with
    | matched _ _ _ row => exact queued row
    | acquiring_branch _ took =>
      cases took with
      | matched _ _ _ row => cases row with | mk _ row => exact queued row
      | _ => exact .of_rows rfl rfl
    | _ => exact .of_rows rfl rfl

theorem prepare_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {header}
    (timed : Timed mem s) (run : prepare mem s now = ok (header, s')) :
    PutOffKept mem s s' := by
  cases header with
  | some _ =>
    obtain ⟨_, _, _, _, _, _, next, rfl, _⟩ := prepare_some run
    exact (turned laws timed next).kept
  | none =>
    cases owed : s.send_error with
    | some _ =>
      unfold prepare at run
      simp only [owed] at run
      cases (Library.ok_pair_inj run).2
      exact .of_rows rfl rfl
    | none =>
      obtain ⟨_, _, next, rfl, _⟩ := prepare_none owed run
      exact (turned laws timed next).kept

/-- **`prepare` offers a datagram** to the address its header names: from the source it names while the host acquires
its address, else from the one that resolves to. -/
theorem prepare_offers (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n} (after : TableReads mem n s')
    (timed : Timed mem s) (told : FailuresTold mem s') {header} (run : prepare mem s now = ok (some header, s')) :
    ∃ m source initializing, Offers mem now m.local m.remote (tosOf m) s' ∧
      (if initializing then source = m.local else resolved m.local s'.source4 s'.source6 = ok source) ∧
      send_of source m.remote m.entry header.len initializing = ok header.requested := by
  have quiet := prepare_keeps_send_error mem run
  obtain ⟨at_, s1, m, source, initializing, free, next, rfl, first, sourced, asked⟩ := prepare_some run
  have turn := turned laws timed next
  refine ⟨m, source, initializing, ⟨turn.fresh, ?_⟩, sourced, asked⟩
  cases (first_effect mem s1 at_ _).mp first with
  | @socket sock _ read front =>
    have below : at_.val < n.val := by
      by_contra past
      cases Library.ok_inj ((laws.past _ n at_ after.count (by omega)).symm.trans read)
    obtain ⟨es, _, _, view⟩ := after.views at_ sock below read
    cases (front_effect _ _ _ _ _ _).mp front with
    | entry nonempty _ _ =>
      cases es with
      | nil => exact absurd (UScalar.eq_of_val_eq view.len) nonempty
      | cons e _ =>
        obtain rfl := Option.some.inj (Library.ok_inj ((front_view _ mem.coreconvertAsMutSelf_MetaSliceMetaInst _
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst view).symm.trans front))
        exact ⟨sock, read, turn.free _ _ rfl read, told (quiet.trans free) _ _ read nonempty, _, _, _, _, view, rfl, rfl, rfl⟩

/-- The hop of an IPv6 datagram is still looked up. Nothing is put off, and UDP offers the same datagram. -/
theorem waiting_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {token : U128}
    (run : waiting_for_v6 mem s token = ok s') :
    PutOffKept mem s s' ∧ ∀ {source destination tos}, Offers mem now source destination tos s →
      Offers mem now source destination tos s' := by
  obtain ⟨_, ran, effect⟩ := waiting_for_v6_effect mem laws s token
  rw [Library.ok_inj (ran.symm.trans run)] at effect
  rcases effect with ⟨rfl, _⟩ | ⟨sock, there, writes, _, reads⟩
  · exact ⟨.of_rows rfl rfl, id⟩
  · have time : s'.deferred_at = s.deferred_at := by rw [writes]
    have kept : PutOffKept mem s s' := by
      intro i new read on
      rw [reads] at read
      split at read
      · next here =>
        obtain rfl := Option.some.inj (Library.ok_inj read)
        refine ⟨time, sock, here ▸ there, ?_⟩
        split at on
        · next none_ => rw [ite_eq_left none_]; exact .same on rfl rfl rfl
        · next some_ => rw [ite_eq_right some_]; exact ⟨on, nofun, fun _ _ _ _ head => head⟩
      · exact ⟨time, new, read, .same on rfl rfl rfl⟩
    refine ⟨kept, fun offers => ⟨fun i new read on => ?_, ?_⟩⟩
    · obtain ⟨_, old, before, row⟩ := kept i new read on
      exact time.trans (offers.fresh i old before row.was)
    · obtain ⟨_, read, free, live, head⟩ := offers.asks
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
      refine ⟨_, (by rw [writes]; exact (reads s.chosen).trans (ite_eq_left rfl)), ?_⟩
      split
      · exact ⟨free, live, head⟩
      · exact ⟨free, nofun, head⟩

/-- **The layers below take no datagram.** What UDP offered is put off, and `Q` holds of it. -/
theorem PutOffOnly.deferred (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (put : PutOffOnly mem t Q s) {source destination tos}
    (offers : Offers mem now source destination tos s) (holds : now.val = t → Q source destination tos)
    (run : deferred mem s now = ok s') : PutOffOnly mem t Q s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred at run
  obtain ⟨sock, there, _, live, head⟩ := offers.asks
  rcases deferred_chosen_run mem run with ⟨slot, back, turn, early, row, rfl⟩ | rfl
  · obtain ⟨_, _, access⟩ := laws.law.agree s.rows s.chosen
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans row))
    obtain rfl := Library.ok_inj (access.row.symm.trans there)
    refine ⟨fun _ _ _ _ => early, fun {i new} read on => ?_⟩
    replace read := ((laws.law.write _ _ _ _ row _).rows i).symm.trans read
    split at read
    · obtain rfl := Option.some.inj (Library.ok_inj read)
      exact ⟨live, source, destination, tos, head, holds⟩
    · obtain ⟨live, source, destination, tos, head, holds⟩ := put.rows read on
      exact ⟨live, source, destination, tos, head, offers.fresh i new read on ▸ holds⟩
  · exact put.kept (.of_rows rfl rfl)

theorem emit_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {source destination tos}
    (offers : Offers mem now source destination tos s) {out out'} (run : emit mem s now out = ok (s', out')) :
    PutOffKept mem s s' := by
  obtain ⟨sock, there, free, _⟩ := offers.asks
  obtain ⟨time, slot, back, new, row, rows, alike⟩ := emit_run mem run
  obtain ⟨_, _, access⟩ := laws.law.agree s.rows s.chosen
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans row))
  obtain rfl := Library.ok_inj (access.row.symm.trans there)
  cases new with
  | none => cases alike
  | some _ => exact .write laws.law row rows time fun on => nomatch ((Option.some.inj alike).trans free).symm.trans on

theorem unsent_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {source destination tos why}
    (offers : Offers mem now source destination tos s) (run : unsent mem s now why = ok s') : PutOffKept mem s s' := by
  obtain ⟨sock, there, free, _⟩ := offers.asks
  obtain ⟨_, refused, rows, time⟩ := unsent_run mem run
  refine .trans (refuse_kept (s := { s with chosen := core.num.Usize.MAX }) laws (fun _ read on => ?_) refused) (.of_rows time rows)
  obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
  cases free.symm.trans on

/-- The report slot is filled with the refusal of a datagram whose lookup failed. -/
private theorem refill_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (run : Udp.queue_failed_v6 mem s = ok s') :
    PutOffKept mem s s' := by
  obtain ⟨_, refill⟩ := queue_failed_v6_run mem run
  cases refill with
  | unchanged => exact .of_rows rfl rfl
  | queued _ read failed _ drop =>
    refine .trans (refuse_kept laws (fun _ read' _ => ?_) drop) (.of_rows rfl rfl)
    exact Option.some.inj (Library.ok_inj (read.symm.trans read')) ▸ failed

theorem pull_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {answer} (timed : Timed mem s)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (answer, s')) : PutOffKept mem s s' := by
  cases pulls_of_pull mem run with
  | owed _ refill => exact refill_kept (s := { s with send_error := none }) laws refill
  | idle _ next => exact (turned laws timed next).kept
  | empty _ next _ => exact (turned laws timed next).kept
  | ready _ next _ _ => exact (turned laws timed next).kept
  | @judged at_ _ s1 _ _ _ next _ _ verdict =>
    have turn := turned laws timed next
    refine turn.kept.trans ?_
    cases verdict with
    | empty _ => exact .of_rows rfl rfl
    | @checked _ _ _ s2 _ _ drop recheck =>
      have dropped : PutOffKept mem s1 s2 := by
        cases drop with
        | kept => exact .of_rows rfl rfl
        | dropped refused =>
          exact refuse_kept laws (fun _ read on => nomatch (turn.free _ _ rfl read).symm.trans on) refused
      refine dropped.trans ?_
      cases recheck with
      | none row => exact .of_rows rfl (laws.none_back _ _ _ row)
      | @some _ sock _ row check =>
        refine .write laws.law row rfl rfl fun on => ?_
        obtain ⟨_, _, _, rfl⟩ := socket_check_source_writes check
        obtain ⟨_, _, access⟩ := laws.law.agree s2.rows at_
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans row))
        obtain ⟨_, _, read, before⟩ := dropped _ _ access.row on
        cases (turn.free _ _ rfl read).symm.trans before.was

/-- A lookup failed. A row whose first datagram waited for it may still be put off: only the time is known. -/
theorem failed_v6_timed (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (timed : Timed mem s) {hop : U128}
    (run : failed_v6 mem s now hop = ok s') : Timed mem s' := by
  have counted := run
  unfold failed_v6 at counted
  obtain ⟨n, count, -⟩ := Library.bind_ok_inv counted
  obtain ⟨after, marks, counted, ran⟩ := failed_resolution_effect mem laws s now hop n count
  refine Timed.kept (s := { s with rows := after }) (fun i sock read on => ?_) (refill_kept laws (ran.symm.trans run))
  by_cases inside : i.val < n.val
  · rw [marks i inside] at read
    obtain ⟨slot, before, read⟩ := Library.bind_ok_inv read
    cases slot with
    | none => cases Library.ok_inj read
    | some old =>
      obtain rfl := Option.some.inj (Library.ok_inj read)
      exact timed i old before on
  · cases Library.ok_inj ((laws.past _ n i counted (by omega)).symm.trans read)

/-- **The layers below take datagrams again:** nothing is put off. -/
theorem PutOffOnly.unblocked (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (timed : Timed mem s)
    (run : unblocked mem s = ok s') : PutOffOnly mem t Q s' := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · obtain rfl := Library.ok_inj ((unblocked_quiet mem quiet).symm.trans run)
    exact .none_ fun {i sock} read => Bool.eq_false_iff.mpr fun on => timed i sock read on quiet
  · exact .none_ (clear_deferred_free mem laws ((unblocked_held mem quiet).symm.trans run))

private theorem check_loop_deferred (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {source4 source6 addresses count} :
    ∀ rows at_ rows', Udp.check_sources_loop mem rows source4 source6 addresses count at_ = ok rows' → ∀ i sock,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some sock) → sock.deferred = true →
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some old) ∧ old.deferred = true := by
  apply Udp.check_sources_loop.fixpoint_induct mem source4 source6 addresses count
    (motive := fun loop => ∀ rows at_ rows', loop rows at_ = ok rows' → ∀ i sock,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some sock) → sock.deferred = true →
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some old) ∧ old.deferred = true)
    (Loop.answers_admissible2 _)
  intro loop ih rows at_ rows' run i sock read on
  dsimp only at run
  split at run
  · obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, read, on⟩ := ih _ _ _ run i sock read on
    cases slot with
    | none =>
      cases Library.ok_inj wrote
      exact ⟨mid, laws.none_back _ _ _ row ▸ read, on⟩
    | some old =>
      obtain ⟨new, check, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      rw [(laws.law.write _ _ _ _ row new).rows i] at read
      split at read
      · next here =>
        cases Library.ok_inj read
        obtain ⟨_, _, _, rfl⟩ := socket_check_source_writes check
        obtain ⟨_, _, access⟩ := laws.law.agree rows at_
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans row))
        exact ⟨old, here ▸ access.row, on⟩
      · exact ⟨mid, read, on⟩
  · cases Library.ok_inj run; exact ⟨sock, read, on⟩

/-- A check of the sources puts off nothing. -/
theorem check_sources_timed (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (timed : Timed mem s) (run : Udp.check_sources mem s = ok s') :
    Timed mem s' := by
  unfold Udp.check_sources at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  intro i sock read on
  obtain ⟨old, before, on⟩ := check_loop_deferred laws _ _ _ loop i sock read on
  exact timed i old before on

theorem check_sources_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n} (table : TableReads mem n s) (run : Udp.check_sources mem s = ok s') : PutOffKept mem s s' := by
  obtain ⟨a, reads⟩ := table.addresses
  obtain ⟨rows, ran, checked⟩ := udp_check_sources metas laws table.count reads table.views
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  intro i new read on
  obtain ⟨slot, _, access⟩ := laws.law.agree s.rows i
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj ((laws.past _ n i checked.count (by omega)).symm.trans read)
  cases slot with
  | none => cases Library.ok_inj ((checked.empty i (by simp) inside access.row).symm.trans read)
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock inside access.row
    obtain ⟨_, _, _, read', out⟩ := checked.row i sock es met pay (by simp) inside access.row view
    obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
    exact ⟨rfl, sock, access.row, checked_kept metas reads out.call on⟩

theorem bind_at_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {a} (reads : ReadsAs mem.AddressListInst s.addresses a) {at_ req outcome}
    (run : Udp.bind_at mem s at_ req = ok (outcome, s')) : PutOffKept mem s s' := by
  have wrote {s1 : Udp X M P R AD} {req} (rows : s1.rows = s.rows) (time : s1.deferred_at = s.deferred_at)
      (list : s1.addresses = s.addresses) (write : BindRowRun mem s1 at_ req outcome s') : PutOffKept mem s s' := by
    refine .trans (.of_rows time rows) ?_
    cases write with
    | missing row => exact .of_rows rfl (laws.none_back _ _ _ row)
    | wrote row bind check =>
      refine .write laws.law row rfl rfl fun on => .trans ?_ (checked_kept metas (list ▸ reads) check on)
      replace on := (checked_kept metas (list ▸ reads) check on).was
      by_cases zero : req.port = 0#u16
      · obtain ⟨-, rfl⟩ := socket_bind_zero zero bind
        exact .same on rfl rfl rfl
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((socket_bind_bound _ _ _ _ _ req zero).symm.trans bind)
        exact .same on rfl rfl rfl
  cases (bind_at_effect mem s s' at_ req outcome).mp run with
  | drawn _ _ _ _ _ _ write => exact wrote (s1 := drewPort s) rfl rfl rfl write
  | named _ _ _ _ _ write => exact wrote rfl rfl rfl write
  | _ => exact .of_rows rfl rfl

/-- A bootstrap permission is written to a row. -/
private theorem permission_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_ slot back} {mode : Bootstrap}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (slot, back)) :
    PutOffKept mem s { s with rows := back (slot.map fun sock => { sock with bootstrap := mode }) } := by
  cases slot with
  | none => exact .of_rows rfl (laws.none_back _ _ _ row)
  | some _ => exact .write laws.law row rfl rfl (.same · rfl rfl rfl)

theorem end_bootstrap_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_} (run : Udp.end_bootstrap mem s at_ = ok s') :
    PutOffKept mem s s' := by
  obtain ⟨_, _, row, rfl⟩ := end_bootstrap_run mem run
  exact permission_kept laws row

theorem permit_bootstrap_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n} (table : TableReads mem n s) {at_ answer}
    (run : Udp.permit_bootstrap mem s at_ = ok (answer, s')) : PutOffKept mem s s' := by
  obtain rfl | ⟨s1, _, _, revoked, row, rfl⟩ := permit_bootstrap_run mem run
  · exact .of_rows rfl rfl
  refine .trans ?_ (permission_kept laws row)
  obtain rfl | ⟨port, revoked⟩ := revoked
  · exact .of_rows rfl rfl
  obtain ⟨_, ran, out⟩ := revoke_ended_spec mem laws.law laws.none_back s port n table.count fun i sock inside read =>
    have ⟨_, _, _, view⟩ := table.views i sock inside read
    have ⟨q, _, revoke⟩ := revoke_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view port
    ⟨q, revoke.call⟩
  obtain rfl := Library.ok_inj (ran.symm.trans revoked)
  intro i new read on
  by_cases inside : i.val < n.val
  · cases out.revoked i (by simp) inside with
    | empty _ after => cases Library.ok_inj (after.symm.trans read)
    | @socket sock _ before call after =>
      obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
      refine ⟨rfl, sock, before, on, id, fun _ _ _ _ ⟨m, later, _, _, view, source, destination, tos⟩ => ?_⟩
      obtain ⟨_, _, revoke⟩ := revoke_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view port
      obtain rfl := Library.ok_inj (revoke.call.symm.trans call)
      exact ⟨_, _, _, _, revoke.view, by rw [revokeMeta_rest]; exact source, by rw [revokeMeta_rest]; exact destination,
        (revoked_tos port m).trans tos⟩
  · exact ⟨rfl, new, (out.outside i (.inr (by omega))).symm.trans read, .same on rfl rfl rfl⟩

/-- A datagram joins the queue behind the first. -/
private theorem joined_kept {sock : Socket M P} {tx : Queue M P} (on : sock.deferred = true)
    (joins : ∀ {es met pay}, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay → tx = sock.tx ∨ ∃ gap last met' pay', View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx (es.map (moved gap) ++ [last]) met' pay') :
    RowPutOffKept mem sock { sock with tx } := by
  refine ⟨on, id, fun _ _ _ _ head => ?_⟩
  obtain ⟨m, later, met, pay, view, ends⟩ := head
  obtain rfl | ⟨gap, last, _, _, after⟩ := joins view
  · exact ⟨m, later, met, pay, view, ends⟩
  · exact ⟨_, _, _, _, after, ends⟩

theorem push_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {sock : Socket M P} {source destination port entry data taken tx} (on : sock.deferred = true)
    (run : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx source destination port entry data = ok (taken, tx)) :
    RowPutOffKept mem sock { sock with tx } := joined_kept on fun view => by
  obtain ⟨taken, _, out⟩ := push_tx_view _ _ _ _ metas payloads view source destination port entry data
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans run)
  cases taken with
  | false => exact .inl (out.full rfl).1
  | true =>
    obtain ⟨_, gap, _, _, queued⟩ := out.queued rfl
    exact .inr ⟨gap, _, _, _, queued.view⟩

theorem reserve_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    {sock : Socket M P} {source destination port entry len place tx} (on : sock.deferred = true)
    (run : Queue.reserve mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx source destination port entry len = ok (place, tx)) :
    RowPutOffKept mem sock { sock with tx } := joined_kept on fun view => by
  obtain ⟨place, _, out⟩ := reserve_view _ _ _ _ metas payloads view source destination port entry len
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (out.call.symm.trans run)
  cases place with
  | none => exact .inl (out.full rfl).1
  | some _ =>
    obtain ⟨gap, _, _, queued⟩ := out.queued _ rfl
    exact .inr ⟨gap, _, _, _, queued.view⟩

end UdpLayerTop
