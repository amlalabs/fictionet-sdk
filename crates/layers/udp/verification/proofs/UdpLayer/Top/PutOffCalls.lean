import UdpLayer.Effect.Arrive
import UdpLayer.Effect.BindAt
import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Emit
import UdpLayer.Effect.PermitBootstrap
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.RevokeEnded
import UdpLayer.Effect.SocketBind
import UdpLayer.Effect.Unblocked
import UdpLayer.Effect.Unsent
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Lookup
import UdpLayer.Top.QueueFailedV6
import UdpLayer.Top.PullWork
import UdpLayer.Top.PutOffRows

/-! # What the calls put off, and that they keep the size of the send queues

`deferred` puts off the datagram `prepare` offered (`prepare_offers`, `PutOffOnly.deferred`), `unblocked` lets all go
(`PutOffOnly.unblocked`), and every other call keeps what is put off. Each keeps the size of every send queue
(`SendsKept`). -/

open Aeneas Aeneas.Std Result fictionet_core.addresses fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue
open Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal (prepare emit unsent deferred unblocked waiting_for_v6)

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {t : Nat} {Q : Address → Address → U8 → Prop}
  {s s' : Udp X M P R AD} {now : U64}

/-- At `now` UDP offers a datagram from `source` to `destination` with the octet `tos`: the oldest of the chosen socket
that is not put off. What is put off was put off then. -/
structure Offers (mem : memory.Memory X M P R AD) (now : U64) (source destination : Address)
    (tos : U8) (s : Udp X M P R AD) : Prop where
  fresh : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.waiting ≠ 0#usize → s.deferred_at = now
  asks : ∃ sock es met pay m, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    es[sock.waiting.val]? = some m ∧ m.local = source ∧ m.remote = destination ∧ tosOf m = tos

theorem arrive_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {below up}
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).arrive s now below = ok (up, s')) : SendsKept mem s s' := by
  have queued {at_ d octets p port specific} (run : QueueArrivalRun mem s at_ d octets p port specific s') :
      SendsKept mem s s' := by
    cases run with
    | queued _ row _ => exact .write laws.law row rfl rfl (.same rfl rfl)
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

/-- Every datagram may go: none is put off any more. -/
private theorem cleared_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (run : Udp.clear_deferred mem s = ok s') :
    SendsKept mem s s' := by
  intro _ _ read
  obtain ⟨old, was, rfl⟩ := (clear_deferred_each laws run).back laws read
  exact ⟨old, was, .of_tx rfl, fun on => absurd rfl on⟩

/-- The choice of a socket puts off nothing. -/
private theorem turn_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {turn}
    (next : NextTurn mem s now turn s') : SendsKept mem s s' := by
  rcases retry_at_run next.retried with ⟨rfl, -⟩ | cleared
  · exact .of_rows rfl rfl
  · exact cleared_kept laws cleared

theorem prepare_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {header}
    (run : prepare mem s now = ok (header, s')) : SendsKept mem s s' := by
  cases prepares_of_prepare mem run with
  | owed => exact .of_rows rfl rfl
  | idle _ turn | empty _ turn | unfit _ turn | ready _ turn => exact (turn_kept laws turn).trans (.of_rows rfl rfl)

/-- **`prepare` offers a datagram** to the address its header names: from the source it names while the host acquires
its address, else from the one that resolves to. -/
theorem prepare_offers (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n} (after : TableReads mem n s')
    (timed : Timed mem s) {header} (run : prepare mem s now = ok (some header, s')) :
    ∃ m source initializing, Offers mem now m.local m.remote (tosOf m) s' ∧
      (if initializing then source = m.local else resolved m.local s'.source4 s'.source6 = ok source) ∧
      send_of source m.remote m.entry header.len initializing = ok header.requested := by
  have timed' := timed.kept (prepare_kept laws run).putsOffNone
  cases prepares_of_prepare mem run with
  | @ready at_ _ m s1 initializing source _ _ turn first _ _ from_ _ asked =>
    refine ⟨m, source, initializing, ⟨fun i sock read on =>
      (retry_at_time turn.retried).resolve_left (timed' i sock read on), ?_⟩, ?_, asked⟩
    · cases (first_effect mem s1 at_ _).1 first with
      | @socket sock _ read next =>
        have below : at_.val < n.val := by
          by_contra past
          cases Library.ok_inj ((laws.past _ n at_ after.count (Nat.le_of_not_lt past)).symm.trans read)
        obtain ⟨es, _, _, view⟩ := after.views at_ sock below read
        exact ⟨sock, es, _, _, m, read, view, Library.ok_inj ((at_view _ _ _ _ view _).symm.trans next), rfl, rfl, rfl⟩
    · cases initializing with
      | true => exact (Library.ok_inj from_).symm
      | false => exact from_

/-- The hop of an IPv6 datagram is still looked up. Nothing is put off, and UDP offers the same datagram. -/
theorem waiting_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {token : U128}
    (run : waiting_for_v6 mem s token = ok s') :
    SendsKept mem s s' ∧ ∀ {source destination tos}, Offers mem now source destination tos s →
      Offers mem now source destination tos s' := by
  rcases waiting_for_v6_run mem laws run with rfl | ⟨sock, put, tx, row, marked, rfl⟩
  · exact ⟨.of_rows rfl rfl, id⟩
  · have kept : SendsKept mem s { s with rows := put (some { sock with tx }) } :=
      .write laws.law row rfl rfl (marked_kept metas marked)
    refine ⟨kept, fun offers => ⟨fun i new read on => ?_, ?_⟩⟩
    · obtain ⟨old, before, -, putOff⟩ := kept i new read
      obtain ⟨time, was⟩ := putOff on
      exact time.trans (offers.fresh i old before was.was)
    · obtain ⟨_, es, met, pay, m, read, view, next, ends⟩ := offers.asks
      obtain ⟨_, _, access⟩ := laws.law.agree s.rows s.chosen
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
      obtain rfl := Option.some.inj (Library.ok_inj (access.row.symm.trans read))
      obtain ⟨_, _, ran, _, view'⟩ := set_wait_view _ _ _ mem.coreconvertAsMutSelf_PayloadSliceU8Inst metas view sock.waiting (.Resolving token)
      obtain rfl := Library.ok_inj (ran.symm.trans marked)
      refine ⟨_, _, _, _, waitingFor (.Resolving token) m,
        ((laws.law.write _ _ _ _ row _).rows _).trans (ite_eq_left rfl), view', ?_, ends⟩
      simp [next]

/-- **The layers below take no datagram.** What UDP offered is put off, and `Q` holds of it. -/
theorem PutOffOnly.deferred (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (put : PutOffOnly mem t Q s) {source destination tos}
    (offers : Offers mem now source destination tos s) (holds : now.val = t → Q source destination tos)
    (run : deferred mem s now = ok s') : PutOffOnly mem t Q s' := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred at run
  rcases deferred_chosen_run mem run with ⟨slot, _, back, early, row, one, rfl⟩ | rfl
  · obtain ⟨sock, es, met, pay, m, there, view, next, rfl, rfl, rfl⟩ := offers.asks
    obtain ⟨_, _, access⟩ := laws.law.agree s.rows s.chosen
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (access.row_mut.symm.trans row)
    obtain rfl := Library.ok_inj (access.row.symm.trans there)
    cases one with
    | @socket _ new one =>
      refine ⟨fun _ _ _ _ => early, fun {i other} read on => ?_⟩
      replace read := ((laws.law.write _ _ _ _ row _).rows i).symm.trans read
      split at read
      · obtain rfl := Option.some.inj (Library.ok_inj read)
        have below := (List.getElem?_eq_some_iff.1 next).1
        have more : new.waiting.val = sock.waiting.val + 1 :=
          one.waiting.trans (ite_eq_left (show sock.waiting.val < sock.tx.len.val from view.len ▸ below))
        refine ⟨es.take new.waiting.val, ⟨es, met, pay, by rw [one.others]; exact view, by omega, rfl⟩, fun now_ m' among => ?_⟩
        rw [more, List.take_add_one, next, Option.toList_some, List.mem_append, List.mem_singleton] at among
        rcases among with older | rfl
        · have on : sock.waiting ≠ 0#usize := fun none_ => by simp [none_] at older
          exact put.row ((congrArg _ (offers.fresh _ _ there on)).trans now_) there view older
        · exact holds now_
      · obtain ⟨off, are, holds⟩ := put.rows read on
        exact ⟨off, are, fun now_ => holds ((congrArg _ (offers.fresh i other read on)).trans now_)⟩
  · exact put.kept (SendsKept.of_rows rfl rfl).putsOffNone

theorem unblocked_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (run : unblocked mem s = ok s') :
    SendsKept mem s s' := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · obtain rfl := Library.ok_inj ((unblocked_quiet mem quiet).symm.trans run)
    exact .of_rows rfl rfl
  · exact cleared_kept laws ((unblocked_held mem quiet).symm.trans run)

/-- **The layers below take datagrams again:** nothing is put off. -/
theorem PutOffOnly.unblocked (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (timed : Timed mem s)
    (run : unblocked mem s = ok s') : PutOffOnly mem t Q s' := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · obtain rfl := Library.ok_inj ((unblocked_quiet mem quiet).symm.trans run)
    exact .none_ fun {i sock} read => by_contra fun on => timed i sock read on quiet
  · exact .none_ fun {_ _} read => by
      obtain ⟨_, -, rfl⟩ := (clear_deferred_each laws ((unblocked_held mem quiet).symm.trans run)).back laws read
      rfl

section Removed

variable (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
  (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include metas payloads laws

private theorem refuse_kept {at_} (run : Udp.refuse mem s at_ = ok s') : SendsKept mem s s' := by
  cases (refuse_effect mem s at_ s').mp run with
  | absent write => exact .of_rows rfl (laws.none_back _ _ _ write)
  | dropped write drop => exact .write laws.law write rfl rfl (removed_kept metas payloads drop (by simp))

theorem emit_kept {out out'} (run : emit mem s now out = ok (s', out')) : SendsKept mem s s' := by
  obtain ⟨_, _, rfl, left_, _⟩ := emit_run mem run
  cases left_ with
  | @kept slot _ chosen _ =>
    cases slot with
    | none => exact .of_rows rfl (laws.none_back _ _ _ chosen)
    | some _ => exact .write laws.law chosen rfl rfl (.same rfl rfl)
  | sent chosen taken => exact .write laws.law chosen rfl rfl (removed_kept metas payloads taken (by simp))

theorem unsent_kept {why} (run : unsent mem s now why = ok s') : SendsKept mem s s' := by
  obtain ⟨_, _, _, _, refused, _, rfl⟩ := (unsent_effect ..).1 run
  exact .trans (refuse_kept (s := { s with chosen := core.num.Usize.MAX }) metas payloads laws refused) (.of_rows rfl rfl)

/-- The report slot is filled with the refusal of a datagram whose lookup failed. -/
theorem refill_kept (run : Udp.queue_failed_v6 mem s = ok s') : SendsKept mem s s' := by
  rcases queue_failed_v6_run mem laws run with rfl | ⟨_, _, _, _, _, _, row, -, removed, fewer, rfl⟩
  · exact .of_rows rfl rfl
  · exact .write laws.law row rfl rfl (removed_kept metas payloads removed fewer)

theorem pull_kept {answer}
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
      mem).pull s now = ok (answer, s')) : SendsKept mem s s' := by
  cases pulls_of_pull mem run with
  | owed _ refill => exact refill_kept (s := { s with send_error := none }) metas payloads laws refill
  | idle _ turn | empty _ turn | ready _ turn => exact turn_kept laws turn
  | @judged _ _ s1 _ _ _ turn _ _ verdict =>
    refine (turn_kept laws turn).trans ?_
    cases verdict with
    | empty _ => exact .of_rows rfl rfl
    | @checked _ _ s2 _ _ drop recheck =>
      have dropped : SendsKept mem s1 s2 := by
        cases drop with
        | kept => exact .of_rows rfl rfl
        | dropped refused => exact refuse_kept metas payloads laws refused
      refine dropped.trans ?_
      cases recheck with
      | none row => exact .of_rows rfl (laws.none_back _ _ _ row)
      | some row check => exact .write laws.law row rfl rfl (checked_kept metas check)

end Removed

theorem check_sources_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (run : Udp.check_sources mem s = ok s') : SendsKept mem s s' := by
  obtain ⟨_, _, rfl, each⟩ := check_sources_each laws (E := RowSendsKept mem) (fun _ => .same rfl rfl) .trans (checked_kept metas) run
  intro i new read
  obtain ⟨old, was, kept⟩ := each.back laws read
  exact ⟨old, was, kept.room, fun on => ⟨rfl, kept.putOff on⟩⟩

/-- A socket is bound at a row. -/
theorem bind_row_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_ req outcome}
    (write : BindRowRun mem s at_ req outcome s') : SendsKept mem s s' := by
  cases write with
  | missing row => exact .of_rows rfl (laws.none_back _ _ _ row)
  | wrote row bind check =>
    refine .write laws.law row rfl rfl (.trans ?_ (checked_kept metas check))
    by_cases zero : req.port = 0#u16
    · obtain ⟨-, rfl⟩ := socket_bind_zero zero bind
      exact .same rfl rfl
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((socket_bind_bound _ _ _ _ _ req zero).symm.trans bind)
      exact .same rfl rfl

theorem bind_at_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_ req outcome}
    (run : Udp.bind_at mem s at_ req = ok (outcome, s')) : SendsKept mem s s' := by
  cases (bind_at_effect mem s s' at_ req outcome).mp run with
  | drawn _ _ _ _ _ _ write => exact .trans (s' := drewPort s) (.of_rows rfl rfl) (bind_row_kept metas laws write)
  | named _ _ _ _ _ write => exact bind_row_kept metas laws write
  | _ => exact .of_rows rfl rfl

/-- A bootstrap permission is written to a row. -/
private theorem permission_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_ slot back} {mode : Bootstrap}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (slot, back)) :
    SendsKept mem s { s with rows := back (slot.map fun sock => { sock with bootstrap := mode }) } := by
  cases slot with
  | none => exact .of_rows rfl (laws.none_back _ _ _ row)
  | some _ => exact .write laws.law row rfl rfl (.same rfl rfl)

theorem end_bootstrap_kept (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {at_} (run : Udp.end_bootstrap mem s at_ = ok s') :
    SendsKept mem s s' := by
  obtain ⟨_, _, row, rfl⟩ := end_bootstrap_run mem run
  exact permission_kept laws row

theorem permit_bootstrap_kept (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n} (table : TableReads mem n s) {at_ answer}
    (run : Udp.permit_bootstrap mem s at_ = ok (answer, s')) : SendsKept mem s s' := by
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
  intro i new read
  by_cases inside : i.val < n.val
  · cases out.revoked i (by simp) inside with
    | empty _ after => cases Library.ok_inj (after.symm.trans read)
    | @socket sock _ before call after =>
      obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
      have kept := revoked_kept metas call
      exact ⟨sock, before, kept.room, fun on => ⟨rfl, kept.putOff on⟩⟩
  · exact ⟨new, (out.outside i (.inr (by omega))).symm.trans read, .of_tx rfl, fun on => ⟨rfl, .same on rfl rfl⟩⟩

end UdpLayerTop
