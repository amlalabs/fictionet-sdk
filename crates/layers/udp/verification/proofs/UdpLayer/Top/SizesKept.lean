import UdpLayer.Effect.BindWrites
import UdpLayer.Effect.PermitBootstrap
import UdpLayer.Effect.Refused
import UdpLayer.Effect.Send
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.SocketReceive
import UdpLayer.Top.AgedCalls
import UdpLayer.Top.SocketBind
import UdpLayer.Top.SocketSizes

/-! # No call of UDP changes the size of a queue

`SizesKept mem table after`: every row holds a socket where it did, whose queues have the sizes they had. What queues
nothing to send has it from `UdpAged`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple

abbrev SizesKept (mem : memory.Memory X M P R AD) : R → R → Prop := EachRow mem (SameMemory mem)

theorem SizesKept.refl (table : R) : SizesKept mem table table := EachRow.refl .refl table

variable (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
include metas payloads

theorem UdpRowsAged.sizes {table after : R} (aged : UdpRowsAged mem table after) : SizesKept mem table after :=
  aged.mono fun _ _ is => ⟨is.rxSizes metas payloads, is.tx.sizes metas payloads⟩

theorem UdpAged.sizes (aged : UdpAged mem s s') : SizesKept mem s.rows s'.rows := aged.rows.sizes metas payloads

variable (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
include rows

private theorem bind_row_sizes {at_ req outcome} (write : BindRowRun mem s at_ req outcome s') :
    SizesKept mem s.rows s'.rows := by
  cases write with
  | missing row => exact .write (rows_ok rows) .refl row .none
  | @wrote _ sock bound _ _ row bind check =>
    have bound : SameMemory mem sock bound := by
      by_cases zero : req.port = 0#u16
      · obtain ⟨-, rfl⟩ := socket_bind_zero zero bind
        exact {}
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((socket_bind_bound _ _ _ _ _ req zero).symm.trans bind)
        exact {}
    have checked := UdpRowPolled.checked check
    exact .write (rows_ok rows) .refl row
      (.some (bound.trans ⟨checked.rxSizes metas payloads, checked.tx.sizes metas payloads⟩))

theorem bind_sizes {req answer} (run : Udp.bind mem s req = ok (answer, s')) : SizesKept mem s.rows s'.rows := by
  obtain rfl | rfl | ⟨_, _, _, _, rfl | rfl, write⟩ := bind_writes run
  · exact .refl _
  · exact .refl _
  · exact bind_row_sizes metas payloads rows write
  · exact bind_row_sizes (s := drewPort s) metas payloads rows write

theorem bind_at_sizes {at_ req outcome} (run : Udp.bind_at mem s at_ req = ok (outcome, s')) :
    SizesKept mem s.rows s'.rows := by
  cases (bind_at_effect mem s s' at_ req outcome).mp run with
  | drawn _ _ _ _ _ _ write => exact bind_row_sizes (s := drewPort s) metas payloads rows write
  | named _ _ _ _ _ write => exact bind_row_sizes metas payloads rows write
  | _ => exact .refl _

private theorem queue_anywhere_sizes {source remote port entry options data queued}
    (run : Udp.queue_anywhere mem s source remote port entry options data = ok (queued, s')) : SizesKept mem s.rows s'.rows := by
  unfold Udp.queue_anywhere at run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine EachRow.of_run SameMemory.trans (n := n) (rows := Prod.snd)
    (loop := fun table at_ => Udp.queue_anywhere_loop mem table source remote port entry options data n at_) (fun {table at_ out} run => ?_) loop
  rw [Udp.queue_anywhere_loop] at run
  split at run
  · next inside =>
    obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none =>
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      exact .inr ⟨_, next, inside, .write (rows_ok rows) .refl row .none, advance, run⟩
    | some sock =>
      obtain ⟨⟨taken, tx⟩, push, run⟩ := Library.bind_ok_inv run
      have wrote : SizesKept mem table (back (some { sock with tx })) :=
        .write (rows_ok rows) .refl row (.some (.pushed metas payloads push))
      cases taken with
      | true => cases Library.ok_inj run; exact .inl wrote
      | false =>
        obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
        exact .inr ⟨_, next, inside, wrote, advance, run⟩
  · cases Library.ok_inj run
    exact .inl (SizesKept.refl _)

theorem send_sizes {req answer} (run : Udp.send mem s req = ok (answer, s')) : SizesKept mem s.rows s'.rows := by
  cases (send_effect mem s s' req answer).1 run with
  | options | too_many | too_big | no_source => exact .refl _
  | vanished _ _ row => exact .write (rows_ok rows) .refl row .none
  | bootstrap _ _ row push =>
    exact .write (rows_ok rows) .refl row (.some (.pushed metas payloads push))
  | ordinary _ _ _ _ queue => exact queue_anywhere_sizes metas payloads rows queue

omit metas payloads in
private theorem permission_sizes {at_ slot back} {mode : Bootstrap}
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (slot, back)) :
    SizesKept mem s.rows (back (slot.map fun sock => { sock with bootstrap := mode })) :=
  .write (rows_ok rows) .refl row (by cases slot <;> [exact .none; exact .some {}])

omit metas payloads in
theorem end_bootstrap_sizes {at_} (run : Udp.end_bootstrap mem s at_ = ok s') : SizesKept mem s.rows s'.rows := by
  obtain ⟨_, _, row, rfl⟩ := end_bootstrap_run mem run
  exact permission_sizes rows row

omit payloads in
private theorem revoke_ended_sizes {port} (run : Udp.revoke_ended mem s port = ok s') : SizesKept mem s.rows s'.rows := by
  unfold Udp.revoke_ended at run
  obtain ⟨n, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  refine EachRow.of_loop .refl SameMemory.trans (n := n)
    (loop := fun table at_ => Udp.revoke_ended_loop mem table port n at_)
    (fun table at_ stop => ?_) (fun table at_ after inside run => ?_) loop
  · rw [Udp.revoke_ended_loop, ite_eq_right stop]
  · rw [Udp.revoke_ended_loop, ite_eq_left inside] at run
    obtain ⟨⟨slot, back⟩, row, run⟩ := Library.bind_ok_inv run
    obtain ⟨mid, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
    refine ⟨mid, next, ?_, advance, run⟩
    cases slot with
    | none => cases Library.ok_inj wrote; exact .write (rows_ok rows) .refl row .none
    | some _ =>
      obtain ⟨_, revoked, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      exact .write (rows_ok rows) .refl row (.some { tx := revoke_unspecified_sizes metas _ revoked })

omit payloads in
theorem permit_bootstrap_sizes {at_ answer} (run : Udp.permit_bootstrap mem s at_ = ok (answer, s')) :
    SizesKept mem s.rows s'.rows := by
  obtain rfl | ⟨s1, _, _, rfl | ⟨port, revoked⟩, row, rfl⟩ := permit_bootstrap_run mem run
  · exact .refl _
  · exact permission_sizes rows row
  · exact .trans .trans (revoke_ended_sizes metas rows revoked) (permission_sizes rows row)

theorem call_sizes {now request out answer out'} (run : Udp.call mem s now request out = ok (answer, s', out')) :
    SizesKept mem s.rows s'.rows := by
  unfold Udp.call at run
  cases request with
  | Bind =>
    obtain ⟨⟨_, _⟩, bind, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact bind_sizes metas payloads rows bind
  | Send =>
    obtain ⟨⟨_, _⟩, send, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact send_sizes metas payloads rows send
  | Query =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .refl _
  | Close =>
    obtain ⟨⟨slot, _⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => cases Library.ok_inj run; exact .write (rows_ok rows) .refl row .none
    | some sock =>
      simp only [close_eq, bind_ok] at run
      cases Library.ok_inj run
      exact .write (rows_ok rows) .refl row (.some { rx := ⟨.refl _, .refl _⟩ })
  | Receive =>
    obtain ⟨⟨slot, _⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => cases Library.ok_inj run; exact .write (rows_ok rows) .refl row .none
    | some sock =>
      obtain ⟨⟨_, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, rfl | pop, rfl⟩ := receive_writes _ _ _ _ receive
      · exact .write (rows_ok rows) .refl row (.some {})
      · exact .write (rows_ok rows) .refl row (.some (.popped pop))
  | PermitBootstrap =>
    obtain ⟨⟨permitted, _⟩, permit, run⟩ := Library.bind_ok_inv run
    have kept := permit_bootstrap_sizes metas rows permit
    cases permitted <;> (cases Library.ok_inj run; exact kept)
  | EndBootstrap =>
    obtain ⟨_, ended, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact end_bootstrap_sizes rows ended

end UdpLayerTop
