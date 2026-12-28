import UdpLayer.Effect.Send
import UdpLayer.Effect.SocketClose
import UdpLayer.Effect.SocketReceive
import UdpLayer.Step.Bind
import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Top.PutOffCalls

/-! # What a request of the user puts off

A request of the user puts off nothing, and every send queue keeps its size (`call_kept`): a bind (`bind_kept`), a send
(`send_kept`), and the ones that write one socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpEffect UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {s s' : Udp X M P R AD}
  {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
  (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
  (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
include metas laws sim

theorem bind_kept {req answer} (run : Udp.bind mem s req = ok (answer, s')) : SendsKept mem s s' := by
  have runs := bind_runs mem metas laws sim req
  generalize called : Udp.bind mem s req = result at runs
  cases runs with
  | port_zero | not_local | mismatch =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (called.symm.trans run)
    exact .of_rows rfl rfl
  | ephemeral =>
    obtain rfl | rfl | ⟨_, _, _, write⟩ := bind_ephemeral_run mem (called.symm.trans run)
    · exact .of_rows rfl rfl
    · exact .of_rows rfl rfl
    · exact .trans (s' := drewPort s) (.of_rows rfl rfl) (bind_row_kept metas laws write)
  | explicit _ _ scan =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (called.symm.trans run)
    cases scan with
    | clash _ clash => cases clash.refused; exact .of_rows rfl rfl
    | full _ _ refused => cases refused; exact .of_rows rfl rfl
    | binds _ _ _ binds => cases binds.result; exact bind_row_kept metas laws (.wrote binds.row binds.bind binds.check)

include payloads

theorem send_kept {req answer} (run : Udp.send mem s req = ok (answer, s')) : SendsKept mem s s' := by
  cases (send_effect mem s s' req answer).1 run with
  | options | too_big | no_source => exact .of_rows rfl rfl
  | vanished _ _ row => exact .of_rows rfl (laws.none_back _ _ _ row)
  | bootstrap _ _ row push => exact .write laws.law row rfl rfl (push_kept metas payloads push)
  | ordinary _ _ _ _ queue =>
    unfold Udp.queue_anywhere at queue
    obtain ⟨_, count, queue⟩ := Library.bind_ok_inv queue
    obtain rfl := Library.ok_inj (sim.count.symm.trans count)
    obtain ⟨_, queued, out⟩ := queue_anywhere_loop_spec mem metas payloads laws _ _ _ _ _ n _ 0#usize s.rows rfl (by simp) sim.count
      fun i sock _ inside read => have ⟨_, _, _, tx⟩ := (sim.rows.choose_spec.1 i sock inside read).tx; ⟨_, _, _, tx.view⟩
    rw [out.loop, bind_ok] at queue
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj queue
    have rows := out.queued
    cases queued with
    | false => exact .of_reads rfl rows.1
    | true =>
      obtain ⟨_, _, _, at_⟩ := rows
      exact .row rfl at_.row at_.rows (push_kept metas payloads at_.push)

/-- **A request of the user puts off nothing.** -/
theorem call_kept {now request out answer out'} (run : Udp.call mem s now request out = ok (answer, s', out')) :
    SendsKept mem s s' := by
  unfold Udp.call at run
  cases request with
  | Bind =>
    obtain ⟨⟨_, _⟩, bind, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact bind_kept metas laws sim bind
  | Send =>
    obtain ⟨⟨_, _⟩, send, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact send_kept metas payloads laws sim send
  | Query =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .of_rows rfl rfl
  | Close =>
    obtain ⟨⟨slot, _⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => cases Library.ok_inj run; exact .of_rows rfl (laws.none_back _ _ _ row)
    | some sock =>
      simp only [close_eq, bind_ok] at run
      cases Library.ok_inj run
      exact .write laws.law row rfl rfl (.same rfl rfl)
  | Receive =>
    obtain ⟨⟨slot, _⟩, row, run⟩ := Library.bind_ok_inv run
    cases slot with
    | none => cases Library.ok_inj run; exact .of_rows rfl (laws.none_back _ _ _ row)
    | some sock =>
      obtain ⟨⟨_, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨_, rfl⟩ := receive_writes _ _ _ _ receive
      exact .write laws.law row rfl rfl (.same rfl rfl)
  | PermitBootstrap =>
    obtain ⟨⟨permitted, _⟩, permit, run⟩ := Library.bind_ok_inv run
    have kept := permit_bootstrap_kept metas laws (n := n) ⟨sim.count, fun i sock inside read =>
      have ⟨_, _, _, tx⟩ := (sim.rows.choose_spec.1 i sock inside read).tx; ⟨_, _, _, tx.view⟩, ⟨_, sim.config.addresses⟩,
      ⟨_, sim.boot.mode, sim.bootstrapMode⟩⟩ permit
    cases permitted <;> (cases Library.ok_inj run; exact kept)
  | EndBootstrap =>
    obtain ⟨_, ended, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact end_bootstrap_kept laws ended

end UdpLayerTop
