import UdpLayer.Effect.Call
import UdpLayer.Lemmas.Send
import UdpLayer.Lemmas.Sim.SendBoot

/-! # A send is one event

`send_step`: every send call is one event of `rfc/udp` for the request (`SendStep`). IP options, a datagram that is too
long, a source the host may not use and queues with no room are refused, and a send that is accepted is taken into the
queue of one socket. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop UdpQueue
open fictionet_interface_datagrams_with_ports (SendRequest)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem options_empty (req : SendRequest (Slice U8)) :
    ∃ empty, core.slice.Slice.is_empty req.options = ok empty ∧ (empty = true ↔ (sendOf req).options = []) := by
  obtain ⟨empty, run, is⟩ := ok_of_spec (core.slice.Slice.is_empty_spec req.options)
  exact ⟨empty, run, by simpa [sendOf, List.length_eq_zero_iff] using is⟩

/-- `fits_family` tells whether the datagram fits as `rfc/udp` has it. -/
private theorem fits_iff {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) {req : SendRequest (Slice U8)} (no_options : (sendOf req).options = []) :
    ∃ fits, fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok fits ∧
      (fits = true ↔ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req)) := by
  cases there : req.destination <;>
  exact UdpLayerSend.fits_family_rfc _ _ _ _ _ _ (by simp [sendOf, there, toAddress, Udp.Host.Address.isV4])
    (by simp [sendOf]) no_options rfl (by simp only [sendOf]; scalar_tac) (by simp only [sendOf]; scalar_tac) rfl
    (by simp [sendFactsOf, sendOf, there, toAddress, Udp.Host.Address.isV4, sim.config.size4_max, sim.config.size6_max])

/-- An ordinary send: its source is chosen and checked, and the first queue with room takes it. -/
private theorem send_ordinary {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c) {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) (req : SendRequest (Slice U8)) (out : Slice U8)
    (takes : UdpEffect.SendFitsLayer s req) (no_options : (sendOf req).options = [])
    (fits : Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req))
    (asks : Udp.acquiring_of mem s req.source req.src_port req.destination = ok none)
    (ordinary : ∀ a, req.source = some a → bootSendOf .Acquiring a req.destination = true →
      q.host.bootstrap.any (fun p => p.port == req.src_port.val) = false) :
    ∃ x s', Returns (Udp.send mem s req) (x, s') (SendStep mem facts c s q ups n g req out (some x) s') := by
  obtain ⟨answer, choice, chosen⟩ := choose_source_spec mem cfg sim.config.source4 sim.config.source6
    sim.config.addresses req q.host (!q.sending.isEmpty || q.sockets.places == 0)
    (q.sockets.sendBuffer q.host.bootstrap (sendOf req)) fun a asked => by
      by_contra initializes
      simp only [Udp.Host.InitializationSend, Bool.not_eq_false, Bool.and_eq_true] at initializes
      obtain ⟨⟨⟨holds, v4⟩, zero⟩, broadcast⟩ := initializes
      exact Bool.false_ne_true ((ordinary a asked (bootSendOf_of v4 zero broadcast)).symm.trans holds)
  cases answer with
  | Err why =>
    exact ⟨_, s, (UdpEffect.send_effect mem s _ req _).2 (.no_source takes asks choice),
      .refused rules chosen (fun _ => rfl) sim⟩
  | Ok source =>
    obtain ⟨names, accepted, resolves⟩ := chosen
    obtain ⟨addrs, is⟩ := src_facts accepted resolves
    let check := UdpEffect.checkOf c.s4 c.s6 c.addrs source
    obtain ⟨after, queued, run⟩ := queue_anywhere_loop_spec mem metas payloads laws req.destination source req.dst_port
      (UdpEffect.sendEntry req check) req.data n n.val 0#usize s.rows (by simp) (by simp) sim.count
      fun i sock _ inside read => by
        obtain ⟨es, met, pay, tx⟩ := (view.1 i sock inside read).tx
        exact ⟨es, met, pay, tx.view⟩
    have sent := (UdpEffect.send_effect mem s _ req _).2 (.ordinary takes asks choice
      (by rw [sim.config.source4, sim.config.source6]; exact UdpEffect.check_eq sim.config.addresses _ _ _)
      (UdpEffect.queue_anywhere_of_loop mem sim.count run.loop))
    cases queued
    · obtain ⟨same_, full⟩ := run.queued
      exact ⟨_, _, sent, .refused rules
        (sim.none_takes laws view ordinary fun i sock inside read => full i sock (by simp) inside read) same_
        (sim.same_rows run.row_count same_)⟩
    · obtain ⟨j, sock, tx, at_⟩ := run.queued
      exact ⟨_, _, sent, .taken rules metas payloads laws sim view at_ run.row_count no_options fits names is.same_ip
        (.inl ⟨is.host, is.not_group, is.not_zero⟩) (fun m here there => .inl
          { specified := fun is => check_not_unspecified c.s4 c.s6 c.addrs source is
            not_revoked := fun is => check_not_revoked c.s4 c.s6 c.addrs source is
            resolved := here ▸ resolves
            held := by
              rw [here, there]
              exact accepted.imp_right fun other =>
                ⟨other, (check_held_of_other c.s4 c.s6 c.addrs source req.destination other).1⟩ }) false⟩

/-- **A send is one event of `rfc/udp`**, whatever it asks. -/
theorem send_step {facts : Udp.Host.Facts} {c : Cfg} (rules : LayerFactsOf c facts)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (cfg : CfgOk c) {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken} (view : RowsWithSends mem c s q ups n g) (req : SendRequest (Slice U8))
    (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.Send req) out) (x, s', out) (SendStep mem facts c s q ups n g req out x s') := by
  suffices step : ∃ x s', Returns (Udp.send mem s req) (x, s') (SendStep mem facts c s q ups n g req out (some x) s') by
    obtain ⟨x, s', step⟩ := step
    exact ⟨some x, s', UdpEffect.call_send now out step.returns, step.after⟩
  have refused {told} (run : UdpEffect.SendRun mem s req (.Sent (.Refused told)) s)
      (allowed : Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) (udpSendRefusalOf told)) :
      ∃ x s', Returns (Udp.send mem s req) (x, s') (SendStep mem facts c s q ups n g req out (some x) s') :=
    ⟨_, s, (UdpEffect.send_effect mem s _ req _).2 run, .refused rules allowed (fun _ => rfl) sim⟩
  obtain ⟨empty, asked, none_⟩ := options_empty req
  cases empty
  · exact refused (.options asked) ⟨0, rfl, List.length_pos_iff.mpr fun is => Bool.false_ne_true (none_.mpr is)⟩
  have no_options := none_.mp rfl
  obtain ⟨passes, run, iff⟩ := fits_iff mem sim no_options
  cases passes
  · exact refused (.too_big asked run) fun fits => Bool.false_ne_true (iff.mpr fits)
  obtain ⟨holder, asks, none_, some_⟩ := acquiring_of_spec laws sim req.source req.src_port req.destination
  cases holder with
  | some j =>
    obtain ⟨a, sock, holds⟩ := some_ j rfl
    exact send_boot_step mem rules metas payloads laws sim view req out ⟨asked, run⟩ no_options (iff.mp rfl) asks holds
  | none =>
    exact send_ordinary mem rules metas payloads laws cfg sim view req out ⟨asked, run⟩ no_options (iff.mp rfl) asks
      (none_ rfl)

end UdpLayerSim
