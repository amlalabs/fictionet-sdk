import IpLayer.Lemmas.Arrive.ClockMoves
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Queue.Pop

/-! # The frame that was sent or refused is owed no more -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves IpLayerQueue FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {frames : List StackBoundary.Frame}

/-- `emit` takes the first frame owed. -/
theorem emit_owes {out out' : Slice U8} (laws : MemLaws mem) (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    Owes mem ip'.host.icmp frames.tail ∧ ClockMoves now ip.host ip'.host := by
  obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
  iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, pop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have clock := (host_tick_moves tick).1.clocked
  cases Library.ok_inj ((IpLayerHost.host_tick_spec mem ip.host now).symm.trans tick)
  refine ⟨?_, clock.trans (.same rfl rfl rfl)⟩
  cases frames with
  | cons => exact pop_into_ran laws owes pop
  | nil =>
    rw [icmp.Icmp.pop_into, ite_eq_left (UScalar.eq_of_val_eq (owes.nil_iff.mp rfl))] at pop
    cases Library.ok_inj pop
    exact owes

/-- `unsent` gives up the first frame owed, and the rest of its datagram with it. -/
theorem unsent_owes {why : fictionet_interface_datagrams.SendRefusal} (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    Owes mem ip'.host.icmp (frames.tail.dropWhile laterFragment) ∧ ClockMoves now ip.host ip'.host := by
  obtain ⟨_, pop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine ⟨?_, .same rfl rfl rfl⟩
  cases frames with
  | cons =>
    obtain ⟨_, popped⟩ := pop_spec _ _ _ _ owes
    exact Library.ok_inj (popped.run.symm.trans pop) ▸ popped.owes
  | nil =>
    rw [icmp.Icmp.pop, ite_eq_right (by simp [owes.nil_iff.mp rfl])] at pop
    exact Library.ok_inj pop ▸ owes

#print axioms emit_owes
#print axioms unsent_owes

end IpLayerTop
