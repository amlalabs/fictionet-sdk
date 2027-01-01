import IpLayer.Effect.Ip.Emit
import IpLayer.Lemmas.Arrive.ClockMoves
import IpLayer.Lemmas.Queue.Pop

/-! # The packet that was sent or refused is owed no more

With no report of a group due it is the first frame owed. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves IpLayerQueue FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {frames : List StackBoundary.Frame}

/-- `emit` leaves the routes and the wake, and brings the clock to its time at most. -/
theorem emit_clock {out out' : Slice U8}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    ClockMoves now ip.host ip'.host := by
  obtain ⟨_, _, _, _, _, tick, rfl⟩ := IpEffect.emit_writes ran
  exact (host_tick_moves tick).1.clocked.trans (.same rfl rfl rfl)

/-- `unsent` leaves the routes, the wake and the clock. -/
theorem unsent_clock {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    ClockMoves now ip.host ip'.host := by
  obtain ⟨_, _, rfl⟩ := IpEffect.unsent_writes ran
  exact .same rfl rfl rfl

/-- `emit` writes the first frame owed, and takes it. -/
theorem emit_owes {out out' : Slice U8} (laws : MemLaws mem) (quiet : ip.host.reports.len = 0#usize)
    (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    (∀ f ∈ frames.head?, out.length = f.bytes.length → wire out'.val = f.bytes) ∧ ip'.host.reports.len = 0#usize ∧
      Owes mem ip'.host.icmp frames.tail := by
  obtain ⟨⟨_, _⟩, tick, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ((IpLayerHost.host_tick_spec mem ip.host now).symm.trans tick)
  simp only [Std.uncurry_apply_pair, IpEffect.first_none quiet, bind_ok] at ran
  iterate 2 obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨_, _⟩, pop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine ⟨?_, quiet, ?_⟩
  · rintro f first size
    cases frames with
    | nil => cases first
    | cons =>
      cases first
      obtain ⟨_, _, post⟩ := pop_into_spec mem laws _ _ _ out owes size
      exact (Library.ok_pair_inj (pop.symm.trans post.run)).2 ▸ post.out_wire
  · cases frames with
    | cons => exact pop_into_ran laws owes pop
    | nil =>
      rw [icmp.Icmp.pop_into, ite_eq_left (UScalar.eq_of_val_eq (owes.nil_iff.mp rfl))] at pop
      cases Library.ok_inj pop
      exact owes

/-- `unsent` gives up the first frame owed, and the rest of its datagram with it. -/
theorem unsent_owes {why : fictionet_interface_datagrams.SendRefusal} (quiet : ip.host.reports.len = 0#usize)
    (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    ip'.host.reports.len = 0#usize ∧ Owes mem ip'.host.icmp (frames.tail.dropWhile laterFragment) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent at ran
  rw [ite_eq_right (by simp [quiet])] at ran
  obtain ⟨_, pop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  refine ⟨quiet, ?_⟩
  cases frames with
  | cons =>
    obtain ⟨_, popped⟩ := pop_spec _ _ _ _ owes
    exact Library.ok_inj (popped.run.symm.trans pop) ▸ popped.owes
  | nil =>
    rw [icmp.Icmp.pop, ite_eq_right (by simp [owes.nil_iff.mp rfl])] at pop
    exact Library.ok_inj pop ▸ owes

/-- After `emit` IP owes the last ones of its messages, all of them when the frame was a report. -/
theorem emit_fewer {out out' : Slice U8} (laws : MemLaws mem) (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    ∃ left, left <:+ frames ∧ Owes mem ip'.host.icmp left := by
  obtain ⟨-, -, held⟩ | ⟨none_, -⟩ := IpEffect.emit_gone ran
  · exact ⟨_, List.suffix_rfl, held ▸ owes⟩
  · exact ⟨_, List.tail_suffix _, (emit_owes laws none_ owes ran).2.2⟩

/-- So it does after `unsent`. -/
theorem unsent_fewer {why : fictionet_interface_datagrams.SendRefusal} (owes : Owes mem ip.host.icmp frames)
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    ∃ left, left <:+ frames ∧ Owes mem ip'.host.icmp left := by
  obtain ⟨-, -, held⟩ | ⟨none_, -⟩ := IpEffect.unsent_gone ran
  · exact ⟨_, List.suffix_rfl, held ▸ owes⟩
  · exact ⟨_, (List.dropWhile_suffix _).trans (List.tail_suffix _), (unsent_owes none_ owes ran).2⟩

#print axioms emit_clock
#print axioms unsent_clock
#print axioms emit_owes
#print axioms unsent_owes
#print axioms emit_fewer
#print axioms unsent_fewer

end IpLayerTop
