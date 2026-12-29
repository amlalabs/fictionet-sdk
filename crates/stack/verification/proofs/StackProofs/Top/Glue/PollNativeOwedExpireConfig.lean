import StackProofs.Top.Glue.PollNativeOwedExpireSlots
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Join.OwedSameLimit4

/-! Native timeout writers and the complete IP host configuration. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open IpLayerTop (withOwedSameLimit4)

set_option autoImplicit false

namespace StackGlue.Poll

section TimeoutWriters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {before after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {reassembly : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
variable {at_ : Usize} {now : U64}

private theorem timeout_writer_config
    {write : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : write = Std.bind write (fun h => ok (withOwedSameLimit4 { before with now := h.now } h)))
    (run : write = ok after) : after.config = before.config := by
  rw [run, Std.bind_ok] at frame
  have written : after = withOwedSameLimit4 { before with now := after.now } after := Library.ok_inj frame
  exact (congrArg Host.config written).trans rfl

theorem native_v4_timed_out_keeps_config
    (run : v4.timed_out mem before reassembly at_ now = ok after) :
    after.config = before.config :=
  timeout_writer_config (IpLayerMoves.v4_timed_out_owed mem before reassembly at_) run

theorem native_v6_timed_out_keeps_config
    (run : v6.timed_out mem before reassembly at_ now = ok after) :
    after.config = before.config := by
  apply timeout_writer_config _ run
  unfold v6.timed_out
  frame_steps closing (IpLayerTop.v6_report_same_limit4 _ _ _ _ _ _)

end TimeoutWriters

variable {im : IpMemory}

private theorem NativeOwedEndSlot.keeps_config {before after : StackIp im} {at_ : Usize} {now : U64}
    (receipt : NativeOwedEndSlot before after at_ now) : after.host.config = before.host.config := by
  obtain ⟨clock, moved, _, _, _, _, writer, _, _⟩ := receipt
  cases writer with
  | none _ sameHost => rw [sameHost]
  | v4 _ _ _ run =>
    have kept := native_v4_timed_out_keeps_config (mem := ipMem im)
      (before := { before.host with now := moved }) (after := after.host) run
    exact kept
  | v6 _ _ _ run =>
    have kept := native_v6_timed_out_keeps_config (mem := ipMem im)
      (before := { before.host with now := moved }) (after := after.host) run
    exact kept

theorem NativeOwedExpireSlots.keeps_config {before after : StackIp im} {at_ : Usize} {clock : U64}
    (scan : NativeOwedExpireSlots clock at_ before after) : after.host.config = before.host.config := by
  induction scan with
  | done => rfl
  | live _ _ _ _ ih => exact ih
  | expired _ _ _ writer _ _ ih => exact ih.trans writer.keeps_config

/-- Expiring reassembly changes neither family's settings, even when a slot
queues an ICMP timeout message. -/
theorem native_ip_expire_keeps_config {before after : StackIp im} {now : U64}
    (run : Ip.expire (ipMem im) before now = ok after) : after.host.config = before.host.config := by
  obtain ⟨_, _, scan⟩ := native_ip_expire_slots run
  exact scan.keeps_config

#print axioms native_v4_timed_out_keeps_config
#print axioms native_v6_timed_out_keeps_config
#print axioms NativeOwedExpireSlots.keeps_config
#print axioms native_ip_expire_keeps_config

end StackGlue.Poll
