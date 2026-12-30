import IpLayer.Lemmas.V6.Reasm.V6TimedOut
import IpLayer.Top.Join.V6TimedOutOwes
import IpLayer.Top.PutOff
import IpLayer.Top.LaterClock
import StackProofs.Top.Glue.PollNativeOwedPrepareQueue

/-! # The messages IP owes while a poll writes

`IpOwesFirst rest ip`: `ip` owes the messages `rest`, none of them IPv6, and behind them only IPv6 ones, and it
waits for nothing. An IPv6 reassembly that ends may put a message behind; no IPv4 one is held, so no other message
comes. `prepare` keeps this, and offers the first message there is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop FictionetSpec.Ip
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {rest : List StackBoundary.Frame} {before after : StackIp im}

/-- Every reassembly that is held is of IPv6. -/
def GathersSix (ip : StackIp im) : Prop :=
  ∀ i < ip.reasm.count.val, ¬ IpLayerMoves.SlotOf (ipMem im) ip.reasm.slots i .V4

/-- That no slot came into use keeps this. -/
theorem GathersSix.fewer (six : GathersSix before) (count : after.reasm.count = before.reasm.count)
    (four : ∀ i, IpLayerMoves.SlotOf (ipMem im) after.reasm.slots i .V4 → IpLayerMoves.SlotOf (ipMem im) before.reasm.slots i .V4) :
    GathersSix after := fun i inside here => six i (count ▸ inside) (four i here)

structure IpOwesFirst (rest : List StackBoundary.Frame) (ip : StackIp im) : Prop where
  owes : OwesThenSix (ipMem im) ip.host.icmp rest
  gathers : GathersSix ip
  waits : NoWait ip
  clock : ip.host.now.val < U64.max
  payload : ip.host.payload_max.1.val ≤ 65515 ∧ ip.host.payload_max.2.val ≤ 65535
  carries : Carries6 (ipMem im) ip.host

/-- IP told that it may send owes the same and still waits for nothing. -/
theorem IpOwesFirst.unblocked (owes : IpOwesFirst rest before)
    (ran : (ipTakes im).LayerInst.unblocked before = ok after) : IpOwesFirst rest after := by
  have waits := unblocked_no_wait (mem := ipMem im) ran
  rw [unblocked_shape (mem := ipMem im) ran] at waits ⊢
  exact ⟨owes.owes, owes.gathers, waits, owes.clock, owes.payload, owes.carries⟩

/-- An ended slot puts at most an IPv6 message behind. -/
private theorem end_slot_first {at_ : Usize} {now : U64} (inside : at_ < before.reasm.count)
    (run : Ip.end_slot (ipMem im) before at_ now = ok after)
    (first : IpOwesFirst rest before)
    (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) : IpOwesFirst rest after := by
  obtain ⟨call, moved, slot, time, pick, read, writer, freed, same⟩ := native_ip_end_slot_writer run
  have slots := IpLayerMoves.reasm_free_slots StackDriven.ipMem_laws freed
  have gathers : GathersSix after := first.gathers.fewer slots.2 fun i ⟨slot, at_, busy, version⟩ =>
    have ⟨old, was, life, live⟩ := slots.1 i slot at_
    ⟨old, was, live busy, life.key ▸ version⟩
  have waits : NoWait after := by rw [same]; exact first.waits
  have clock : moved.val < U64.max := by
    have := first.clock
    rw [Machines.call_time_eq] at time
    cases Library.ok_inj time
    rw [IpLayerHost.later_clock_val pick, Machines.callNow_val]; omega
  cases writer with
  | none _ host => refine ⟨?_, gathers, waits, ?_, ?_, ?_⟩ <;> rw [host]; exacts [first.owes, clock, first.payload, first.carries]
  | v4 gathering _ family _ =>
    obtain ⟨_, slots, read⟩ := Library.bind_ok_inv read
    exact (first.gathers at_.val inside ⟨slot, IpLayerMoves.slot_read slots read, by rw [gathering]; nofun, family⟩).elim
  | v6 _ _ _ ran =>
    have left := v6_timed_out_owes StackDriven.ipMem_laws (host := { before.host with now := moved })
      (first.carries.kept rfl) first.owes four first.payload.2 ran
    have reached : (Machines.callNow call).val ≤ moved.val := by
      rw [Machines.callNow_val, IpLayerHost.later_clock_val pick]
      exact (Nat.min_le_left _ _).trans (Nat.le_max_right _ _)
    have kept := IpLayerMoves.v6_timed_out_owed (ipMem im) { before.host with now := moved } before.reasm at_
      reached
    rw [ran, bind_ok, ok.injEq] at kept
    refine ⟨left, gathers, waits, ?_, ?_, ?_⟩ <;> rw [kept]
    exacts [clock, first.payload, first.carries.kept rfl]

/-- The end of the reassemblies whose time is over keeps this. -/
theorem IpOwesFirst.expire {now : U64} (first : IpOwesFirst rest before) (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6)
    (ran : Ip.expire (ipMem im) before now = ok after) : IpOwesFirst rest after :=
  have ⟨_, _, slots⟩ := native_ip_expire_slots ran
  slots.keeps (fun inside ran first => end_slot_first inside ran first four) first

/-- IP's `prepare` keeps this, and offers the first message there is. -/
theorem IpOwesFirst.prepare {now : U64} {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) (first : IpOwesFirst rest before)
    (ran : (ipTakes im).LayerInst.prepare before now = ok (offer, after)) :
    IpOwesFirst rest after ∧ icmp.Icmp.front (ipMem im) after.host.icmp = ok offer := by
  obtain ⟨clock, aged, settled, expired, front, _, frame, settle, _, scan, read, _, _, _, offered⟩ :=
    native_owed_prepare_expiry_fields ran
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨gone, left, went, owes, frame'⟩ :=
    native_prepare_settle_queue (by rw [frame.payload]; exact first.payload.2) (frame.ring ▸ owes) settle
  have settled_ : IpOwesFirst rest { before with host := settled } := by
    refine ⟨.after_drop went four six owes, first.gathers, first.waits, frame'.clock (frame.clock first.clock), ?_,
      first.carries.kept (frame'.sizes.trans frame.sizes)⟩
    change settled.payload_max.1.val ≤ _ ∧ settled.payload_max.2.val ≤ _
    rw [frame'.payload]; exact frame.payload ▸ first.payload
  have expired_ : IpOwesFirst rest expired := by
    cases scan with
    | idle | waits => exact settled_
    | expires _ _ _ _ slots => exact slots.keeps (fun inside ran first => end_slot_first inside ran first four) settled_
  obtain ⟨rfl, rfl⟩ := (offered expired_.waits.1 expired_.waits.2).2.2 expired_.clock
  exact ⟨expired_, read⟩

end StackGlue.Poll
