import IpLayer.Top.Join.V6TimedOutOwes
import IpLayer.Top.PutOff
import Ipv6Walk
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves
import StackProofs.Top.Glue.PollNativeOwedPrepareQueue

/-! # The messages IP owes while a poll writes

`IpOwesFirst rest ip`: `ip` owes the messages `rest`, none of them IPv6, and behind them only IPv6 ones, and it
waits for nothing. An IPv6 reassembly that ends may put a message behind; no IPv4 one is held, so no other message
comes. `prepare` keeps this, and offers the first message there is. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open IpLayerQueue IpLayerTop FictionetSpec.Ip
open StackEffect (StackIp)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {rest : List StackBoundary.Frame} {before after : StackIp R MB}

/-- Every reassembly that is held is of IPv6. -/
def GathersSix (ip : StackIp R MB) : Prop :=
  ∀ (j : Nat) (here : j < ip.reasm.slots.val.length), j < ip.reasm.count.val →
    ip.reasm.slots.val[j].phase = .Gathering → ip.reasm.slots.val[j].key.version = .V6

structure IpOwesFirst (rest : List StackBoundary.Frame) (ip : StackIp R MB) : Prop where
  owes : OwesThenSix (ipMem R MB) ip.host.icmp rest
  gathers : GathersSix ip
  waits : NoWait ip
  clock : ip.host.now.val < U64.max
  payload : ip.host.payload_max.1.val ≤ 65515 ∧ ip.host.payload_max.2.val ≤ 65535

/-- IP told that it may send owes the same and still waits for nothing. -/
theorem IpOwesFirst.unblocked (owes : IpOwesFirst rest before)
    (ran : (ipTakes R MB).LayerInst.unblocked before = ok after) : IpOwesFirst rest after := by
  have waits := unblocked_no_wait (mem := ipMem R MB) ran
  rw [unblocked_shape (mem := ipMem R MB) ran] at waits ⊢
  exact ⟨owes.owes, owes.gathers, waits, owes.clock, owes.payload⟩

/-- A message settled away was an IPv6 one. -/
private theorem NativeOwedTooBig.six {entries : Slice Pmtu6} {link : U32} {now expiry : U64}
    {packet : StackBoundary.Frame} (big : NativeOwedTooBig entries link now expiry packet) :
    byteAt packet.bytes 0 / 16 = 6 := by
  obtain ⟨first, _, _, _, bytes, read, -⟩ := big
  obtain ⟨_, run, header⟩ := Library.ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C first)
  cases Library.ok_inj (read.symm.trans run)
  exact bytes ▸ header.2.1

private theorem drop_six {q : icmp.Icmp _ _ _ _ _ _ _ _ _ _ _} {more : List StackBoundary.Frame} {n : Nat}
    (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) (six : ∀ f ∈ more, byteAt f.bytes 0 / 16 = 6)
    (gone : ∀ f ∈ (rest ++ more).take n, byteAt f.bytes 0 / 16 = 6)
    (owes : Owes (ipMem R MB) q ((rest ++ more).drop n)) : OwesThenSix (ipMem R MB) q rest := by
  cases rest with
  | nil => exact ⟨_, owes, fun f here => six f (List.mem_of_mem_drop here)⟩
  | cons f tail =>
    cases n with
    | zero => exact ⟨more, owes, six⟩
    | succ => exact absurd (gone f (List.mem_cons_self ..)) (four f (List.mem_cons_self ..))

/-- An ended slot puts at most an IPv6 message behind. -/
private theorem end_slot_first {at_ : Usize} {now : U64} (within : at_ < before.reasm.count)
    (run : Ip.end_slot (ipMem R MB) before at_ now = ok after) (first : IpOwesFirst rest before) :
    IpOwesFirst rest after := by
  obtain ⟨frame, clock, deferred, retry, count, four, slots, -⟩ :=
    end_slot_keeps_frame_and_head (entries := Slice.from [] (by simp)) run
  obtain ⟨more, owes, six⟩ := first.owes
  refine ⟨?_, fun j here less phase => ?_, ⟨retry.trans first.waits.1, deferred.trans first.waits.2⟩, ?_, ?_⟩
  · obtain ⟨_, moved, slot, _, _, read, writer, -⟩ := native_ip_end_slot_writer run
    cases writer with
    | none _ host => rw [host]; exact first.owes
    | v4 gathering _ family _ =>
      obtain ⟨_, slots, read⟩ := Library.bind_ok_inv read
      cases Library.ok_inj slots
      have here : at_.val < before.reasm.slots.val.length := by simpa using four
      obtain ⟨_, same, value⟩ := Library.ok_of_spec (Slice.index_usize_spec before.reasm.slots.to_slice at_
        (by simpa [Array.to_slice, Slice.length] using four))
      cases Library.ok_inj (read.symm.trans same)
      subst value
      simp only [Array.to_slice, Slice.from_val] at gathering family
      rw [first.gathers at_.val here within gathering] at family
      cases family
    | v6 _ _ _ ran =>
      obtain ⟨later, owes, six'⟩ := v6_timed_out_owes StackDriven.ipMem_laws (host := { before.host with now := moved })
        owes (ring_count_fits owes) ran
      exact ⟨more ++ later, by rwa [← List.append_assoc], fun f here => (List.mem_append.mp here).elim (six f) (six' f)⟩
  · have less' : j < 4 := by simpa using here
    by_cases same : j = at_.val
    · rw [(slots j less').1 same] at phase; cases phase
    · have kept := (slots j less').2 same
      rw [kept] at phase ⊢
      exact first.gathers j (by simpa using less') (count ▸ less) phase
  · have := first.clock
    rw [clock, Machines.callNow_val]; omega
  · rw [frame.payload_max]; exact first.payload

private theorem slots_first {at_ : Usize} {clock : U64} (run : NativeOwedExpireSlots clock at_ before after)
    (first : IpOwesFirst rest before) : IpOwesFirst rest after := by
  induction run with
  | done => exact first
  | live _ _ _ _ ih => exact ih first
  | expired within _ ended _ _ _ ih => exact ih (end_slot_first within ended first)

/-- IP's `prepare` keeps this, and offers the first message there is. -/
theorem IpOwesFirst.prepare {now : U64} {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (four : ∀ f ∈ rest, byteAt f.bytes 0 / 16 ≠ 6) (first : IpOwesFirst rest before)
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after)) :
    IpOwesFirst rest after ∧ icmp.Icmp.front (ipMem R MB) after.host.icmp = ok offer := by
  obtain ⟨clock, aged, settled, expired, front, _, frame, settle, _, scan, read, _, _, _, offered⟩ :=
    native_owed_prepare_expiry_fields ran
  obtain ⟨more, owes, six⟩ := first.owes
  obtain ⟨n, gone, owes, frame'⟩ := native_prepare_settle_queue (frame.ring ▸ owes) settle
  have settled_ : IpOwesFirst rest { before with host := settled } := by
    refine ⟨drop_six four six (fun f here => ?_) owes, first.gathers, first.waits,
      frame'.clock (frame.clock first.clock), ?_⟩
    · cases gone with
      | empty => cases here
      | checked _ _ _ _ _ removed => exact (removed f here).six
    · change settled.payload_max.1.val ≤ _ ∧ settled.payload_max.2.val ≤ _
      rw [frame'.payload]; exact frame.payload ▸ first.payload
  have expired_ : IpOwesFirst rest expired := by
    cases scan with
    | idle | waits => exact settled_
    | expires _ _ _ _ slots => exact slots_first slots settled_
  obtain ⟨rfl, rfl⟩ := (offered expired_.waits.1 expired_.waits.2).2.2 expired_.clock
  exact ⟨expired_, read⟩

end StackGlue.Poll
