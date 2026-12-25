import StackProofs.Top.Glue.PollIpPrepareIdleLeaves
import StackProofs.Top.Glue.PollNativeLowerIpFrame
import StackProofs.Top.Glue.PollNativeOwedPrepareQueue

/-! # IP waits for nothing

`IpNoWait ip`: Link put off no message of IP. `prepare` keeps this. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open StackEffect (StackIp)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {before after : StackIp R MB}

structure IpNoWait (ip : StackIp R MB) : Prop where
  retry : ip.retry = none
  deferred : ip.deferred_at = core.num.U64.MAX

/-- An ended slot leaves the wait. -/
theorem IpNoWait.end_slot {at_ : Usize} {now : U64} (run : Ip.end_slot (StackEffect.Tx.ipMem R MB) before at_ now = ok after) :
    IpKept IpNoWait before after := fun waits =>
  have ⟨_, _, deferred, retry, _⟩ := end_slot_keeps_frame_and_head (entries := Slice.from [] (by simp)) run
  ⟨retry.trans waits.retry, deferred.trans waits.deferred⟩

private theorem slots_no_wait {at_ : Usize} {clock : U64} (run : NativeOwedExpireSlots clock at_ before after) :
    IpKept IpNoWait before after := by
  induction run with
  | done => exact .refl _
  | live _ _ _ _ ih => exact ih
  | expired _ _ ended _ _ _ ih => exact (IpNoWait.end_slot ended).trans ih

theorem IpNoWait.prepare {now : U64} {offer : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (ran : (ipTakes R MB).LayerInst.prepare before now = ok (offer, after)) : IpKept IpNoWait before after := fun waits => by
  obtain ⟨clock, aged, settled, expired, _, _, _, _, _, scan, _, _, _, _, offered⟩ := native_owed_prepare_expiry_fields ran
  have waits : IpNoWait { before with host := settled } := ⟨waits.retry, waits.deferred⟩
  have waits : IpNoWait expired := by
    cases scan with
    | idle | waits => exact waits
    | expires _ _ _ _ slots => exact slots_no_wait slots waits
  exact ⟨(offered waits.retry waits.deferred).1, (offered waits.retry waits.deferred).2.1⟩

#print axioms IpNoWait.prepare

end StackGlue.Poll
