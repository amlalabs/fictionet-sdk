import IpLayer.Effect.Ip.Wrap
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.Ip.Emit
import IpLayer.Effect.Ip.Unblocked
import IpLayer.Lemmas.Expire
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Lemmas.Reassemble.UsedSlots
import IpLayer.Top.Rfc.NoticeAddress

/-! # The reassemblies in progress, over the calls of IP

Only an arrival, a release and the timer of `prepare` change them, and only an IPv4 fragment opens one for IPv4. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerMoves
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem arrive_slots4 (laws : MemLaws mem) {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ran : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) {i : Nat} (here : SlotOf mem ip'.reasm.slots i .V4) :
    SlotOf mem ip.reasm.slots i .V4 ∨ bringsFragment4 below :=
  (ip_arrive_moves laws ran).1.moves.slots.four here

theorem release_slots4 (laws : MemLaws mem) {why : Option (Option Refused)}
    (ran : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now why = ok ip') {i : Nat}
    (here : SlotOf mem ip'.reasm.slots i .V4) : SlotOf mem ip.reasm.slots i .V4 := by
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, freed, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact (((reasm_release_slots laws freed).move 0#u64 0#u64 0#u64).four here).resolve_right id

/-- `prepare` uses no slot that was free. -/
theorem prepare_fewer (laws : MemLaws mem) {out}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok out) :
    SlotsFewer mem ip.reasm out.2.reasm := by
  walk ran out
  refine answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun _ _ =>
    answers_bind fun _ _ => answers_bind fun _ _ => answers_bind fun expired expire => ?_
  have expires : SlotsFewer mem ip.reasm expired.reasm := by
    walk expire expired
    answer_steps
    all_goals first
      | exact .refl _
      | exact fun _ ran => (ip_expire_fewer laws ran :)
  answer_steps
  all_goals first
    | exact expires
    | (rename_i unblocked; rw [IpEffect.ip_unblocked_effect] at unblocked; cases Library.ok_inj unblocked; exact expires)

theorem prepare_slots4 (laws : MemLaws mem) {offer}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem ip now = ok (offer, ip')) :
    ip'.reasm.count = ip.reasm.count ∧ ∀ i, SlotOf mem ip'.reasm.slots i .V4 → SlotOf mem ip.reasm.slots i .V4 :=
  have fewer := prepare_fewer laws ran
  ⟨fewer.count, fun _ => fewer.four⟩

/-- The end of the reassemblies whose time is over opens none. -/
theorem expire_slots4 (laws : MemLaws mem) (ran : Ip.expire mem ip now = ok ip') :
    ip'.reasm.count = ip.reasm.count ∧ ∀ i, SlotOf mem ip'.reasm.slots i .V4 → SlotOf mem ip.reasm.slots i .V4 :=
  have fewer := ip_expire_fewer laws ran
  ⟨fewer.count, fun _ => fewer.four⟩

theorem expire_clock (laws : MemLaws mem) (ran : Ip.expire mem ip now = ok ip') : ip.host.now.val ≤ ip'.host.now.val :=
  (ip_expire_moves laws ran).host.clock

theorem refused_reasm {why} (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok ip') : ip'.reasm = ip.reasm := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
  answer_steps <;> rfl

theorem want_reasm {request} (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want mem ip now request = ok ip') :
    ip'.reasm = ip.reasm := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
  answer_steps <;> rfl

theorem deferred_for_reasm {retry}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.deferred_for mem ip now retry = ok ip') :
    ip'.reasm = ip.reasm := by
  obtain ⟨_, _, deferred, -, rfl⟩ := IpEffect.ip_deferred_for_effect ran
  obtain ⟨_, same, -⟩ := IpEffect.ip_deferred_effect mem ip now
  cases Library.ok_inj (same.symm.trans deferred)
  rfl

theorem wrap_reasm {send out out'}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now send out = ok (ip', out')) :
    ip'.reasm = ip.reasm := by
  obtain ⟨_, _, _, _, _, _, -, -, rfl⟩ := IpEffect.wrap_writes ran
  rfl

theorem emit_reasm {out out'} (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem ip now out = ok (ip', out')) :
    ip'.reasm = ip.reasm := by
  obtain ⟨_, _, _, _, _, -, rfl⟩ := IpEffect.emit_writes ran
  rfl

theorem unsent_reasm {why} (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    ip'.reasm = ip.reasm := by
  obtain ⟨_, _, rfl⟩ := IpEffect.unsent_writes ran
  rfl

#print axioms arrive_slots4
#print axioms prepare_fewer

end IpLayerTop
