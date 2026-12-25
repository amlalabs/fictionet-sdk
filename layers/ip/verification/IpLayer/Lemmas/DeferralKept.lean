import IpLayer.Effect.Configured
import IpLayer.Lemmas.Expire

/-! # Calls that change only IP's host or its reassembly table keep the deferral -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- A call on the host alone, as joining or leaving a group. -/
theorem host_deferral (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    DeferralKept ip { ip with host } := .inl ⟨rfl, rfl⟩

/-- Walks the call's body: every answer is IP with another host or another reassembly table. -/
local macro "same_deferral" : tactic => `(tactic| (answer_steps; all_goals exact .inl ⟨rfl, rfl⟩))

/-- `prepare` keeps the deferral or clears it, and what it offers is the first message IP owes. -/
theorem prepare_deferral (laws : IpLayerWire.MemLaws mem) {offered}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem ip now = ok (offered, ip')) :
    DeferralKept ip ip' ∧ ∀ unit, offered = some unit → icmp.Icmp.front mem ip'.host.icmp = ok (some unit) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at ran
  iterate 7 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨ended, expire, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, front, ran⟩ := Library.bind_ok_inv ran
  have kept : DeferralKept ip ended := by
    split at expire
    · iterate 2 obtain ⟨_, _, expire⟩ := Library.bind_ok_inv expire
      split at expire
      · exact (host_deferral _).trans (ip_expire_moves laws expire).deferral
      · cases Library.ok_inj expire; exact host_deferral _
    · cases Library.ok_inj expire; exact host_deferral _
  refine ((?_ : ∀ r, _ = ok r → DeferralKept ended r.2 ∧ ∀ unit, r.1 = some unit →
    icmp.Icmp.front mem r.2.host.icmp = ok (some unit)) _ ran).imp_left kept.trans
  answer_steps
  all_goals first
    | exact ⟨.inl ⟨rfl, rfl⟩, fun _ same => same ▸ front⟩
    | exact ⟨.inl ⟨rfl, rfl⟩, fun _ none_ => (Option.some_ne_none _ none_.symm).elim⟩
    | (rename_i cleared
       rw [IpEffect.ip_unblocked_effect] at cleared
       cases Library.ok_inj cleared
       exact ⟨.inr ⟨rfl, rfl⟩, fun _ same => same ▸ front⟩)

theorem emit_deferral {out : Slice U8} {answer}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit mem ip now out = ok answer) :
    DeferralKept ip answer.1 := by
  walk ran answer
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.emit
  same_deferral

theorem unsent_deferral {why : fictionet_interface_datagrams.SendRefusal}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem ip now why = ok ip') :
    DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
  same_deferral

theorem want_deferral {request : fictionet_interface_datagrams.IpSend U32 Unit}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want mem ip now request = ok ip') :
    DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
  same_deferral

theorem take_failed_v6_deferral {failure}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6 mem ip = ok (failure, ip')) :
    DeferralKept ip ip' := by
  rw [IpEffect.ip_take_failed_v6_effect] at ran
  cases Library.ok_inj ran
  exact .inl ⟨rfl, rfl⟩

theorem wrap_deferral {request : fictionet_interface_datagrams.IpSend U32 Unit} {out : Slice U8} {answer}
    (ran : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now request out = ok answer) :
    DeferralKept ip answer.1 := by
  walk ran answer
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  same_deferral

theorem refused_deferral {why}
    (ran : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
      mem ip now why = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.refused
  same_deferral

theorem release_deferral {refused : Option (Option Refused)}
    (ran : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem ip now refused = ok ip') :
    DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  same_deferral

theorem path_too_big_deferral {told : fictionet_interface_datagrams.TooBig}
    (ran : Ip.path_too_big mem ip now told = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.path_too_big
  same_deferral

theorem set_any_ip_deferral {any_ip : Bool}
    (ran : Ip.set_any_ip mem ip now any_ip = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.set_any_ip
  same_deferral

theorem set_acquiring4_deferral {acquiring : Bool}
    (ran : Ip.set_acquiring4 mem ip acquiring = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.set_acquiring4
  same_deferral

theorem configured_deferral (ran : Ip.configured mem ip = ok ip') : DeferralKept ip ip' := by
  obtain ⟨_, ran⟩ := IpEffect.configured_to_run mem ip ip' ran
  rw [ran.outEq]
  exact .inr ⟨rfl, rfl⟩

theorem set_gateway4_deferral {gateway4 : U32} {learned : Option Redirect4}
    (ran : Ip.set_gateway4 mem ip now gateway4 learned = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.set_gateway4
  same_deferral

theorem configure6_deferral {addresses : Slice Cidr6} {gateway6 : U128}
    (ran : Ip.configure6 mem ip now addresses gateway6 = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.configure6 Ip.apply6
  same_deferral

end IpLayerMoves
