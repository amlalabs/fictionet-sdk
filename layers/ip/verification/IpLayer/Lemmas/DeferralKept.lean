import IpLayer.Lemmas.Arrive.IpMoves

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

theorem set_reassembly_timeout_ms_deferral {ms : U64} {answer}
    (ran : Ip.set_reassembly_timeout_ms mem ip ms = ok answer) : DeferralKept ip answer.2 := by
  walk ran answer
  unfold Ip.set_reassembly_timeout_ms
  same_deferral

theorem set_acquiring4_deferral {acquiring : Bool}
    (ran : Ip.set_acquiring4 mem ip acquiring = ok ip') : DeferralKept ip ip' := by
  walk ran ip'
  unfold Ip.set_acquiring4
  same_deferral

end IpLayerMoves
