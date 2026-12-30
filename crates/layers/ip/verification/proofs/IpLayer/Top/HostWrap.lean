import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal_wrap
import Library

/-! # `Ip::wrap` is `Host::wrap` of its host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- **A wrap of IP is the wrap of its host**, and leaves the rest of IP. -/
theorem wrap_iff {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8} :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now send out = ok (after, out') ↔
      ∃ host, after = { ip with host } ∧ Host.wrap mem ip.host now send out = ok (host, out') := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
  constructor
  · intro run
    obtain ⟨⟨host, _⟩, wrote, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨host, rfl, wrote⟩
  · rintro ⟨host, rfl, wrote⟩
    rw [wrote, bind_ok, Std.uncurry_apply_pair]

end IpLayerTop
