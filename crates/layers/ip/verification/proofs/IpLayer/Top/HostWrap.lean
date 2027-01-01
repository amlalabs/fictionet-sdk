import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_wrap
import IpLayer.Effect.Host.Wrap
import Library

/-! # `Ip::wrap` is `Host::wrap` of its host -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- **A wrap of IP is the wrap of its host**, and leaves the rest of IP. -/
theorem wrap_iff {ip after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8} :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now send out = ok (after, out') ↔
      ∃ host, after = { ip with host } ∧ Host.wrap mem ip.host now send out = ok (host, out') := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
  constructor
  · intro run
    obtain ⟨⟨host, _⟩, wrote, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨host, rfl, wrote⟩
  · rintro ⟨host, rfl, wrote⟩
    rw [wrote, bind_ok, Std.uncurry_apply_pair]

/-- Without options, the wrap of the host is the write of the plain header. -/
theorem host_wrap_bare_iff {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (bare : send.options.len = 0#u8) :
    Host.wrap mem host now send out = ok (after, out') ↔ Host.wrap_bare mem host now send out = ok (after, out') :=
  IpEffect.host_wrap_bare bare

/-- A wrap of the host writes the plain header, and the options change only octets. -/
theorem host_wrap_plain {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (run : Host.wrap mem host now send out = ok (after, out')) :
    ∃ plain, Host.wrap_bare mem host now send out = ok (after, plain) :=
  let ⟨plain, wrote, _⟩ := IpEffect.host_wrap_effect.mp run
  ⟨plain, wrote⟩

/-- The write of the plain header is IP's wrap of the datagram without options, whatever the request says of them. -/
theorem wrap_of_bare {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {out out' : Slice U8}
    (run : Host.wrap_bare mem ip.host now send out = ok (host, out')) :
    Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now { send with options := ⟨0#u8⟩ } out =
      ok ({ ip with host }, out') :=
  wrap_iff.mpr ⟨host, rfl, (IpEffect.host_wrap_bare rfl).mpr run⟩

end IpLayerTop
