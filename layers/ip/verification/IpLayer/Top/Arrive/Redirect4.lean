import IpLayer.Top.Rfc.NoticeAddress

/-! # The Redirect in force, over one arrival, and over the delivery of a packet that is no fragment -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerWire
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Only a Redirect brings one, whole or in fragments; it is for the destination it quotes. Only a report of the link ends one. -/
theorem arrive_redirect4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) :
    redirOf ip'.host = redirOf ip.host ∨ IpLayerMoves.bringsRedirect ip'.host below :=
  (IpLayerMoves.ip_arrive_moves laws run).1.moves.host.redirect.imp_right (·.1.1)

/-- On a host with no Redirect before and no static route, the one an arrival brings names another gateway than the default one. -/
theorem arrive_redirect4_gateway {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (run : (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused
      mem).arrive ip now below = ok (a, ip')) (free : redirOf ip.host = none) (plain : ip.host.routes4_len = 0#usize)
    {redirect : U32 × U32 × U8 × U32} (learned : redirOf ip'.host = some redirect) :
    redirect.2.2.2 ≠ ip.host.config.gateway4 :=
  ((IpLayerMoves.ip_arrive_moves laws run).1.moves.host.redirect.resolve_left fun kept => by
    cases (learned.symm.trans kept).trans free).2 free plain _ learned

theorem deliver_redirect4 {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {header : fictionet_proto_ip.ipv4.Header}
    {arrived : v4.Arrived} {p : Slice U8} {a} (run : v4.deliver mem h now header arrived p = ok (a, h')) :
    redirOf h' = redirOf h ∨ header.protocol = v4.ICMP ∧ RedirectFrom (wire p.val) h' :=
  (IpLayerMoves.v4_deliver_moves run).redirect.imp_right fun ⟨⟨icmp, from_, _⟩, _⟩ => ⟨icmp, from_⟩

end IpLayerTop
