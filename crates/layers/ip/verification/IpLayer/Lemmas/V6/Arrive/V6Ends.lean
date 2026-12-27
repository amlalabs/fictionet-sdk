import Ipv6Walk
import IpLayer.Lemmas.SpecFields.Ipv6Codec
import IpLayer.Lemmas.V6.Base.DecodeRead

/-! # The addresses of a packet that arrives (`v6.ends`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerV6

/-- What `v6.ends` finds: the packet's addresses, or nothing when it has no IPv6 header. -/
theorem v6_ends_spec (p : Slice U8)
    (dec : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decoded : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok dec) :
    v6.ends dec p ⦃ found => match found with
      | none => ¬ (40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6)
      | some (source, destination) => 40 ≤ (wire p.val).length ∧ v6Version (wire p.val) = 6 ∧
          source.val = v6Src (wire p.val) ∧ destination.val = v6Dst (wire p.val) ⦄ := by
  cases dec with
  | Ok h =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [decoded, WP.spec_ok] at shown
    obtain ⟨-, long, -, version, -, source, destination, -⟩ := shown
    unfold v6.ends; rw [WP.spec_ok]
    exact ⟨long, version, source, destination⟩
  | Err refusal =>
    unfold v6.ends
    apply WP.spec_bind (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    intro fixed read
    cases fixed with
    | none =>
      simp only [WP.spec_ok]
      rintro ⟨long, version⟩
      rcases read with ⟨short, -⟩ | ⟨-, other⟩
      · have short : (wire p.val).length < 40 := short
        omega
      · exact other.2 version
    | some fixed =>
      have fields := Ipv6FixedFields.of read
      simp only [WP.spec_ok]
      exact ⟨fields.len_ge_40, fields.version_6, fields.source_eq, fields.destination_eq⟩

end IpLayerV6
