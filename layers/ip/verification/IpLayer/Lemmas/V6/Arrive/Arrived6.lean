import IpLayer.Lemmas.V6.Arrive.Joining6
import IpLayer.Lemmas.V6.Arrive.V6NestedGather
import IpLayer.Top.Admission.Accept6

/-! # A decoded IPv6 fragment, at any host that it is addressed to -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

theorem DecodeFragmentProps.arrived {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {host : HostConfig} {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize}
    {f : fictionet_proto_ip.ipv6.Fragment} {start from_ : Usize} {data : Slice U8}
    (props : DecodeFragmentProps c e4 e6 g4 g6 p h at_f) (same : protocolConfig6 host = protocolConfig6 (hostOf c e4 e6 g4 g6))
    (long : 40 ≤ p.length) (version : v6Version (wire p.val) = 6) (addressed : Addressed6 host (wire p.val))
    (source : h.source.val = v6Src (wire p.val)) (destination : h.destination.val = v6Dst (wire p.val))
    (reads : GatherReads p h at_f f start from_ data) (some_ : 0 < data.length) (near : at_f.val ≤ 128) :
    Arrived6 host p h at_f f start from_ data :=
  have queueable := (IpLayerTop.queueable_same same).mpr props.queueable
  { addressed, reads, some_, near, queueable
    well := ⟨by simpa [wire_length] using long, version, by
      have := props.end_eq; have := props.end_le; have := wire_length p.val
      have : 40 + payloadLength6 (wire p.val) = limit6 (wire p.val) := rfl
      simp only [Slice.length] at *; omega⟩
    walk := by
      rw [IpLayerTop.walkFrom_same (congrArg FictionetSpec.Ip.Ipv6Config.recognizesOption same)
        (congrArg FictionetSpec.Ip.Ipv6Config.recognizesUpper same)]
      exact props.walk_eq
    position := props.at_ge_40, headed := props.header_fits, within := props.end_le, end_eq := props.end_eq
    field := props.field_pos, first := by rw [same]; exact props.first_fragment
    piece := reads.piece long props.end_eq source destination, aligned := queueable.1 }

end IpLayerV6
