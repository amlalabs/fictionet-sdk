import IpLayer.Top.Report4
import IpLayer.Top.Join.HostParts
import IpLayer.Lemmas.Host.StaticRouteSelection
import IpLayer.Effect.Host.AnyIp
import FictionetLayerIp.Groups.v4_taken
import FictionetLayerIp.Groups.v6_refused
import Library
import FictionetLayerIp.Groups.v4_refused

/-! # A refusal's answer reads no path MTU and keeps them

`v4::refused` and `v6::refused` (`crates/layers/ip/src/v4.rs`, `v6.rs`), the ICMP
error `Ip::release` owes for a refused datagram, read the host's addresses,
routes, configuration, clock, rate limits and ICMP queue, never its path
MTUs, and write only the rate limits and the queue. So on a host whose path
MTUs are replaced they answer what they answer on the host, with the same
path MTUs put back (`v4_refused_paths`, `v6_refused_paths`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v4.Host.addressed4`'s loop takes the host's fields one by one: what it
answers does not depend on the path-MTU ones. -/
theorem addressed4_loop_paths {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {t : A4} {i : Usize} {t1 : A6} {i1 : Usize} {p : U32 × Option U32}
    {t2 : U128 × U128 × Option U128} {l l1 : icmp.Limit}
    {i2 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {p1 : U32 × U32} {i3 i4 d4 d6 : Usize}
    {i5 i6 i7 : U64} {t3 : R4} {t4 : R6} {i8 : U64} {i9 i10 : U32} {i11 : U8} {b : Bool}
    {i12 i13 : U32} {i14 i15 : Usize} {a : Array U32 8#usize} {a1 : Array U128 8#usize}
    {t5 t5' : P6} {p2 : Usize × Usize} {b1 b1' b2 b2' : Bool} {i16 : id4.Identifications}
    {i17 : U32} {c1 : Configured6} {a2 : Acquiring} {t6 t6' : P4}
    {p3 p4 : Usize × Usize} {source destination : U32}
    {link : fictionet_interface_packets.LinkCast} {addresses : Slice Cidr4} :
    ∀ (n : Nat) (k : Usize), Usize.max - k.val ≤ n → ∀ cast : v4.Cast4,
      v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 d4 d6 i5 i6 i7 t3 t4 i8 i9 i10
          i11 b i12 i13 i14 i15 a a1 t5 p2 b1 b2 i16 i17 c1 a2 t6 p3 p4 source destination link
          cast addresses k =
        v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 d4 d6 i5 i6 i7 t3 t4 i8 i9 i10
          i11 b i12 i13 i14 i15 a a1 t5' p2 b1' b2' i16 i17 c1 a2 t6' p3 p4 source destination
          link cast addresses k := by
  have last : ∀ (k : Usize) (cast : v4.Cast4), ¬ k < i →
      v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 d4 d6 i5 i6 i7 t3 t4 i8 i9 i10
          i11 b i12 i13 i14 i15 a a1 t5 p2 b1 b2 i16 i17 c1 a2 t6 p3 p4 source destination link
          cast addresses k =
        v4.Host.addressed4_loop mem c t i t1 i1 p t2 l l1 i2 p1 i3 i4 d4 d6 i5 i6 i7 t3 t4 i8 i9 i10
          i11 b i12 i13 i14 i15 a a1 t5' p2 b1' b2' i16 i17 c1 a2 t6' p3 p4 source destination
          link cast addresses k := by
    intro k cast done
    unfold v4.Host.addressed4_loop
    simp only [done, ↓reduceIte]
    repeat (first
      | with_reducible rfl
      | (refine congrArg₂ Std.bind (IpLayerHost.has_group4_reads mem rfl rfl destination) (funext fun _ => ?_))
      | (refine congrArg₂ Std.bind (IpLayerHost.any_ip_ours4_reads mem (by constructor <;> rfl) destination)
          (funext fun _ => ?_))
      | (apply IpLayerTop.bind_congr_fun; intro _)
      | split)
  intro n
  induction n with
  | zero => exact fun k hk cast => last k cast (by scalar_tac)
  | succ n ih =>
    intro k hk cast
    by_cases hlt : k < i
    · obtain ⟨k1, hk1, hv⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
      have hfuel : Usize.max - k1.val ≤ n := by
        have : k.val < i.val := hlt
        have : i.val ≤ Usize.max := by scalar_tac
        have : k1.val = k.val + 1 := by simpa using hv
        omega
      unfold v4.Host.addressed4_loop
      simp only [hlt, ↓reduceIte, hk1, bind_ok, ih k1 hfuel]
    · exact last k cast hlt

theorem addressed4_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (s d : U32)
    (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem (withPaths h q) s d link = v4.Host.addressed4 mem h s d link := by
  unfold v4.Host.addressed4
  repeat (first
    | rfl
    | (apply IpLayerTop.bind_congr_fun; intro _)
    | split
    | (apply addressed4_loop_paths (n := Usize.max); scalar_tac))

private theorem withPaths_routing (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) :
    IpLayerHost.SameRouting (withPaths h q) h := by
  constructor <;> rfl

theorem v4_send_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (e : U32 × U32)
    (m : fictionet_proto_ip.icmp.Message) (d : Slice U8) :
    v4.send mem (withPaths h q) e m d = Std.bind (v4.send mem h e m d) (fun r => ok (withPaths r q)) := by
  unfold v4.send
  frame_steps [IpLayerHost.next_hop4_for_reads mem (withPaths_routing h q)]

theorem v4_report_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (hd : fictionet_proto_ip.ipv4.Header)
    (d : Slice U8) (error : fictionet_proto_ip.icmp.Message) :
    v4.report mem (withPaths h q) now cast hd d error =
      Std.bind (v4.report mem h now cast hd d error) (fun r => ok (withPaths r q)) := by
  exact IpLayerV4.v4_report_commutes (fun r => withPaths r q) now cast hd d error rfl rfl rfl
    (fun _ => rfl) (addressed4_paths mem h q) (fun _ _ _ => rfl)
    (fun _ _ _ => v4_send_paths _ _ _ _ _ _)

theorem v4_refused_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused) :
    v4.refused mem (withPaths h q) now cast pk why =
      Std.bind (v4.refused mem h now cast pk why) (fun r => ok (withPaths r q)) := by
  unfold v4.refused
  frame_steps [← v4_report_paths]

theorem v6_send_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (e : U128 × U128)
    (m : fictionet_proto_ip.icmp.Message) (d : Array (Slice U8) 3#usize) (room : Usize) :
    v6.send mem (withPaths h q) e m d room =
      Std.bind (v6.send mem h e m d room) (fun r => ok (withPaths r q)) := by
  unfold v6.send
  frame_steps [IpLayerHost.next_hop6_reads mem (withPaths_routing h q)]

theorem v6_report_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (invoking : Array (Slice U8) 3#usize)
    (report : v6.Report6) :
    v6.report mem (withPaths h q) now cast invoking report =
      Std.bind (v6.report mem h now cast invoking report) (fun r => ok (withPaths r q)) := by
  unfold v6.report
  frame_steps [IpLayerHost.own6_reads mem (withPaths_routing h q),
    IpLayerHost.next_hop6_reads mem (withPaths_routing h q), ← v6_send_paths]

theorem v6_refused_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused) :
    v6.refused mem (withPaths h q) now cast pk why =
      Std.bind (v6.refused mem h now cast pk why) (fun r => ok (withPaths r q)) := by
  unfold v6.refused
  frame_steps [← v6_report_paths]

end IpLayerTop
