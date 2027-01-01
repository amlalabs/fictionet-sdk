import IpWork.RouteCalls
import IpWork.ClockFrame
import IpWork.FixedWrites
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.id4_Identifications_bucket
import FictionetLayerIpCounted.id4_Identifications_new
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_header
import FictionetLayerIpCounted.Host_decide_header
import FictionetLayerIpCounted.Host_takes_local
import FictionetLayerIpCounted.Host_routed_here4
import FictionetLayerIpCounted.Host_header_local
import FictionetLayerIpCounted.Host_wrap
import FictionetLayerIpCounted.Host_wrap_bare
import IpWork.SendOptions
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_want
import FictionetLayerIpCounted.routes_earliest_expiry6_loop
import FictionetLayerIpCounted.id4_Identifications_take
import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_wrap
import FictionetLayerIpCounted.wrap6
import IpLayer.Effect.Constants
import FictionetLayerIpCounted.Host_takes_local_at
import FictionetLayerIpCounted.Host_header4_out
import FictionetLayerIpCounted.Ip_header_inside
import IpWork.ConstantCalls

/-! # Work of outbound call composition -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.id4.Identifications.take
counted_work fictionet_layer_ip.Counted.Host.header4
counted_work fictionet_layer_ip.Counted.Host.routed_here4
counted_work fictionet_layer_ip.Counted.Host.takes_local_at
counted_work fictionet_layer_ip.Counted.Host.takes_local
counted_work fictionet_layer_ip.Counted.Host.header4_out
counted_work fictionet_layer_ip.Counted.Host.header_any_ip4
namespace fictionet_layer_ip.Counted

theorem Host.cache_hop4.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (source destination : U32) (tos : U8) :
    Bounded (Host.cache_hop4 memoryMemoryInst self source destination tos)
      (44 + 4 * self.routes4_len.val + 20 * self.v4_len.val) := by
  unfold Host.cache_hop4
  bound_done_split

section

variable {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
  {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
  (memoryMemoryInst : memory.Memory M Clause0_Addresses4
    Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
    Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
    Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
    Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)

private theorem Host.decide_header.work_elsewhere :
    Bounded (Host.decide_header memoryMemoryInst self send none)
      (100 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  cases h : send.hop_limit <;> unfold Host.decide_header <;>
    simp only [h, core.option.Option.is_some] <;> bound_done_split

private theorem Host.decide_header.work_inside_unlimited (most : U32) (h : send.hop_limit = none) :
    Bounded (Host.decide_header memoryMemoryInst self send (some most))
      (100 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  unfold Host.decide_header
  simp only [h, core.option.Option.is_some]
  bound_done_split

private theorem Host.decide_header.work_inside_limited (most : U32) {limit : U8} (h : send.hop_limit = some limit) :
    Bounded (Host.decide_header memoryMemoryInst self send (some most))
      (100 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  unfold Host.decide_header
  simp only [h, core.option.Option.is_some]
  bound_done_split

theorem Host.decide_header.work (inside : Option U32) :
    Bounded (Host.decide_header memoryMemoryInst self send inside)
      (100 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  cases inside with
  | none => exact work_elsewhere memoryMemoryInst self send
  | some most =>
    cases h : send.hop_limit with
    | none => exact work_inside_unlimited memoryMemoryInst self send most h
    | some => exact work_inside_limited memoryMemoryInst self send most h

end

end fictionet_layer_ip.Counted
counted_work fictionet_layer_ip.Counted.Host.header_for
counted_work fictionet_layer_ip.Counted.Host.header_local
counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.header

theorem fictionet_layer_ip.Counted.Ip.header_inside.work
  {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}
  (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) :
    Bounded (header_inside mem self send)
      (102 + max max_sizes4.cost max_sizes6.cost + 205 + 20 * (self.host.v4_len.val + self.host.v6_len.val +
        self.host.routes4_len.val + self.host.routes6_len.val)) := by
  obtain ⟨source, destination⟩ := send
  unfold header_inside
  bound_walk_split <;> bound_le

counted_work fictionet_layer_ip.Counted.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
counted_work fictionet_layer_ip.Counted.wrap6

namespace fictionet_layer_ip.Counted

theorem Host.wrap_bare.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (request : fictionet_interface_datagrams.IpSend Std.U32 fictionet_interface_datagrams.Leading)
  (out : Slice Std.U8) :
    Bounded (Host.wrap_bare memoryMemoryInst self now request out)
      (200 + 205 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  have hv : ∀ h n result c, (Host.set_now memoryMemoryInst h n).run = ok (result, c) →
      result.v6_len = h.v6_len :=
    fun h n result c eq => (Host.set_now_sizes memoryMemoryInst h n eq).1
  have hr : ∀ h n result c, (Host.set_now memoryMemoryInst h n).run = ok (result, c) →
      result.routes6_len = h.routes6_len :=
    fun h n result c eq => (Host.set_now_sizes memoryMemoryInst h n eq).2
  unfold Host.wrap_bare
  bound_done_split

theorem Host.wrap.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (request : fictionet_interface_datagrams.IpSend Std.U32 fictionet_interface_datagrams.Leading)
  (out : Slice Std.U8) :
    Bounded (Host.wrap memoryMemoryInst self now request out)
      (3400 + 20 * (self.v4_len.val + self.v6_len.val +
        self.routes4_len.val + self.routes6_len.val)) := by
  unfold Host.wrap Host.wrap_and_take_in
  bound_done_split

theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap.work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (self : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (request : fictionet_interface_datagrams.IpSend Std.U32 fictionet_interface_datagrams.Leading)
  (out : Slice Std.U8) :
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap memoryMemoryInst self now request out)
      (3410 + 20 * (self.host.v4_len.val + self.host.v6_len.val +
        self.host.routes4_len.val + self.host.routes6_len.val)) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap
  bound_done_split

end fictionet_layer_ip.Counted
