import IpWork.ProtocolDecode
import IpWork.ProtocolReachableWalk
import IpWork.VersionReadWork
import IpWork.StepProgress

/-! # Reader work in terms of input length

Successful progress is used only under the reachable index and domain
invariants, and all operation costs come from checked step bounds. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_ip.Counted

def decodeInputBound (n : Nat) : Nat :=
  200 + 100 * n + (1 + (300 + 40 * n) + (n + 1) * (301 + 40 * n))

theorem decodeInputBound_mono {n m : Nat} (h : n ≤ m) :
    decodeInputBound n ≤ decodeInputBound m := by
  unfold decodeInputBound
  have hm : (n + 1) * (301 + 40 * n) ≤ (m + 1) * (301 + 40 * m) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem ipv6.decode_work_from_progress {R : Type _} (inst : ipv6.Recognizes R) (p : Slice U8)
    (hAdvance : ∀ bounds, bounds.end.val ≤ p.length →
      bounds.end.val = 40 + bounds.payload.val →
      ∀ n a f b n' a' f' c, 40 ≤ a.val → a.val ≤ bounds.end.val →
      (ipv6.step inst p bounds n a f b).run = ok (.Next n' a' f', c) →
      a.val < a'.val ∧ a'.val ≤ bounds.end.val) :
    Bounded (ipv6.decode inst p) (decodeInputBound p.length) := by
  unfold decodeInputBound
  apply ipv6.decode_work_of_walk inst p _
  intro bounds hE hend
  apply Bounded.mono (ipv6.walk_reachable_work inst p bounds (by omega) (hAdvance bounds hE hend))
  have hm : (bounds.end.val + 1) * (301 + 40 * bounds.end.val) ≤
      (p.length + 1) * (301 + 40 * p.length) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem ipv6.decode_receiver_work (p : Slice U8) :
    Bounded (ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p)
      (decodeInputBound p.length) :=
  ipv6.decode_work_from_progress _ p fun bounds hE hend n a f b n' a' f' c h40 hpos hRun =>
    ipv6.step_next_progress _ Ipv6Walk.C Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper
      p bounds n a f b hE h40 hpos hend n' a' f' c hRun

end fictionet_proto_ip.Counted

namespace fictionet_layer_ip.Counted

theorem v6.held_work_from_progress (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (hAdvance : ∀ bounds, bounds.end.val ≤ unit.length →
      bounds.end.val = 40 + bounds.payload.val →
      ∀ n a f b n' a' f' c, 40 ≤ a.val → a.val ≤ bounds.end.val →
      (fictionet_proto_ip.Counted.ipv6.step
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes
        unit bounds n a f b).run = ok (.Next n' a' f', c) →
      a.val < a'.val ∧ a'.val ≤ bounds.end.val) :
    Bounded (v6.held cast unit)
      (fictionet_proto_ip.Counted.decodeInputBound unit.length + 5000 + 500 * unit.length) :=
  v6.held_work_from_decode cast unit _
    (fictionet_proto_ip.Counted.ipv6.decode_work_from_progress _ unit hAdvance)

theorem v6.held_receiver_work (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8) :
    Bounded (v6.held cast unit)
      (fictionet_proto_ip.Counted.decodeInputBound unit.length + 5000 + 500 * unit.length) :=
  v6.held_work_from_decode cast unit _
    (fictionet_proto_ip.Counted.ipv6.decode_receiver_work unit)

end fictionet_layer_ip.Counted
