import LinkLayer.Effect.ReceiveLimit.EveryCall
import LinkLayer.Effect.ArriveOutcomes
import LinkLayer.Effect.Unblocked

/-! # Each call of the link keeps the receive limit, for the stack -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s s' : lm.State} {now : U64} {request : fictionet_interface_packets.Frame U32}

/-- Link consumes or passes an arrival immediately. It never returns a held payload. -/
theorem arrive_ne_held (frame : fictionet_interface_frames.Wire (Slice U8)) :
    lm.takes.arrive s now frame ≠ ok (.Held, s') :=
  LinkEffect.arrive_ne_held lm.mem s s' now frame

theorem frame_fits_unlimited (frame : fictionet_interface_frames.Wire (Slice U8)) :
    frame.bytes.length ≤ core.num.Usize.MAX.val :=
  Nat.not_lt.mp (LinkEffect.slice_len_not_gt_max frame.bytes)

theorem unblocked_keeps_arp_rows (ran : lm.layer.unblocked s = ok s') :
    s'.neighbours = s.neighbours ∧ s'.now = s.now := by
  obtain rfl := Library.ok_inj ((LinkEffect.unblocked_eq lm.mem s).symm.trans ran)
  exact ⟨rfl, rfl⟩

theorem arrive_keeps_receive_limit {frame answer} (ran : lm.takes.arrive s now frame = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.arrive_keeps ran

theorem pull_keeps_receive_limit {answer} (ran : lm.takes.pull s now = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.pull_keeps ran

theorem refused_keeps_receive_limit {why} (ran : lm.takes.refused s now why = ok s') :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.refused_keeps ran

theorem advance_keeps_receive_limit (ran : Link.advance lm.mem s now = ok s') :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.advance_keeps ran

theorem prepare_keeps_receive_limit {answer} (ran : lm.layer.prepare s now = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.prepare_keeps ran

theorem header_keeps_receive_limit {answer} (ran : lm.layer.header s request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.header_keeps ran

theorem want_keeps_receive_limit (ran : lm.layer.want s now request = ok s') :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.want_keeps ran

theorem want_retry_keeps_receive_limit {answer} (ran : lm.layer.want_retry s now request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.want_retry_keeps ran

theorem resolving_v6_keeps_receive_limit {token} (ran : lm.layer.resolving_v6 s request = ok (token, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.resolving_v6_keeps ran

theorem emit_keeps_receive_limit {out out' : Slice U8} (ran : lm.layer.emit s now out = ok (s', out')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.emit_keeps ran

theorem wrap_keeps_receive_limit {out out' : Slice U8} (ran : lm.layer.wrap s now request out = ok (s', out')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.wrap_keeps ran

theorem wrap_resolved_keeps_receive_limit {mac : Std.Array U8 6#usize} {out out' : Slice U8}
    (ran : Link.wrap_resolved lm.mem s now request mac out = ok (s', out')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.wrap_resolved_keeps ran

theorem send_to_keeps_receive_limit {answer} (ran : Link.send_to lm.mem s request = ok (answer, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.send_to_keeps ran

theorem set_ipv4_broadcasts_keeps_receive_limit {broadcasts : Slice U32}
    (ran : Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s') :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.set_ipv4_broadcasts_keeps ran

theorem request_keeps_receive_limit {asked} (ran : discovery.Link.request lm.mem s now asked = ok s') :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.request_keeps ran

theorem learn_keeps_receive_limit {address : U32} {mac : Std.Array U8 6#usize} {insert announced merged}
    (ran : Link.learn lm.mem s address mac now insert announced = ok (merged, s')) :
    s'.receive_limit = s.receive_limit := LinkReceiveLimit.learn_keeps ran

#print axioms arrive_keeps_receive_limit
#print axioms learn_keeps_receive_limit
#print axioms wrap_resolved_keeps_receive_limit

end LinkLayerTop
