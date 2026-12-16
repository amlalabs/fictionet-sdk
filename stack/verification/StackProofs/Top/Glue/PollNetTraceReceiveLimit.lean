import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import LinkLayer.Effect.Advance

/-! The native receive limit is checked before decoding, independently of the
Link state used by the frame decoder. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

local notation "arrive" =>
  Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem

/-- An over-limit packet does not go to IP. The native result is the original
bare-IP Link, or the Ethernet Link after just the call-clock advance. -/
theorem public_receive_over_limit {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (over : link.receive_limit.val < frame.bytes.length)
    (ran : arrive link now frame = ok (answer, out)) :
    answer = .Done ∧
      ((link.medium = .Ip ∧ out = link) ∨
        (link.medium = .Ethernet ∧ out = advancedLink link (Machines.callNow now))) := by
  obtain ⟨done, received⟩ := receive_limit_drops over ran
  refine ⟨done, received.imp ?_ ?_⟩
  · rintro ⟨medium, same⟩
    exact ⟨medium, same⟩
  · rintro ⟨medium, clock, normalized, advanced⟩
    rw [Machines.call_time_eq] at normalized
    obtain rfl := Library.ok_inj normalized
    rw [advance_eq] at advanced
    exact ⟨medium, (Library.ok_inj advanced).symm⟩

/-- A fitting frame on bare IP has the same native answer after projecting the
Link to the unbounded receive policy. The actual returned Link keeps its finite
limit. -/
theorem public_receive_fitting_ip {link out : ArrayLink} {now : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)}
    {answer : layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (medium : link.medium = .Ip) (fits : frame.bytes.length ≤ link.receive_limit.val)
    (ran : arrive link now frame = ok (answer, out)) :
    out = link ∧
      arrive { link with receive_limit := core.num.Usize.MAX } now frame =
        ok (answer, { out with receive_limit := core.num.Usize.MAX }) := by
  obtain ⟨read, same⟩ := receive_limit_admits_ip medium fits ran
  have outEq : out = link := same
  refine ⟨outEq, ?_⟩
  let unlimited : ArrayLink := { link with receive_limit := core.num.Usize.MAX }
  have read' : arrive_ip frame.bytes (decide (unlimited.device_mtu < nd.MIN_LINK_MTU)) = ok answer := read
  change arrive unlimited now frame = ok (answer, { out with receive_limit := core.num.Usize.MAX })
  rw [arrive_ip_eq Mem unlimited now (Machines.callNow now) frame (Machines.call_time_eq now)
    medium (slice_len_not_gt_max frame.bytes), read', Std.bind_ok, outEq]
  change ok (answer, { unlimited with medium := .Ip }) = ok (answer, unlimited)
  have unboundedMedium : unlimited.medium = .Ip := medium
  rw [← unboundedMedium]

/-- The fast IPv4 branch uses the same actual clock advance and the same frame
when the receive policy is projected to its maximum. -/
theorem public_receive_fitting_ethernet_fast4
    {link advanced : ArrayLink} {now clock : U64}
    {frame : fictionet_interface_frames.Wire (Slice U8)} {packet : Slice U8}
    (time : layer.call_time now = ok clock) (medium : link.medium = .Ethernet)
    (ran : Link.advance Mem { link with medium := .Ethernet } clock = ok advanced)
    (fast : Link.unicast4_here Mem advanced frame.bytes = ok true)
    (read : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      frame.bytes { start := HEADER } = ok packet) :
    arrive { link with receive_limit := core.num.Usize.MAX } now frame =
      ok (.Up (.Packet (.Ipv4 packet .Unicast)), { advanced with receive_limit := core.num.Usize.MAX }) := by
  have same : Link.advance Mem { link with receive_limit := core.num.Usize.MAX, medium := .Ethernet } clock =
      ok { advanced with receive_limit := core.num.Usize.MAX } := by
    rw [advance_eq] at ran ⊢
    rw [← Library.ok_inj ran]
    rfl
  exact (arrive_effect Mem _ now frame _).mpr
    (.fast4 time medium same (slice_len_not_gt_max frame.bytes) fast read)

#print axioms public_receive_fitting_ethernet_fast4
#print axioms public_receive_over_limit
#print axioms public_receive_fitting_ip

end StackGlue.Poll
