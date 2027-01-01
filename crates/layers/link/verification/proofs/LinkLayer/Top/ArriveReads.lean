import LinkLayer.Effect.ArriveIp
import LinkLayer.Effect.Medium
import LinkLayer.Lemmas.Eth.ArriveDecode
import LinkLayer.Top.ReceiveLimit

/-! # What `arrive` answers to a frame that needs no decoding

An empty frame gives nothing. An IPv4 packet on bare IP goes up whole. A frame on Ethernet that is of ordinary length,
to the link's own unicast address and of type IPv4 goes up without its header. On bare IP the link stays as it was, on
Ethernet its clock moves to the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerNdBridge

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s : lm.State} {frame : Slice U8}

private theorem arrive_bare (bare : s.medium = .Ip) (fits : frame.length ≤ s.receive_limit.val) (now : U64) {answer}
    (reads : arrive_ip frame (decide (s.device_mtu < nd.MIN_LINK_MTU)) = ok answer) :
    lm.takes.arrive s now { bytes := frame } = ok (answer, s) := by
  refine (arrive_ip_eq lm.mem s now _ { bytes := frame } (Machines.call_time_eq now) bare (not_lt_of_ge fits)).trans ?_
  rw [reads, Std.bind_ok, medium_same bare]

theorem arrive_empty_bare (bare : s.medium = .Ip) (now : U64) :
    lm.takes.arrive s now { bytes := Slice.new U8 } = ok (.Done, s) :=
  arrive_bare bare (Nat.zero_le _) now (arrive_ip_answer _ _)

theorem arrive_bare_ipv4 (bare : s.medium = .Ip) (fits : frame.length ≤ s.receive_limit.val)
    (four : ∃ first ∈ frame.val.head?, first.val / 16 = 4) (now : U64) :
    lm.takes.arrive s now { bytes := frame } = ok (.Up (.Packet (.Ipv4 frame .Unicast)), s) :=
  arrive_bare bare fits now (arrive_ip_four four _)

private theorem at_call (ethernet : s.medium = .Ethernet) (now : U64) :
    Link.advance lm.mem { s with medium := .Ethernet } (Machines.callNow now) = ok (advancedLink s now) := by
  rw [medium_same ethernet, advance_eq, advancedLink_callNow]

theorem arrive_empty (ethernet : s.medium = .Ethernet) (now : U64) :
    lm.takes.arrive s now { bytes := Slice.new U8 } = ok (.Done, advancedLink s now) := by
  refine (arrive_effect lm.mem s now _ _).mpr (.short (Machines.call_time_eq now) ethernet (at_call ethernet now)
    (not_lt_of_ge (Nat.zero_le _)) ?_ ?_ ?_)
  · rw [unicast4_here_spec]; simp
  · simp [MIN_FRAME]
  · unfold Link.arrive_short complete_short; simp [HEADER]

theorem arrive_own_ipv4 (ethernet : s.medium = .Ethernet) {limit : Usize}
    (reads : Link.impl.receive_limit lm.mem s = ok limit) (fits : frame.length ≤ limit.val)
    (long : 60 ≤ frame.length) (ordinary : frame.length ≤ 1996) (own : ∀ i < 6, frame.val[i]! = s.address.val[i]!)
    (unicast : frame.val[0]! &&& 1#u8 = 0#u8) (ipv4 : frame.val[12]! = 8#u8 ∧ frame.val[13]! = 0#u8) {packet : Slice U8}
    (inside : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) frame { start := HEADER } =
      ok packet) (now : U64) :
    ∃ moved, Link.advance lm.mem s now = ok moved ∧
      lm.takes.arrive s now { bytes := frame } = ok (.Up (.Packet (.Ipv4 packet .Unicast)), moved) := by
  cases Library.ok_inj ((receive_limit_eq lm.mem s).symm.trans reads)
  refine ⟨_, advance_eq lm.mem s now, ?_⟩
  refine (arrive_effect lm.mem s now _ _).mpr (.fast4 (Machines.call_time_eq now) ethernet (at_call ethernet now)
    (not_lt_of_ge fits) ?_ inside)
  rw [unicast4_here_spec, ok.injEq, decide_eq_true_eq]
  exact ⟨long, ordinary, ipv4.1, ipv4.2, unicast, own 0 (by decide), own 1 (by decide), own 2 (by decide),
    own 3 (by decide), own 4 (by decide), own 5 (by decide)⟩

end LinkLayerTop
