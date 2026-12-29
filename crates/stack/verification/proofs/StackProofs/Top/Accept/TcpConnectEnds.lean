import StackProofs.Acceptance.Tells
import FictionetStack.Groups.sockets_tcp_ConnectError
import FictionetStack.Groups.sockets_tcp_next_ephemeral
import FictionetStack.Groups.ephemeral_port
import TcpLayer.Top.Calls.EphemeralPort

/-! # `ConnectsTo` from `active_ends`, `draw_port` and `next_ephemeral`

When `active_ends` accepts `(remote, from_)` and gives `(source, drawn)`, the source address is
the one asked for (or the one the stack chooses), in the family of the remote. Every ephemeral
port drawn by `draw_port` or stepped by `next_ephemeral` is nonzero. Together they yield
`ConnectsTo` for `connect`'s active OPEN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

variable {im : IpMemory} {stack : stackOn! lm im}

open StackGlue.Poll

/-- `draw_port` draws an ephemeral port (RFC 6335 6). -/
theorem draw_port_ephemeral {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : Ephemeral port := by
  unfold iface.context.Context.draw_port ephemeral_port at run
  obtain ⟨⟨_, _⟩, picked, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
  obtain ⟨⟨draw, _⟩, _, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨_, ran, picked⟩ := Library.bind_ok_inv picked
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj picked
  obtain ⟨_, drawn, _, least, _⟩ := TcpTop.ephemeral_port_eq draw
  obtain rfl := Library.ok_inj (drawn.symm.trans ran)
  exact least

theorem draw_port_ne_zero {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : port ≠ 0#u16 := by
  rintro rfl
  exact absurd (draw_port_ephemeral run) (by unfold Ephemeral; decide)

/-- `next_ephemeral` always returns a nonzero port. -/
theorem next_ephemeral_ne_zero {port next : U16}
    (run : sockets.tcp.next_ephemeral port = ok next) : next ≠ 0#u16 := by
  unfold sockets.tcp.next_ephemeral at run
  have hFirst : fictionet_layer_tcp.user.EPHEMERAL_FIRST.val = 49152 := by
    unfold fictionet_layer_tcp.user.EPHEMERAL_FIRST; rfl
  have hU16Max : core.num.U16.MAX.val = U16.max := by
    simp [core.num.U16.MAX, U16.max, U16.rMax, U16.numBits]
  split at run
  · obtain rfl := Library.ok_inj run
    intro hZero
    have := congrArg UScalar.val hZero
    have hZeroVal : (0#u16 : U16).val = 0 := rfl
    omega
  · rename_i hNot
    have hNeMax : port ≠ core.num.U16.MAX := by
      intro eq; apply hNot; simp [eq]
    have hPortLe : port.val ≤ U16.max := by scalar_tac
    have hPortLt : port.val < U16.max := by
      rcases Nat.lt_or_eq_of_le hPortLe with lt | eq
      · exact lt
      · exfalso; apply hNeMax; exact UScalar.eq_of_val_eq (eq.trans hU16Max.symm)
    have hOneVal : (1#u16 : U16).val = 1 := rfl
    obtain ⟨q, hq, hqVal⟩ := Library.ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by omega))
    obtain rfl := Library.ok_inj (hq.symm.trans run)
    intro hZero
    have := congrArg UScalar.val hZero
    have hZeroVal : (0#u16 : U16).val = 0 := rfl
    omega

/-- There is a way between two addresses of one family alone. -/
theorem family_of_reaches {source remote : addresses.Address} (way : Stack.reaches lm.mem im.mem stack source remote = ok true) :
    isV6 source = isV6 remote := by
  unfold Stack.reaches at way
  cases source <;> cases remote <;> first | rfl | cases Library.ok_inj way

/-- The ends `active_ends` chose: the source asked for, or the one the stack chooses for the remote, in the family of
the remote; and the port is to be drawn where none was asked for. -/
theorem active_ends_chosen {cx : iface.context.Context} {remote : addresses.Endpoint} {from_ : sockets.ListenEndpoint}
    {source : addresses.Address} {drawn : Bool}
    (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn))) :
    (match from_.address with
      | some a => source = a
      | none => Stack.source_for lm.mem im.mem stack remote.address = ok (some source)) ∧
      isV6 source = isV6 remote.address ∧ drawn = decide (from_.port = 0#u16) := by
  simp only [sockets.tcp_calls.active_ends, lift, Std.bind_ok] at run
  repeat' first
    | (simp only [Result.ok.injEq] at run; grind [family_of_reaches])
    | split at run
    | obtain ⟨_, _, run⟩ := Library.bind_ok_inv run

/-- `active_ends` accepting `(remote, from_)` yields `ConnectsTo` for the port asked for, or for a nonzero one where
it is to be drawn. `holds`: the interface shows the source the stack chooses. -/
theorem connectsTo_of_active_ends {cx : iface.context.Context} {remote : addresses.Endpoint}
    {from_ : sockets.ListenEndpoint} {source : addresses.Address} {drawn : Bool}
    {slot : Usize} {port : U16}
    (run : sockets.tcp_calls.active_ends lm.mem im.mem cx stack remote from_ = ok (.Ok (source, drawn)))
    (holds : Stack.source_for lm.mem im.mem stack remote.address = ok (some source) → HoldsNow cx.addressing source)
    (chosen : drawn = true → port ≠ 0#u16) (fixed : drawn = false → port = from_.port) :
    ConnectsTo cx.addressing remote from_ (.OpenActive slot source port remote.address remote.port) := by
  obtain ⟨address, family, rfl⟩ := active_ends_chosen run
  refine ⟨slot, source, port, rfl, ?_, family, ?_, fun asked => fixed (decide_eq_false asked)⟩
  · cases named : from_.address <;> rw [named] at address
    exacts [holds address, address]
  · by_cases zero : from_.port = 0#u16
    · exact chosen (decide_eq_true zero)
    · rwa [fixed (decide_eq_false zero)]

#print axioms draw_port_ne_zero
#print axioms next_ephemeral_ne_zero
#print axioms connectsTo_of_active_ends

end StackAccept
