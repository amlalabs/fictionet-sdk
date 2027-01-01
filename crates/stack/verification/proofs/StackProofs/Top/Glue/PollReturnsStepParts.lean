import LinkLayer.Effect.Decide
import StackProofs.Top.Glue.PollReturnsRoom
import StackProofs.Top.Glue.PollReturnsUnitSends
import StackProofs.Top.Glue.PollReturnsUnitCarried
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.TxIpHeader
import StackProofs.Top.Glue.PollReturnsInsideSearch
import IpLayer.Top.Inside.HeaderSize

/-! # The parts that both transport steps share

IP's answer as the stack reads it, where a Link without IPv6 turns a ready header into a refusal; the header of a
packet that stays inside the host;
the deadline read again; and the lengths of a frame on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p}

/-- The header the stack gets from IP: IP's answer, or a refusal. -/
theorem IpCarries.stack_header {s : stackOn! p.link p.ip} {rq answer} (carries : IpCarries m s rq answer) (turn : layer.Turn) :
    ∃ sending, tx.Stack.tx_ip_header p.link.mem p.ip.mem { s with turn } rq = ok sending ∧
      (sending = answer ∨ ∃ why, sending = .Never why) := by
  obtain ⟨carried, family⟩ : ∃ b, fictionet_layer_link.Link.supports_family p.link.mem s.link rq.destination = ok b :=
    ⟨_, LinkEffect.supports_family_eq p.link.mem s.link rq.destination⟩
  have decides : fictionet_layer_ip.Host.header_for (ipMem p.ip) s.ip.host rq = ok answer :=
    carries.decides
  unfold tx.Stack.tx_ip_header
  rw [show fictionet_layer_link.Link.supports_family _ s.link rq.destination = _ from family, Std.bind_ok,
    show fictionet_layer_ip.Host.header_for _ s.ip.host rq = _ from decides, Std.bind_ok]
  cases carried with
  | true => exact ⟨answer, by simp only [↓reduceIte], .inl rfl⟩
  | false =>
    cases answer with
    | Now _ => exact ⟨.Never .LocalNetwork, by simp, .inr ⟨_, rfl⟩⟩
    | Later => exact ⟨.Later, by simp, .inl rfl⟩
    | Never why => exact ⟨.Never why, by simp, .inl rfl⟩

theorem link_due_returns {im : IpMemory} (s : stackOn! lm im) : ∃ s', Stack.sync_link_due lm.mem im.mem s = ok s' := by
  rw [StackEffect.sync_link_due_eq]
  split <;> exact ⟨_, rfl⟩

theorem transport_refusal_returns (why : fictionet_interface_datagrams.SendRefusal) (len : Usize) :
    ∃ said, tx.transport_refusal why len = ok said := by
  unfold tx.transport_refusal
  cases why <;> simp [lift]

/-- A frame on Ethernet: Link's 14 octets, IP's header and the unit, and no frame under 60. -/
structure EthLengths (b : PublicBase p) (header unit : Nat) (first total frame : Usize) : Prop where
  start : first.val = 14 + header
  length : total.val = 14 + header + unit
  whole : total.val ≤ frame.val
  most : frame.val ≤ _root_.Link.Calls.linkMaxFrameFor b.mtu

theorem LowerAt.mtu_small {s : stackOn! p.link p.ip} (at_ : LowerAt m s) : m.base.mtu.val ≤ 65535 := by
  obtain ⟨_, _, _, _, _, _, rel⟩ := at_.ip
  have small := rel.inv.cfgOk.mtu_le
  rw [rel.cfgBase] at small
  rw [← m.base.ipMtu]
  exact small

theorem eth_lengths (b : PublicBase p) (small : b.mtu.val ≤ 65535) {header unit : Usize} (short : header.val ≤ 40)
    (fits : header.val + unit.val ≤ b.mtu.val) :
    ∃ first total, fictionet_layer_link.HEADER + header = ok first ∧ first + unit = ok total ∧
      (total < fictionet_layer_link.MIN_FRAME → EthLengths b header.val unit.val first total fictionet_layer_link.MIN_FRAME) ∧
      (¬ total < fictionet_layer_link.MIN_FRAME → EthLengths b header.val unit.val first total total) := by
  have fourteen : fictionet_layer_link.HEADER.val = 14 := by simp [fictionet_layer_link.HEADER]
  have sixty : fictionet_layer_link.MIN_FRAME.val = 60 := by simp [fictionet_layer_link.MIN_FRAME]
  obtain ⟨first, adds, firstIs⟩ := Library.ok_of_spec
    (Usize.add_spec (x := fictionet_layer_link.HEADER) (y := header) (by rw [fourteen]; scalar_tac))
  have room : first.val + unit.val ≤ Usize.max := by
    rw [firstIs, fourteen]
    scalar_tac
  obtain ⟨total, sums, totalIs⟩ := Library.ok_of_spec (Usize.add_spec (x := first) (y := unit) room)
  rw [fourteen] at firstIs
  rw [firstIs] at totalIs
  refine ⟨first, total, adds, sums, fun less => ⟨firstIs, totalIs, ?_, ?_⟩, fun _ => ⟨firstIs, totalIs, Nat.le_refl _, ?_⟩⟩
  · exact Nat.le_of_lt less
  · rw [sixty]; exact Nat.le_max_left _ _
  · unfold _root_.Link.Calls.linkMaxFrameFor
    rw [totalIs]
    omega

/-- **The stack finds out whether a packet stays inside the host, and with which header.** `outside` is the answer about a packet
for the link. -/
theorem LowerAt.header_found {s : stackOn! p.link p.ip} (at_ : LowerAt m s) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    {outside : StackEffect.Tx.HeaderAnswer} :
    ∃ home answer, StackEffect.Tx.HeaderFound s rq (ok outside) home answer := by
  obtain ⟨_, _, _, _, _, _, unified⟩ := at_.ip
  obtain ⟨-, header, inside⟩ := unified.inv.routed.inside_answers rq
  obtain ⟨home, turned⟩ := turns_back_returns unified.routedAt rq.destination
  cases home with
  | false => exact ⟨false, _, .leaves rfl turned⟩
  | true => exact ⟨true, header, .stays inside turned⟩

/-- The length of a packet that stays inside the host. -/
theorem inside_total {s : stackOn! p.link p.ip} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {head} {len : Usize}
    (inside : fictionet_layer_ip.Ip.header_inside (ipMem p.ip) s.ip rq = ok (.Now head))
    (size : len.val = rq.payload.val) : ∃ total, head.len + len = ok total := by
  have whole := (IpLayerTop.header_inside_size inside).1.whole
  obtain ⟨total, adds, -⟩ := Library.ok_of_spec (Usize.add_spec (x := head.len) (y := len) (by scalar_tac))
  exact ⟨total, adds⟩

#print axioms LowerAt.header_found
#print axioms IpCarries.stack_header
#print axioms eth_lengths

end StackGlue.Poll
