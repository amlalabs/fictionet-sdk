import LayerLinkAcceptance.InUse
import LinkLayer.Effect.EtherType
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Nd.Wire.Octets

/-! # `send_to` beside the layer's `header` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A header now, on Ethernet: 14 octets, and a frame of 60 at least. -/
private theorem ethernet_lengths {s : lm.State} {request : Request}
    {header : fictionet_core.layer.Header fictionet_interface_frames.Device} (medium : s.medium = .Ethernet)
    (run : LinkEffect.HeaderRun lm.mem s request (.Now header)) : header.len.val = 14 ∧ header.least.val = 60 := by
  have both : header.len = HEADER ∧ header.least = MIN_FRAME := by
    cases run with
    | bare _ _ ip => rw [medium] at ip; cases ip
    | v4 _ _ _ sent => cases sent; exact ⟨rfl, rfl⟩
    | v6 _ _ _ _ sent => cases sent; exact ⟨rfl, rfl⟩
  rw [both.1, both.2]
  exact ⟨by simp [HEADER], by simp [MIN_FRAME]⟩

/-- What `send_to` answers when `header` answers `answer`. -/
theorem sends_of_header {s s' : lm.State} {request : Request} {answer : _} (coherent : LinkCoherent s)
    (run : lm.takes.LayerInst.header s request = ok (answer, s')) :
    match answer with
    | .Now header => ∃ mac, Link.send_to lm.mem s request = ok (.Now mac, s') ∧
        (s.medium = .Ethernet → header.len.val = 14 ∧ header.least.val = 60) ∧
        (∀ now out, Link.wrap_resolved lm.mem s' now request mac out = lm.takes.LayerInst.wrap s' now request out) ∧
        ∀ (hop : Std.Array U8 4#usize) (now : U64) (out : Slice U8), s.medium = .Ethernet →
          request.next_hop = .V4 hop → 14 ≤ out.length →
          ∃ frame, Link.wrap_resolved lm.mem s' now request mac out = ok (s', frame) ∧
            frame.val = mac.val ++ s.address.val ++ [0x08#u8, 0x00#u8] ++ out.val.drop 14
    | .Later => Link.send_to lm.mem s request = ok (.Later, s')
    | .Never why => Link.send_to lm.mem s request = ok (.Never why, s') := by
  have sent := LinkEffect.send_to_of_header lm.mem run
  cases answer with
  | Later | Never _ => exact sent
  | Now header =>
    obtain ⟨mac, ready, sent⟩ := sent
    have read := (LinkEffect.header_effect lm.mem s request _).mp (LinkEffect.header_answer_of_ok lm.mem s s' request _ run)
    refine ⟨mac, sent, fun medium => ethernet_lengths medium read, ?_, ?_⟩
    · intro now out
      cases medium : s.medium with
      | Ip =>
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((header_bare_state s request medium _ read).symm.trans run)
        exact ((LinkEffect.wrap_resolved_effect lm.mem s now request mac out _).mpr (.bare medium)).trans
          (LinkEffect.wrap_bare lm.mem medium now request out).symm
      | Ethernet =>
        obtain ⟨_, chosen, kept⟩ := ethernet_header_destination coherent medium ready
        exact (LinkEffect.wrap_to_destination lm.mem kept chosen now out).symm
    · intro hop now out medium four room
      obtain ⟨_, _, kept⟩ := ethernet_header_destination coherent medium ready
      have address : s'.address = s.address := by
        rcases LinkEffect.prepare_header_frame lm.mem s s' request _ ready with rfl | ⟨_, hint⟩
        · rfl
        · rw [hint.frame]
      obtain ⟨frame, wrote, octets, _⟩ := LinkLayerNdWire.write_header_spec out mac s'.address 0x0800#u16 room
      refine ⟨frame, (LinkEffect.wrap_resolved_effect lm.mem s' now request mac out _).mpr
        (.v4 kept four (by rw [four, LinkEffect.ether_type_eq]; simp [LinkEffect.etherTypeOf, IPV4]) wrote), ?_⟩
      have kind : (core.num.U16.to_be_bytes 0x0800#u16).val = [0x08#u8, 0x00#u8] := by
        simp [core.num.U16.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]; decide
      rw [octets, address, kind]

end LinkInUse
