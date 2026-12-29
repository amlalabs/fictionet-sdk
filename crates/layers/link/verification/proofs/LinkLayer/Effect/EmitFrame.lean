import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.FrameType

/-! # What `emit` leaves of the buffer

`emit` writes one frame of ARP or of Neighbor Discovery from the link's own address. With nothing to send it leaves
the buffer as it was. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

variable {s s_ : lm.State} {now : U64} {out out_ : Slice U8}

/-- What a link leaves of the buffer `out` when it sends at its clock. -/
inductive Emitted (s : lm.State) (out frame : Slice U8) : Prop
  | arp (framed : Framed out frame s.address ARP)
  | discovery (framed : Discovery out frame s.address)
  | nothing (same : frame = out) (owes : s.owed_len = 0#usize)
      (quiet : discovery.Link.nd_ready_len lm.mem s s.now = ok 0#usize)
      (idle : ∃ place, Link.wanted lm.mem s s.now = ok place ∧ Link.neighbours_len lm.mem s = ok place)

theorem emit_frame
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out = ok (s_, out_)) :
    Emitted (advancedLink s now) out out_ := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at ran
  rw [advance_eq, Std.bind_ok] at ran
  split at ran
  · next none_ =>
    obtain ⟨⟨wrote, _, _⟩, nd, went⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at went
    obtain ⟨rfl, framed⟩ | ⟨rfl, rfl, rfl, quiet⟩ := write_nd_ready_discovery nd
    · exact .discovery ((Library.ok_pair_inj went).2 ▸ framed)
    · obtain ⟨idle, same⟩ | framed := write_request_framed went
      · exact .nothing same none_ quiet idle
      · exact .arp framed
  · obtain ⟨⟨owed, after⟩, popped, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have own : after.address = (advancedLink s now).address := (pop_owed_step_kept popped).station
    cases owed with
    | Arp _ =>
      obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
      exact .arp (own ▸ (Library.ok_pair_inj ran).2 ▸ write_arp_framed wrote)
    | Nd _ =>
      obtain ⟨_, header, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨⟨_, _⟩, body, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      obtain ⟨_, wrote, ran⟩ := Library.bind_ok_inv ran
      exact .discovery (own ▸ (Library.ok_pair_inj ran).2 ▸
        discovery_of_write (write_header_framed header) body wrote)

end LinkEffect
