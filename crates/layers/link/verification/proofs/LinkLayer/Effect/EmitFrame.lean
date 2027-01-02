import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.EmitSteps
import LinkLayer.Inv.State.Memory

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
      (nd : NdIdle lm.mem s out) (arp : ArpIdle lm.mem s out)

theorem emit_frame
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out = ok (s_, out_)) :
    Emitted (advancedLink s now) out out_ := by
  cases emit_steps lm.mem ran with
  | nd _ run => obtain ⟨-, framed⟩ | ⟨⟨⟩, -⟩ := write_nd_ready_discovery run; exact .discovery framed
  | arp _ _ run => obtain ⟨-, framed⟩ | ⟨⟨⟩, -⟩ := write_request_framed run; exact .arp framed
  | nothing nd arp none_ => exact .nothing rfl none_ nd arp
  | @owed item _ _ _ _ _ popped written =>
    have own : s_.address = (advancedLink s now).address := (pop_owed_step_kept popped).station
    cases item with
    | Arp _ => exact .arp (own ▸ write_arp_framed written)
    | Nd _ =>
      obtain ⟨_, _, _, _, header, body, wrote, rfl⟩ := written
      exact .discovery (own ▸ discovery_of_write (write_header_framed header) body wrote)

end LinkEffect
