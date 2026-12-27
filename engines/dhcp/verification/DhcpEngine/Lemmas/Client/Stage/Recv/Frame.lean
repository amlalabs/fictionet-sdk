import DhcpEngine.Lemmas.Client.Stage.Recv.Quiet
import DhcpEngine.Inv.Client.Frame

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientRecv

open DhcpClientView DhcpClientTimers

section Frame

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The client with a new option index and scratch arena. -/
abbrev reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S) :
    Client B M V D W S OFFERS OUT :=
  withScratch { c with index := i } scr

/-- The scratch arena holds a whole message. -/
def Floor (scr : S) : Prop :=
  ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref scr = ok sc → 65507 ≤ sc.val.length

theorem reread_self (c : Client B M V D W S OFFERS OUT) : reread c c.index c.arenas.scratch = c := rfl

/-- The fields each phase sets do not include the index or the scratch
arena. -/
theorem shape_reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S)
    (h : Shape asRef c) : Shape asRef (reread c i scr) :=
  DhcpClientInvFrame.shape_frame asRef h [.index, .arenasScratch]
    (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
    (by intro sf hsf; cases sf <;> exact absurd hsf (by decide))

/-- A new index and scratch arena that holds a whole message keep the
invariant. -/
theorem inv_frame {config : ClientConfig} {vals : Slice U8} {entropy : E}
    (c : Client B M V D W S OFFERS OUT) (g : Ghost)
    (T : List (Dhcp.ClientRunStep × Stage (Client B M V D W S OFFERS OUT))) (i : dhcp.Index) (scr : S)
    (hinv : Inv asRef inst EInst config vals entropy c g T) (hfl : Floor inst scr) :
    Inv asRef inst EInst config vals entropy (reread c i scr) g T :=
  DhcpClientInvFrame.inv_frame asRef inst EInst hinv [.index, .arenasScratch]
    (by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)
    (by
      intro f hf
      cases f with
      | scratchRoom => exact hfl
      | _ => exact absurd hf (by decide))

theorem state_reread (c : Client B M V D W S OFFERS OUT) (i : dhcp.Index) (scr : S) (g : Ghost) :
    stateOf asRef inst (reread c i scr) g = stateOf asRef inst c g := rfl

/-- A receive that does not take the client from REBOOTING to INIT changes
the ghost only in the offers received. -/
theorem ghost_recv_offers (g : Ghost) (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (c₁ : Client B M V D W S OFFERS OUT)
    (h : ¬ (s.phase = .rebooting ∧ phaseOf c₁.phase = .init ∧ msg.msgType = some .nak)) :
    ghostNext g s (.recv msg false now) c₁ [] =
      { g with offers := (ghostNext g s (.recv msg false now) c₁ []).offers } := by
  simp only [ghostNext, List.filter_nil, List.getLast?_nil, h, ↓reduceIte]

/-- Outside SELECTING a receive leaves the ghost as it was unless it takes
the client from REBOOTING to INIT. -/
theorem ghost_recv_keep (g : Ghost) (s : Dhcp.ClientState) (msg : Dhcp.Message) (now : Nat)
    (c₁ : Client B M V D W S OFFERS OUT) (hs : s.phase ≠ .selecting)
    (h : ¬ (s.phase = .rebooting ∧ phaseOf c₁.phase = .init ∧ msg.msgType = some .nak)) :
    ghostNext g s (.recv msg false now) c₁ [] = g := by
  simp only [ghostNext, List.filter_nil, List.getLast?_nil, h, hs, false_and, ↓reduceIte]

end Frame

end DhcpClientRecv
