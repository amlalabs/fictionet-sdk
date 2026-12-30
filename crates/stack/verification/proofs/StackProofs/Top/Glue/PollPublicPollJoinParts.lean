import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollLinkDeviceFramesReceive

/-! # Two stretches of one run, one after the other -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicUdpCrossing.append {old : List PublicUdpSend} {log more : PublicUdpLog}
    {crossed added : List PublicUdpHistoryItem}
    (first : PublicUdpCrossing old log crossed) (next : PublicUdpCrossing (old ++ log.sends) more added) :
    PublicUdpCrossing old (log ++ more) (crossed ++ added) := by
  induction next with
  | nil => simpa using first
  | model item crosses _ ih => simpa only [List.append_assoc] using ih.model item (crosses.behind _)
  | wrote reads asks length _ ih => simpa only [List.append_assoc] using ih.wrote reads asks length
  | refused selects reads asks sent _ ih =>
    simpa only [List.append_assoc] using ih.refused selects reads asks (by simpa [List.append_assoc] using sent)
  | later _ ih => simpa only [List.append_assoc] using ih.later
  | waits _ ih => simpa only [List.append_assoc] using ih.waits
  | expired reads _ ih => simpa only [List.append_assoc] using ih.expired reads
  | passedUp reads ends _ ih => simpa only [List.append_assoc] using ih.passedUp reads ends
  | inside quiet _ ih => simpa only [List.append_assoc] using ih.inside quiet

section Joins

variable {Bl Ab Ab₁ Ab₂ Rq Rq₁ Rq₂ Ur Ur₁ Ur₂ Rd Rf Q Q₁ Q₂ X X₁ X₂ N : Type}

theorem Merge.append {num : layer.Routed Bl} {n₁ n₂ : U8}
    {H H' : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd
      (layer.PairRefusal Bl Rf) (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
    {a a' : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {b b' : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}
    (first : Merge num n₁ n₂ H a b) (next : Merge num n₁ n₂ H' a' b') :
    Merge num n₁ n₂ (H ++ H') (a ++ a') (b ++ b') := by
  induction next with
  | nil => simpa using first
  | first es _ mine quiet ih => simpa only [List.append_assoc] using ih.first es mine quiet
  | second es _ mine quiet ih => simpa only [List.append_assoc] using ih.second es mine quiet
  | neither below n _ number one two ih => simpa only [List.append_assoc] using ih.neither below n number one two
  | failed t _ ih => simpa only [List.append_assoc] using ih.failed t

variable {Ab' Rq' Ur' Q' A A' : Type}

theorem LinkedRecords.append {a a' : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b b' : List (Ev Ab Ab' Rq' Ur' Rq Ur Q' A' N)}
    (first : LinkedRecords a b) (next : LinkedRecords a' b') : LinkedRecords (a ++ a') (b ++ b') :=
  ⟨by rw [ups_append, came_append, List.map_append, first.up, next.up],
    by rw [aboves_append, downs_append, List.map_append, first.down, next.down]⟩

end Joins

section Frames

variable {Ab Rq Ur Rf Q A N : Type}

/-- The frames a history took from below or wrote down, and the refusals of the device. -/
def framesOf (h : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab Rq Ur fictionet_interface_frames.Device
    Rf Q A N)) : List LinkDeviceFrame :=
  h.filterMap fun
    | .below frame | .offered frame => some (.received frame.bytes.val)
    | .down (.unit _ frame) => some (.transmitted frame)
    | .unsent _ => some .refused
    | _ => none

/-- What came from below alone, and the frames down alone. -/
def cameFrame : Took (fictionet_interface_frames.Wire (Slice U8)) N → Option LinkDeviceFrame
  | .record frame => some (.received frame.bytes.val)
  | .never _ => some .refused

def wentFrame : Item fictionet_interface_frames.Device Rf → Option LinkDeviceFrame
  | .unit _ frame => some (.transmitted frame)
  | _ => none

local notation "LinkEv" => Ev (fictionet_interface_frames.Wire (Slice U8)) Ab Rq Ur fictionet_interface_frames.Device
  Rf Q A N

theorem framesOf_append (h more : List LinkEv) : framesOf (h ++ more) = framesOf h ++ framesOf more :=
  List.filterMap_append

/-- A history that only took frames, or only wrote them, has them in the order of that
side. -/
theorem framesOf_took {h : List LinkEv} (none_ : (downs h).filterMap wentFrame = []) :
    framesOf h = (came h).filterMap cameFrame := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [← List.singleton_append, downs_append, List.filterMap_append, List.append_eq_nil_iff] at none_
    change framesOf ([e] ++ h) = (came ([e] ++ h)).filterMap cameFrame
    rw [framesOf_append, ih none_.2, came_append, List.filterMap_append]
    congr 1
    cases e with
    | down d => cases d <;> first | rfl | exact absurd none_.1 (by simp [downs, Ev.asDown, wentFrame])
    | _ => rfl

theorem framesOf_wrote {h : List LinkEv} (none_ : (came h).filterMap cameFrame = []) :
    framesOf h = (downs h).filterMap wentFrame := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    rw [← List.singleton_append, came_append, List.filterMap_append, List.append_eq_nil_iff] at none_
    change framesOf ([e] ++ h) = (downs ([e] ++ h)).filterMap wentFrame
    rw [framesOf_append, ih none_.2, downs_append, List.filterMap_append]
    congr 1
    cases e with
    | below | offered | unsent => exact absurd none_.1 (by simp [came, cameFrame])
    | down d => cases d <;> rfl
    | _ => rfl

theorem framesOf_link (h : List PollLinkEv) : framesOf h = linkDeviceFrames h :=
  List.filterMap_congr fun e _ => by
    cases e with
    | down d => cases d <;> rfl
    | _ => rfl

end Frames

theorem UdpEndsWritten.append {ends more : List (Nat × UdpOutcome)} {h added : List PublicUdpHistoryItem}
    (first : UdpEndsWritten ends h) (next : UdpEndsWritten more added) :
    UdpEndsWritten (ends ++ more) (h ++ added) := by
  unfold UdpEndsWritten at *; rw [List.filterMap_append, List.filterMap_append, first, next]

#print axioms PublicUdpCrossing.append
#print axioms Merge.append
#print axioms LinkedRecords.append
#print axioms framesOf_took
#print axioms framesOf_wrote

end StackGlue.Poll
