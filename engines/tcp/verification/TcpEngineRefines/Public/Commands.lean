import TcpEngineRefines.Trunk.Wrap
import TcpEngineRefines.Finalize
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.Close
import TcpEngineRefines.Send.WriteCore
import TcpEngineRefines.Events.Request
import TcpEngineRefines.Receive.Deliver

/-! # Six commands: cores and public step theorems (unit T3)

Each command's core (`Events/`, `Send/WriteCore.lean`) meets
`CommandCore`, for every input. `command_event_of_core` (Trunk/Wrap.lean)
then gives the command's public step theorem `CommandEventAt`.

- `reset_contract`: ABORT (RFC 9293 section 3.10.5), the spec's `.reset`.
- `reject_contract`: refusing a pending request (RFC 9293 section 3.10.2).
- `close_contract`: CLOSE (RFC 9293 section 3.10.4).
- `write_contract`: SEND (RFC 9293 section 3.10.2), through the clip.
- `request_contract`: a pending connection request (RFC 9293 section
  3.9.1.1), through the clip.
- `hold_window_contract`: holding the receive window (RFC 9293 section
  3.8.6.2.2).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## `.reset` -/

/-- The core of ABORT meets the contract: `Ready.positions` gives the
receive bound `abort_core` reads. -/
theorem reset_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Abort :=
  command_core_of W .Abort .reset (fun _ => rfl) rfl (fun _ _ => trivial) trivial
    (fun _ _ => rfl) (fun _ a _ mid ready => abort_core W a.choice mid ready.positions.rcvHigh)

/-! ## `.reject` -/

/-- The core of refusing a pending request meets the contract. -/
theorem reject_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Reject :=
  command_core_of W .Reject .reject (fun _ => rfl) rfl (fun _ _ => trivial) trivial
    (fun _ _ => rfl) (fun _ a _ mid ready => reject_core W a.choice mid ready.positions.rcvHigh)

/-! ## `.close` -/

/-- The core of CLOSE meets the contract: the step's choice is the
frame's, and `Ready` gives the positions and the send-side invariant. -/
theorem close_contract (W : World B S) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Close :=
  command_core_of W .Close .close (fun _ => rfl) rfl (fun _ _ => trivial) trivial
    (fun _ _ => rfl) (fun _ a _ mid ready => by
      obtain ⟨_, _, _, side⟩ := ready.side
      exact close_core W a.choice mid.frame.choice mid ready.positions side)

/-! ## `.write` -/

/-- The core of SEND meets the contract for every input: the clip at the
input point (`Octets::normalize_bounds`) keeps the octets and the backing
buffer, so the spec's range is the clipped one's, and `write_core` runs on
the clipped, formed data. -/
theorem write_contract (W : World B S) (data : byte_stream.octets.Octets B) (urgent : Bool) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Write data urgent) :=
  command_core_of W (.Write data urgent) (.write (range W.view data) urgent) (fun _ => rfl) rfl
    (fun _ _ => trivial) trivial (fun _ _ => rfl) (fun s a t mid ready => by
      obtain ⟨d, hd, hoct, hback, formed, -⟩ := octets_normalize_spec W data
      have hr : range W.view d = range W.view data := by simp only [range, hoct, hback]
      obtain ⟨_, _, _, side⟩ := ready.side
      obtain ⟨s', h, m⟩ := write_core W a.choice mid d urgent formed side
        ready.positions.sendCapacity ready.positions.sendEnd
      rw [hr] at h m
      refine ⟨s', ?_, m⟩
      have same : rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.Write data urgent) =
          rules.TcpConnection.command_core W.asRef W.asMut W.clone W.services s (.Write d urgent) := by
        simp only [rules.TcpConnection.command_core, hd, octets_normalize_formed W d formed, bind_ok]
      rw [same]
      exact h)

/-! ## `.request` -/

/-- The core of a pending connection request meets the contract for every
input (RFC 9293 section 3.9.1.1 with the PENDING state, and section 3.4.3's
quiet time): `command_core` clips the SYN's payload first
(`payload_normalize_spec`), which keeps its octets and leaves the payload
formed and exact, so `request_arm` runs on the clipped SYN and the arrival
means the same. Quiet time may block the request; either way it releases
no deferred segment. -/
theorem request_contract (W : World B S) (syn : types.Arrival B) (wait : U64) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Request syn wait) := by
  intro s a t mid _ _ _
  refine ⟨0, trivial, trivial, ?_⟩
  simp only [command, TcpSpec.Command.event]
  have none : TcpSpec.guardedRelease t a.choice (.request (arrival W.view syn) wait.val) = [] := by
    unfold TcpSpec.guardedRelease
    split <;> rfl
  obtain ⟨p, hp, he, hf, hx⟩ := payload_normalize_spec W syn.segment.payload
  have ha : arrival W.view { syn with segment := { syn.segment with payload := p } } =
      arrival W.view syn := by
    simp only [arrival, segment, he]
  obtain ⟨s', h, m⟩ := request_arm W a.choice mid
    { syn with segment := { syn.segment with payload := p } } wait hx hf
  simp only [ha] at h m
  refine ⟨s', _, ?_, by rw [none, List.nil_append], m⟩
  simp only [rules.TcpConnection.command_core, hp, bind_ok]
  exact h

/-! ## `.holdWindow` -/

/-- The core of holding the receive window meets the contract: `Ready`
gives the positions, and every held position lies above RCV.NXT. -/
theorem hold_window_contract (W : World B S) (on : Bool) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.HoldWindow on) :=
  command_core_of W (.HoldWindow on) (.holdWindow on) (fun _ => rfl) rfl (fun _ _ => trivial)
    trivial (fun _ _ => rfl) (fun _ a _ mid ready =>
      hold_window_core W a.choice mid ready.positions (held_above ready.wf) on)

/-! ## The public step theorems

Each is its core's contract through `command_event_of_core`, with the
finalizer's contract from `finalize_of`. -/

/-- RFC 9293 section 3.10.5: the translated ABORT is the machine's step
for it. -/
theorem reset_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Abort :=
  command_event_of_core W _ (finalize_of W) (reset_contract W)

/-- RFC 9293 section 3.10.2: the translated refusal of a pending request
is the machine's step for it. -/
theorem reject_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Reject :=
  command_event_of_core W _ (finalize_of W) (reject_contract W)

/-- RFC 9293 section 3.10.4: the translated CLOSE is the machine's step
for it. -/
theorem close_event (W : World B S) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER .Close :=
  command_event_of_core W _ (finalize_of W) (close_contract W)

/-- RFC 9293 section 3.10.2: the translated SEND is the machine's step for
it, for every input. -/
theorem write_event (W : World B S) (data : byte_stream.octets.Octets B) (urgent : Bool) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Write data urgent) :=
  command_event_of_core W _ (finalize_of W) (write_contract W data urgent)

/-- RFC 9293 section 3.9.1.1 with the PENDING state: the translated
connection request is the machine's step for it, for every input. -/
theorem request_event (W : World B S) (syn : types.Arrival B) (wait : U64) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.Request syn wait) :=
  command_event_of_core W _ (finalize_of W) (request_contract W syn wait)

/-- RFC 9293 section 3.8.6.2.2: the translated hold of the receive window
is the machine's step for it. -/
theorem hold_window_event (W : World B S) (on : Bool) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER (.HoldWindow on) :=
  command_event_of_core W _ (finalize_of W) (hold_window_contract W on)

#print axioms hold_window_contract
#print axioms hold_window_event

#print axioms request_contract
#print axioms request_event
#print axioms reset_event
#print axioms reject_event
#print axioms close_event
#print axioms write_event
#print axioms write_contract
#print axioms reset_contract
#print axioms reject_contract
#print axioms close_contract

end TcpEngineRefines
