import TcpEngineRefines.Rel
import TcpEngineRefines.Send.Ranges
import TcpEngineSpec.SendSide

/-! # A write that passes the guard fits the send buffer

Astra 14:41 TCP-H1, the part after the allocation length (`Body.gather`):
the gather ring is `send_capacity` octets, and the ranges retain the
outstanding entries' text and then the unsent text (`Body.send`). The
entries cover SND.UNA to SND.NXT with nonempty, consecutive entries
(`SendReach.Chain`, RFC 9293 sections 3.3.1 and 3.10.7.4), and their text
is at most that span, since SYN and FIN take sequence space and no text
(`dataCells_le_seqCells`). So the octets gathered are at most the octets
retained, which are at most unsent + flight; a write the spec takes
(`unsent + flight + size ≤ sendCapacity`, RFC 9293 section 3.9.1.2) then
has room in the gather ring even when every range slot is taken.

- `retained_le`: the retained octets are at most unsent + flight.
- `write_fits`: under the spec's guard, `Ranges::push` takes the write
  (`Takes`) and its byte count cannot overflow.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem flatMap_data_length (l : List TcpSpec.Sent) :
    (l.flatMap (·.data)).length = TcpSpec.SendReach.dataCells l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, ih, TcpSpec.SendReach.dataCells]

/-- The ranges retain at most the unsent octets and the octets in flight. -/
theorem retained_le (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t)
    (chain : TcpSpec.SendReach.Chain t.sndUna t.sndNext t.outstanding) :
    s.ranges.gathered.val ≤ s.ranges.bytes.val ∧
      s.ranges.bytes.val ≤ t.unsent.length + (t.sndNext - t.sndUna).toNat := by
  obtain ⟨base, text, rv, -, -, -, htext, -⟩ := body.send
  have hsum := TcpSpec.SendReach.chain_sum _ _ _ chain
  have hle := TcpSpec.SendReach.dataCells_le_seqCells t.outstanding
  have hb : s.ranges.bytes.val = text.length := rv.bytes
  have hg : s.ranges.gathered.val ≤ text.length := by
    rw [rv.text]
    simp [gatherText]
  refine ⟨by omega, ?_⟩
  rw [hb, htext, List.length_append, flatMap_data_length]
  omega

/-- Under the spec's SEND guard, `Ranges::push` takes the write, and the
retained count plus the write fits a `u64`. -/
theorem write_fits (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t)
    (chain : TcpSpec.SendReach.Chain t.sndUna t.sndNext t.outstanding) (size : Nat)
    (guard : t.unsent.length + (t.sndNext - t.sndUna).toNat + size ≤ t.sendCapacity) :
    Takes s.ranges size ∧ s.ranges.bytes.val + size ≤ U64.max := by
  obtain ⟨hg, hb⟩ := retained_le W s t body chain
  have cap := body.gather
  have hsc : s.tcb.send_capacity.val = t.sendCapacity := body.tcb.sendCapacity
  have bound := s.tcb.send_capacity.hBounds
  refine ⟨Or.inr (Or.inr (by omega)), ?_⟩
  have : s.tcb.send_capacity.val ≤ U64.max := by scalar_tac
  omega

#print axioms retained_le
#print axioms write_fits

end TcpEngineRefines
