import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks

/-! # The host log of a size refusal's path reduction closes and opens nothing

A size refusal that lowers the connection's path limit logs, for the
connection IP's refusal `.sizeRefusal`, the reduction `.pathMtuReduced`,
`.sent` of the refused segment when it is lost (`lost = true`), and the
congestion record that follows an SMSS drop. None of them is a wire close, an active open, or an RTT clear.
These are the ICMP lemmas `path_reduction_keeps_lifecycle` and
`path_reduction_no_rtt_cleared` for that log, which has no `.icmp` entry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeHostLog
open TcpLayerTopRecoverable

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The tagged entries of a size refusal's path reduction. -/
def sizeReductionTags (pair : Lookup.Pair Address) (time limit : Nat) (lost : Bool) (tx : Tx)
    (more : SendMore) (current : Option CongestionVars) : List (Tagged Msg) :=
  [⟨some pair, none, .entry (.sizeRefusal time limit)⟩,
      ⟨some pair, none, .entry (.wire (.pathMtuReduced time limit))⟩] ++
    (if lost then [⟨some pair, none, .entry (.sent tx more)⟩] else []) ++
    (current.toList.map (Entry.congestion time)).map (fun entry => ⟨none, none, .entry entry⟩)

theorem size_reduction_keeps_lifecycle (recordId time limit : Nat) (pair : Lookup.Pair Address)
    (lost : Bool) (tx : Tx) (more : SendMore) (current : Option CongestionVars) :
    let log := (sizeReductionTags pair time limit lost tx more current).map (HostEv.conn recordId)
    NoWireClose log ∧ NoActiveOpen log := by
  intro log
  constructor
  · apply NoWireClose.taggedList
    intro tag member t impossible
    cases lost <;> cases current <;> simp [sizeReductionTags] at member
    all_goals first
      | (rcases member with rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl | rfl <;> cases impossible)
  · apply NoActiveOpen.taggedList
    intro tag member t address bound peer impossible
    cases lost <;> cases current <;> simp [sizeReductionTags] at member
    all_goals first
      | (rcases member with rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl <;> cases impossible)
      | (rcases member with rfl | rfl | rfl | rfl <;> cases impossible)

theorem size_reduction_no_rtt_cleared (recordId time limit : Nat) (pair : Lookup.Pair Address)
    (lost : Bool) (tx : Tx) (more : SendMore) (current : Option CongestionVars) :
    NoRttClearLog ((sizeReductionTags pair time limit lost tx more current).map
      (HostEv.conn recordId)) := by
  apply NoRttClearLog.taggedList
  intro tag member t impossible
  cases lost <;> cases current <;> simp [sizeReductionTags] at member
  all_goals first
    | (rcases member with rfl | rfl <;> cases impossible)
    | (rcases member with rfl | rfl | rfl <;> cases impossible)
    | (rcases member with rfl | rfl | rfl | rfl <;> cases impossible)

end TcpLayerSizeRefusal
