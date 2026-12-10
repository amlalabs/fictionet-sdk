import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers

/-! # Work of expiry reads from their fixed costs

The report call still has an independent cost. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v6.timed_out {W : Nat}
  (hReport : ∀ host t cast invoking report,
    Bounded (fictionet_layer_ip.Counted.v6.report memoryMemoryInst host t cast invoking report) W)
