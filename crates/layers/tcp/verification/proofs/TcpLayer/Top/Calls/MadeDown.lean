import RfcFormTcpCalls.OwedResets

/-! # A segment on record was handed down

`sent_made_down`: the event that puts a segment on the record of a connection hands it down, unless it is a reset that
waits (`CallsEv.OwesReset`). -/

open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {log : List (CallsEv Message)}

/-- What is on the host's record was put there by one event of the log. -/
theorem of_toHostLog_mem {x : HostEv Message} (there : x ∈ toHostLog log) : ∃ e ∈ log, x ∈ toHostLog [e] := by
  induction log with
  | nil => cases there
  | cons e rest ih =>
    rw [← List.singleton_append, toHostLog_append] at there
    rcases List.mem_append.mp there with here | later
    · exact ⟨e, .head _, here⟩
    · exact (ih later).imp fun _ found => ⟨.tail _ found.1, found.2⟩

/-- **A segment on the record of a connection, but a reset, was handed down.** -/
theorem sent_made_down (owes : OwedResets log) {nm : Nat} {x : Tagged Message} (there : .conn nm x ∈ toHostLog log)
    {tx : Tx} {more : SendMore} (sent : x.ev = .entry (.sent tx more)) (plain : tx.seg.header.flags.rst = false)
    {pair : Lookup.Pair Address} (ends : x.pair = some pair) :
    ∃ e ∈ log, ∃ src dst bytes ect df more, .conn src dst (.segment bytes ect df more) ∈ e.down := by
  obtain ⟨e, inside, gives⟩ := of_toHostLog_mem there
  have owes := owes e inside
  refine ⟨e, inside, ?_⟩
  obtain ⟨_, _, ev⟩ := x
  cases sent; cases ends
  cases e with
  | host e => cases List.mem_singleton.mp gives; exact ⟨_, _, _, _, _, _, List.mem_singleton_self _⟩
  | unsentSeg | pathLimited => exact ⟨_, _, _, _, _, _, List.mem_singleton_self _⟩
  | _ => simp_all [toHostLog, CallsEv.OwesReset]

end TcpTop
