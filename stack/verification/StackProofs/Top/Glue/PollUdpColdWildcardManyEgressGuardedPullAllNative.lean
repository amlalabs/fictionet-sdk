import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRunNative
import UdpLayer.Inv.Sim

/-! # Every native read of `UdpSockets.pull_all`

`UdpPullAllReads` lists the pulls of one drain in native order, each with its
answer and the state it left, and ends with the read that found nothing. Its
stop rule is the native one: with one row the drain ends at the first
`Nothing`, and with several at the first `Nothing` that leaves `turn` where it
was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- The pulls of a drain from `u` to `out` before its last one, with the state
each left. `last` is the read that answered `Nothing`. `single` is whether the
table has one row. -/
inductive UdpPullAllReads (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64)
    (single : Bool) : UdpState → List (layer.Pulled Ab × UdpState) → UdpState → Prop
  | last {u out : UdpState} (read : (udpLayerTakes mem).pull u now = ok (.Nothing, out))
      (stop : single = true ∨ out.turn = u.turn) : UdpPullAllReads mem now single u [] out
  | step {u mid out : UdpState} {p : layer.Pulled Ab} {reads : List (layer.Pulled Ab × UdpState)}
      (read : (udpLayerTakes mem).pull u now = ok (p, mid))
      (more : p ≠ .Nothing ∨ (single = false ∧ mid.turn ≠ u.turn))
      (rest : UdpPullAllReads mem now single mid reads out) :
      UdpPullAllReads mem now single u ((p, mid) :: reads) out

/-- The reports of a list of answers, in order. -/
def udpPullReports (answers : List (layer.Pulled Ab)) : List Ab :=
  answers.filterMap fun p => match p with | .Up report => some report | _ => none

/-- What a drain loop has shown about its result: the reads it made, and the notes it took of
their reports. -/
private abbrev Drained (udp : sockets.UdpMemory UM UE U P Rows Addr) (now : U64) (single : Bool)
    (s out : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  ∃ reads, UdpPullAllReads udp.fictionet_layer_udpmemoryMemoryInst now single s.udp reads out.udp ∧
    UdpSetAfter udp s out out.udp (udpPullReports (reads.map Prod.fst))

private theorem Drained.last {udp : sockets.UdpMemory UM UE U P Rows Addr} {now : U64} {single : Bool}
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (false, out))
    (stop : single = true ∨ out.udp.turn = s.udp.turn) : Drained udp now single s out := by
  obtain ⟨p, read, idle, noted⟩ := pull_once_inv once
  cases p with
  | Nothing => exact ⟨[], .last read stop, noted⟩
  | _ => cases idle

private theorem Drained.step {udp : sockets.UdpMemory UM UE U P Rows Addr} {now : U64} {single b : Bool}
    {s mid out : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (once : sockets.udp.UdpSockets.pull_once udp s now = ok (b, mid))
    (more : b = true ∨ (single = false ∧ mid.udp.turn ≠ s.udp.turn)) (rest : Drained udp now single mid out) :
    Drained udp now single s out := by
  obtain ⟨p, read, idle, noted⟩ := pull_once_inv once
  obtain ⟨reads, rest, others⟩ := rest
  refine ⟨(p, mid.udp) :: reads, .step read (more.imp_left ?_) rest, ?_⟩
  · rintro rfl rfl
    cases idle
  · cases p <;> exact noted.trans others

/-- What native `pull_all` read. On one row whose first entry may go, native code
leaves the last read out: `last` is then the answer it would give, and it leaves
the state as it was. The entries take one note for each refusal among the reports. -/
theorem udp_pull_all_reads (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok (handed, out)) :
    ∃ (rows : Usize) (reads : List (layer.Pulled Ab × UdpState)),
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows =
        ok rows ∧
      UdpPullAllReads udp.fictionet_layer_udpmemoryMemoryInst now (decide (rows = 1#usize)) s.udp reads out.udp ∧
      UdpSetAfter udp s out out.udp (udpPullReports (reads.map Prod.fst)) := by
  obtain ⟨rows, count, taken⟩ := StackEffect.udpSockets_pull_all_taken run
  suffices Drained udp now (decide (rows = 1#usize)) s out from
    let ⟨reads, done, noted⟩ := this; ⟨rows, reads, count, done, noted⟩
  clear run count
  generalize false = had at taken
  induction taken with
  | last once stop => exact .last once stop
  | up once _ ih => exact .step once (.inl rfl) ih
  | passed once several moved _ ih => exact .step once (.inr ⟨several, moved⟩) ih

#print axioms udp_pull_all_reads

end StackGlue.Poll
