import TcpLayer.Top.Calls.EmptyOwedCalls
import TcpLayer.Top.Wake.ErroredRows

/-! # An ICMP error puts nothing off and owes no reset

Unless it reports a path MTU it keeps a quiet row quiet, the far ends of the rows, and what is owed after a quiet
point. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock TcpLayerTopEmptyOwed
open DatagramsEffect (TellsNoMtu)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {mid s next : Tcp M Bf Rn Rw Ow} {t : Nat}
  {nm : TcpName} {P : fictionet_proto_tcp.segment.Network → U8 → Prop} {now : U64} {protocol : U8} {answer}
  {e : fictionet_interface_datagrams.Errored (Slice U8)}

theorem QuietUnput.of_error (laws : TcpStorageLaws mem) (quiet : QuietUnput mem t nm s) (by_ : callTime now ≤ t)
    (tells : TellsNoMtu e)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) : QuietUnput mem t nm next := by
  obtain ⟨rows, rest⟩ := Errored.of_arrive laws tells run
  rw [stepped_eq] at rows rest
  refine ⟨by rw [rest]; exact (effNow_val s now).trans_le (Nat.max_le.mpr ⟨by_, quiet.1⟩), fun row slot gen open_ => ?_⟩
  obtain ⟨old, prior, errored⟩ := rows.back nm.row row slot
  obtain ⟨owes, clear, wake⟩ := quiet.2 old prior (errored.generation.symm.trans gen) (errored.open_ open_)
  refine ⟨(errored.owes.resolve_right fun closed => open_ closed.1).trans owes, errored.mark open_ clear, ?_⟩
  rcases errored.timers with ⟨same, -⟩ | ⟨none_, -⟩
  · exact same ▸ wake
  · rw [none_, conn.Timers.NONE_eq]
    change t < seq.FAR.val
    rw [seq.FAR_val_max]
    exact wake.trans_le (Nat.le_of_lt_succ (old.incarnation.timers.wake.hBounds.trans_eq (by rw [U64.max_eq]; rfl)))

theorem SameRowEnds.of_error (laws : TcpStorageLaws mem) (tells : TellsNoMtu e)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) : SameRowEnds mem nm s next := by
  have rows := (Errored.of_arrive laws tells run).rows
  rw [stepped_eq] at rows
  intro row slot gen paired
  obtain ⟨old, prior, errored⟩ := rows.back nm.row row slot
  obtain ⟨paired, ends, tos⟩ := errored.ends paired
  exact ⟨old, prior, errored.generation.symm.trans gen, paired, ends, tos⟩

theorem OwedFromPutOff.of_error (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s) (by_ : callTime now ≤ t)
    (tells : TellsNoMtu e) (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) :
    OwedFromPutOff mem t P mid next := by
  obtain ⟨rows, rest⟩ := Errored.of_arrive laws tells run
  have clocked := kept_of_stepped kept by_
  exact ⟨kept.early, by rw [rest]; exact clocked.clock, counted_of_sameCount clocked rows.count,
    openRows_step kept (fun _ => .of_error laws tells run) (fun _ quiet => quiet.of_error laws by_ tells run),
    rowResets_of_rowsRel clocked rows fun _ _ _ errored => .inl errored.reset, by rw [rest]; exact clocked.ring⟩

end TcpTop
