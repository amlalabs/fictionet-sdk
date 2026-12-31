import LayerTcpAcceptance.CallAnswers
import LayerTcpAcceptance.SettleAnswersWrong
import TcpProtoSpec.TcpAuditR3Witnesses.Core

/-! # Answers that `CallAnswers` refuses

A host that refuses every OPEN (`refused_opens_refused`) or every CLOSE (`refused_closes_refused`), a RECEIVE that gives
fewer octets than are ready (`short_receive_refused`), and a SEND refused while its buffer has room
(`send_with_room_refusal_refused`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpError)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- Every OPEN is refused for want of resources; the other calls run. -/
def refusesOpens : Caller := fun mem s now asked =>
  match asked.1 with
  | .OpenActive .. | .OpenPassive .. => ok ((.Refused .InsufficientResources, []), s)
  | _ => inPlaceCall mem s now asked

/-- Every CLOSE is refused for want of resources; the other calls run. -/
def refusesCloses : Caller := fun mem s now asked =>
  match asked.1 with
  | .Close _ => ok ((.Refused .InsufficientResources, []), s)
  | _ => inPlaceCall mem s now asked

private theorem no_names : names (toHostLog (project [])) = [] := rfl

/-- The one place of `heapInit` has buffers with room. -/
theorem heap_place_buffers :
    (placeMemory heapMem heapInit [] 0#usize).receive_bytes > 0#usize ∧
      (placeMemory heapMem heapInit [] 0#usize).send_bytes > 0#usize := by
  have sized (b : alloc.vec.Vec U8) (read : heapMem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref b = ok buffer4096) :
      Slice.len ((bufLaw heap_laws).view b) > 0#usize := by
    rw [← Library.ok_inj (read.symm.trans ((bufLaw heap_laws).as_ref _)), buffer4096_len]
    decide
  have places : placeMemory heapMem heapInit [] 0#usize = TcpLayerTopStart.placesOf heap_laws heapRow := by
    change rowPlaces heapMem heapArenas.rows (nameRow (tcpNameId ⟨0#usize, 0#u64⟩)) = _
    rw [tcpNameId_row]
    exact TcpLayerTopStart.rowPlaces_of_read heap_laws heapArenas_row
  rw [places]
  exact ⟨sized heapRow.recv_buffer.storage rfl, sized heapRow.send_buffer.storage rfl⟩

/-- A new host with a free place must open it, so one that refuses every OPEN is not TCP. -/
theorem refused_opens_refused : ¬ CallAnswers tcpTakes Tcp.settle Tcp.refit refusesOpens := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim heapMem heap_laws heap_counts
  obtain ⟨s, row, made, found⟩ := heap_first_row
  obtain ⟨o, given, start⟩ := starts heapInit
  have start := start s (Library.ok_inj (given.symm.trans made))
  obtain ⟨cs, reads⟩ := reads_nil heapMem heapInit
  obtain ⟨ring, -, holds, -⟩ := heap_laws.owed s.owed
  have cause : PassiveCause cs (placeMemory heapMem heapInit [] 0#usize) ring.val.length [] 0 .InsufficientResources :=
    (meets heapMemoryOf heapInit).2 s [] [] start 0#u64 (.OpenPassive 0#usize 80#u16 .Any) (Slice.new U8)
      (.Refused .InsufficientResources) [] s trivial rfl ring holds cs reads
  cases cause with
  | room no =>
    rcases no with empty | waits | ⟨nm, inside, -⟩
    · exact empty (.inl heap_place_buffers.1)
    · obtain ⟨reports, none_, r, inside, -⟩ := waits
      obtain rfl : reports = [] := (Option.some.inj none_).symm
      cases inside
    · rw [no_names] at inside; cases inside
  | reset stuck =>
    obtain ⟨owed, none_, ⟨r, inside, -⟩, -⟩ := stuck
    obtain rfl : owed = OwedState.empty := (Option.some.inj none_).symm
    cases inside

/-- A name the host never gave is no connection, and no other error says so. -/
theorem refused_closes_refused : ¬ CallAnswers tcpTakes Tcp.settle Tcp.refit refusesCloses := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨cs, reads⟩ := reads_nil topMem topInit
  have answered := (meets topMemoryOf topInit).2 topHost [] [] start 0#u64
    (.Close { row := 0#usize, generation := 1#u64 }) (Slice.new U8) (.Refused .InsufficientResources)
    [] topHost trivial rfl (sl1 owedRst) rfl cs reads
  have gone := answered.1 fun ⟨⟨x, inside, _⟩, _⟩ => nomatch inside
  cases gone

/-! ## RECEIVE on written-out logs

A connection takes two octets, acknowledges them and does not read them. -/

section Receive

open TcpAuditR3Witnesses

private def twoReady : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none), .sent openSyn sMore, .received peerSynAck rMore,
    .sent synAckAck sMore, .received (mkRx 15 5001 1001 fAck 5001 (data := [65, 66])) rMore,
    .sent (mkTx 16 1001 5003 fAck) sMore]

private theorem two_ready : ready agreed twoReady = 2 := by decide +kernel

/-- What is ready must be given, up to the count. -/
theorem receive_gives_the_octets_ready : ReceiveAnswer agreed twoReady 5 (.Received 2#usize) .connected ∧
    ReceiveAnswer agreed twoReady 1 (.Received 1#usize) .connected := by
  constructor <;> simp only [ReceiveAnswer, two_ready] <;> exact ⟨_, rfl, rfl⟩

/-- A RECEIVE that gives fewer, that gives none, or that refuses, is refused. -/
theorem short_receive_refused :
    ¬ ReceiveAnswer agreed twoReady 5 (.Received 1#usize) .connected ∧
    ¬ ReceiveAnswer agreed twoReady 5 (.Received 0#usize) .connected ∧
    ∀ why, ¬ ReceiveAnswer agreed twoReady 5 (.Refused why) .connected := by
  simp only [ReceiveAnswer, two_ready]
  refine ⟨?_, ?_, fun why => ?_⟩ <;> rintro ⟨n, same, count⟩
  · cases same; exact absurd count (by decide)
  · cases same; exact absurd count (by decide)
  · cases same

/-- A SEND of ten octets into an empty buffer of 512 is taken: "insufficient resources" is refused. -/
theorem send_with_room_refusal_refused :
    ¬ SendAnswer 512 agreed twoReady 10 (.Refused .InsufficientResources) .connected ∧
    SendAnswer 512 agreed twoReady 10 .Taken .connected := by
  have open_ : twoReady.any Entry.closeCall = false := by decide +kernel
  have acked : ackedStreamOffset agreed (proj twoReady) = 0 := by decide +kernel
  have none_ : written twoReady = 0 := by decide +kernel
  simp only [SendAnswer, open_, acked, none_]
  refine ⟨?_, .inl ⟨trivial, by decide⟩⟩
  rintro (⟨other, -⟩ | ⟨-, full | spent⟩)
  · cases other
  · exact absurd full (by decide)
  · exact absurd spent (by decide)

end Receive

end TcpLayerAcceptance
