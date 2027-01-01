import LayerTcpAcceptance.RefitKeepsMemory

/-! # A `Tcp::refit` that takes one buffer and keeps the other

`keepsSend` leaves the old send buffer in the place and `keepsReceive` the old receive buffer; the rest is the memory
that came with the call. `CallAnswers` refuses both (`kept_send_buffer_refused`, `kept_receive_buffer_refused`): after a
`true` for memory without an octet the next OPEN must be refused, and a place with either buffer opens.

For memory of any size the text ties each buffer by itself: a SEND that is taken fits the send buffer
(`taken_send_fits`), and the window that a connection opens again tells its receive buffer (`window_tells_buffer` in
`WrongSizes.lean`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- What a wrong `Tcp::refit` puts in the place, from the row that is there and the memory that came. -/
abbrev Keeps := ∀ {Bf Rn : Type}, conn.Conn Bf Rn → memory.RowMemory Bf Rn → memory.RowMemory Bf Rn

/-- `Tcp::refit` with what `keeps` makes of the memory that came. -/
def refitKeeping (keeps : Keeps) : Refit := fun mem s at_ replacement => do
  let found ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_
  match found with
  | some row => Tcp.refit mem s at_ (keeps row replacement)
  | none => Tcp.refit mem s at_ replacement

/-- The place gets the new receive buffer and keeps its send buffer. -/
def keepsSend : Refit := refitKeeping fun row replacement => { replacement with send := row.send_buffer.storage }

/-- The place gets the new send buffer and keeps its receive buffer. -/
def keepsReceive : Refit := refitKeeping fun row replacement => { replacement with receive := row.recv_buffer.storage }

/-- The first place of a new host on vectors, settled with memory that has an octet, is opened. -/
theorem refitted_place_opens
    {s s' s'' : HeapHost}
    {replacement : memory.RowMemory (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)} {sizes : RowPlaces}
    {octets : Slice U8} {answer : TcpHostAnswer} {read : List U8} (made : startTcp heapMem heapInit = ok (some s))
    (has : MemoryHas heapMem replacement.receive replacement.send replacement.early replacement.scoreboard sizes)
    (memory : sizes.HasMemory) (run : Tcp.refit heapMem s 0#usize replacement = ok (true, s'))
    (opened : inPlaceCall heapMem s' 0#u64 (.OpenPassive 0#usize 80#u16 .Any, octets) = ok ((answer, read), s'')) :
    ∃ who, answer = .Named who := by
  have ⟨⟨_, readReceive, _⟩, ⟨_, readSend, _⟩, _⟩ := has
  cases TcpEffect.Tcp.refit_cases readReceive readSend run with
  | settled _ settle placed =>
    cases placed
    all_goals
      rename_i select
      refine settled_place_opens made settle (fun _ slot => ?_) opened
      obtain ⟨_, _, found, select'⟩ := heap_laws.rows.1 _ 0#usize
      cases Library.ok_inj (slot.choose_spec.2.2.symm.trans found)
      cases Library.ok_inj (select.symm.trans select')
    refine ⟨_, ((heap_laws.rows.2.1 _ _ _ _ select _).2 0#usize).trans (ite_eq_left rfl), rfl, rfl, rfl, ?_⟩
    rwa [← MemoryHas.eq_placesOf heap_laws
      (by simpa only [TcpEffect.withMemory, TcpEffect.onStorage_storage] using has)]
  | rested _ found rests _ =>
    obtain ⟨_, inv⟩ := heap_started made
    obtain ⟨_, _, rows, -⟩ := inv.witness
    obtain ⟨_, active, -⟩ := active_of_open rows.1
      (TcpLayerTopDataUserHelpers.slotSome_of_row_some heap_laws ⟨_, heap_count _⟩ found)
      fun shut => nomatch rests.2.symm.trans shut
    cases active.in_names

/-- A `Tcp::refit` that keeps a part of the old memory that has an octet is not TCP. -/
private theorem kept_part_refused (keeps : Keeps)
    (part : ∀ {row : HeapRow} {replacement : memory.RowMemory (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run)},
      let old := TcpLayerTopStart.placesOf heap_laws row
      old.receive_bytes > 0#usize → old.send_bytes > 0#usize → BuffersFit (some old) →
      MemoryHas heapMem replacement.receive replacement.send replacement.early replacement.scoreboard noMemory →
      let put := keeps row replacement
      ∃ sizes, MemoryHas heapMem put.receive put.send put.early put.scoreboard sizes ∧ sizes.HasMemory ∧
        BuffersFit (some sizes)) :
    ¬ CallAnswers tcpTakes Tcp.settle (refitKeeping keeps) inPlaceCall :=
  opens_without_memory_refused fun {s s' did _} made empty run => by
    obtain ⟨_, row, again, found⟩ := heap_first_row
    obtain rfl := Option.some.inj (Library.ok_inj (again.symm.trans made))
    simp only [refitKeeping, found, bind_ok] at run
    obtain ⟨_, inv⟩ := heap_started made
    have slot := TcpLayerTopDataUserHelpers.slotSome_of_row_some heap_laws ⟨_, heap_count _⟩ found
    obtain ⟨_, _, ⟨rows, -⟩, -⟩ := inv.witness
    have buffers := heap_place_buffers
    rw [← heap_row_memory inv slot] at buffers
    obtain ⟨sizes, has, memory, fits⟩ := part buffers.1 buffers.2
      (rows.slot_wf _ _ slot).stored.fits empty
    obtain rfl : did = true := (new_place_settled tcp_settle_answers made found did s').2 _ sizes has fits run
    exact ⟨rfl, refitted_place_opens made has memory run⟩

/-- A `Tcp::refit` that takes the new receive buffer and keeps the old send buffer is not TCP. -/
theorem kept_send_buffer_refused : ¬ CallAnswers tcpTakes Tcp.settle keepsSend inPlaceCall :=
  kept_part_refused _ fun {row _} _ send fits new =>
    ⟨{ noMemory with send_bytes := (TcpLayerTopStart.placesOf heap_laws row).send_bytes },
      ⟨new.1, (TcpLayerTopStart.memoryHas_placesOf heap_laws row).2.1, new.2.2⟩, .inr (.inl send), Nat.zero_le _, fits.2⟩

/-- A `Tcp::refit` that takes the new send buffer and keeps the old receive buffer is not TCP. -/
theorem kept_receive_buffer_refused : ¬ CallAnswers tcpTakes Tcp.settle keepsReceive inPlaceCall :=
  kept_part_refused _ fun {row _} receive _ fits new =>
    ⟨{ noMemory with receive_bytes := (TcpLayerTopStart.placesOf heap_laws row).receive_bytes },
      ⟨(TcpLayerTopStart.memoryHas_placesOf heap_laws row).1, new.2⟩, .inl receive, fits.1, Nat.zero_le _⟩

/-- A SEND that is taken is no longer than the send buffer of the connection. -/
theorem taken_send_fits {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {c : TcpInit M Bf Rn Rw Ow}
    {l : List TcpSettleEv} {cs : Nat → List (Inc Msg)} {ring : Nat} {now : U64} {who : TcpName} {count : Usize}
    {urgent : Bool} {octets : Slice U8}
    (answered : AnswerOk mem c l cs ring now (.SendWritten who count urgent, octets) .Taken) :
    octets.length ≤ sendOctets mem c l (tcpNameId who) := by
  by_cases held : NameHeld l (tcpNameId who)
  · obtain ⟨last, -, sent⟩ := answered.2 held
    simp only [NamedAnswer] at sent
    cases stands : standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who)) <;> rw [stands] at sent
    · cases sent
    · cases sent
    · simp only [SendAnswer] at sent
      split at sent
      · cases sent
      · rcases sent with ⟨-, fits⟩ | ⟨refused, -⟩
        · omega
        · cases refused
  · cases answered.1 held

end TcpLayerAcceptance
