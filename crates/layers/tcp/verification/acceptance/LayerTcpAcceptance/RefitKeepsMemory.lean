import LayerTcpAcceptance.CallAnswersWrong
import LayerTcpAcceptance.SettleAnswersHold
import TcpLayer.Lemmas.Settle.RefitKeeps
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Answers.Open
import TcpLayer.Top.Join.PlacesAfter

/-! # A `Tcp::refit` that takes no memory

`keepsMemory` settles the place and answers `true`, and leaves the old memory in it. `CallAnswers` refuses it
(`kept_memory_refused`): after a `true` for memory without an octet, the next OPEN of the place must be refused for want
of resources, and this host opens it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpTop TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpHostAnswer)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- The place settles and keeps the memory it had; what came with the call is dropped. -/
def keepsMemory : Refit := fun mem s at_ _ => Tcp.settle mem s at_

/-- After a settlement answered `true` and no other call, the place has the memory that came with it. -/
theorem memory_of_settlement {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {c : TcpInit M Bf Rn Rw Ow}
    {l : List TcpSettleEv} {at_ : Usize} {sizes : RowPlaces}
    (kept : Kept (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle l
      (refitCrosses at_ sizes true)) :
    placeMemory mem c l at_ = sizes := by
  obtain ⟨⟨-, unreclaimed, -, opened⟩, -, above, up, -⟩ := kept
  have asked : ∀ a ∈ l.flatMap (settleForm (c.host mem) c.key c.cookieKey c.deviceMtu.val).above,
      a = .settle at_.val (some sizes) := fun a member => by
    rw [above] at member; simpa [tookAbove, tcpReadingWithSettle] using member
  have unasked a : a ∉ (project l).flatMap CallsEv.above := fun member => nomatch asked _ (base_above.mpr member)
  have unnamed nm : nm ∉ names (toHostLog (project l)) := fun named =>
    (opened nm named).elim (fun given => have ⟨a, asks, _⟩ := asked_of_nameGiven given; unasked a asks)
      fun gone => have ⟨a, asks⟩ := asked_of_givenUp gone (unreclaimed nm); unasked a asks
  have gives {e : TcpSettleEv} (member : e ∈ l) {slot : Nat} (cleared : e.cleared = some slot) :
      e.fitted at_.val = some sizes := by
    cases e with
    | settleClean | settleFlush =>
      cases asked _ (List.mem_flatMap.mpr ⟨_, member, .head _⟩)
      exact ite_eq_left rfl
    | _ => cases cleared
  obtain ⟨u, _, told, -, made⟩ := List.forall₂_cons_left_iff.mp up
  obtain rfl : u = .settled true := by cases u <;> cases told; rfl
  obtain ⟨e, member, answered⟩ := List.mem_flatMap.mp ((congrArg (TcpSettleUp.settled true ∈ ·) made).mpr (.head _))
  have cleared : ∃ slot, e.cleared = some slot := by
    cases e with
    | settleClean | settleFlush => exact ⟨_, rfl⟩
    | _ => simp [settleForm, tcpForm, openResolutionFormWithSettle, formWithSettle] at answered
  have place : nameRow (tcpNameId ⟨at_, 0#u64⟩) = at_.val := tcpNameId_row _
  refine placesAfter_given (l := []) (unnamed _) ⟨e, member, place ▸ gives member cleared.choose_spec⟩ ?_
  intro e member other fitted
  rw [place] at fitted
  exact Option.some.inj (fitted.symm.trans (gives member (cleared_of_fitted (by rw [fitted]; nofun))))

/-- A TCP host on `heapMem`. -/
abbrev HeapHost := Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec assemble.Run) (alloc.vec.Vec HeapRow) (alloc.vec.Vec Owed)

/-- A new host on vectors keeps the invariant with an empty log. -/
theorem heap_started {s : HeapHost}
    (made : startTcp heapMem heapInit = ok (some s)) :
    ∃ h, TcpTopInvPlus heapMem heap_laws (heapInit.host heapMem) heapInit.key heapInit.cookieKey
      heapInit.deviceMtu.val s [] h := by
  obtain ⟨o, again, start⟩ := gives_starts (laws := heap_laws) heap_counts heapInit
  obtain ⟨⟨-, h, base, -⟩, -⟩ := start s (Library.ok_inj (again.symm.trans made))
  exact ⟨h, base⟩

section

variable {s s' s'' : HeapHost}
  {row : HeapRow} {l : List (CallsEv Msg)} {h : List LayerEv} {octets : Slice U8} {answer : TcpHostAnswer}
  {read : List U8}

/-- While no settlement brought memory, the row of the first place has the memory that the host started with. -/
theorem heap_row_memory
    (inv : TcpTopInvPlus heapMem heap_laws (heapInit.host heapMem) heapInit.key heapInit.cookieKey
      heapInit.deviceMtu.val s l h)
    (slot : SlotSome heapMem s 0#usize row) :
    TcpLayerTopStart.placesOf heap_laws row = placeMemory heapMem heapInit [] 0#usize := by
  obtain ⟨_, _, ⟨rows, -⟩, -⟩ := inv.witness
  exact (rows.slot_wf _ _ slot).places.symm.trans (rows.ungiven_places _ _ slot _ (.inl rfl)).symm

/-- After a settlement of the first place of a new host, an OPEN of the place is named when the cleared row there has
memory, whichever that is. -/
theorem settled_place_opens {rows : alloc.vec.Vec HeapRow}
    (made : startTcp heapMem heapInit = ok (some s)) (run : Tcp.settle heapMem s 0#usize = ok (true, s'))
    (filled : ∀ {h l old}, TcpTopInvPlus heapMem heap_laws (heapInit.host heapMem) heapInit.key heapInit.cookieKey
        heapInit.deviceMtu.val s' l h → SlotSome heapMem s' 0#usize old →
      ∃ row, heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows 0#usize = ok (some row) ∧
        row.state = old.state ∧ row.reset = old.reset ∧ row.reports = old.reports ∧
        (TcpLayerTopStart.placesOf heap_laws row).HasMemory)
    (opened : inPlaceCall heapMem { s' with rows := rows } 0#u64 (.OpenPassive 0#usize 80#u16 .Any, octets) =
      ok ((answer, read), s'')) :
    ∃ who, answer = .Named who := by
  obtain ⟨_, base⟩ := heap_started made
  obtain ⟨_, _, es, run', -, -, adds, kept, fresh⟩ := TcpLayerSettle.settle_step 0#usize base
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans run')
  obtain ⟨old, slot, fresh⟩ := fresh rfl
  obtain ⟨row, found, state, reset, reports, memory⟩ := filled kept slot
  have clock := kept.toRel.clock_inv
  obtain ⟨_, _, names_, -⟩ := kept.toRel.witness
  have same {other} (there : heapMem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows 0#usize =
      ok (some other)) : other = row := Option.some.inj (Library.ok_inj (there.symm.trans found))
  have asked := in_place_call opened
  dsimp only at asked
  rw [stepped_eq] at asked
  let host : HeapHost := { s' with rows }
  cases (open_passive_says (s := { host with clock := effNow host 0#u64 }) heap_laws clock.owed_start_lt
    clock.owed_cap_ok asked).1.of_clock with
  | named => exact ⟨_, rfl⟩
  | listens there listens => rw [same there, state, fresh.state] at listens; cases listens
  | connected there four => rw [same there, state, fresh.state] at four; exact four.elim
  | stuck there owes => rw [same there] at owes; exact (owes (reset.trans fresh.reset)).elim
  | busy there no =>
    refine (no ⟨fun last => ?_, by rw [same there, reports, fresh.reports, conn.Reports.EMPTY_eq]⟩).elim
    obtain ⟨_, given⟩ := names_.gen_given (by rw [last]; decide)
    rw [toHostLog_append, adds.hostless] at given
    cases given
  | unfilled empty =>
    obtain ⟨_, has, is⟩ := TcpEffect.Tcp.has_memory_some (s := host) found
      (TcpLayerTopStart.memoryHas_placesOf heap_laws row)
    cases Library.ok_inj (empty.symm.trans has)
    exact nomatch is.mpr memory

end

/-- Memory without an octet. -/
abbrev noMemory : RowPlaces := ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

/-- A `Tcp::refit` that answers `true` for memory without an octet, and leaves a place that an OPEN gets, is not TCP. -/
theorem opens_without_memory_refused {refit : Refit}
    (settles : ∀ {s s' did replacement}, startTcp heapMem heapInit = ok (some s) →
      MemoryHas heapMem replacement.receive replacement.send replacement.early replacement.scoreboard noMemory →
      refit heapMem s 0#usize replacement = ok (did, s') → did = true ∧ ∀ {answer read s''},
        inPlaceCall heapMem s' 0#u64 (.OpenPassive 0#usize 80#u16 .Any, Slice.new U8) = ok ((answer, read), s'') →
        ∃ who, answer = .Named who) :
    ¬ CallAnswers tcpTakes Tcp.settle refit inPlaceCall := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim heapMem heap_laws heap_counts
  obtain ⟨s, _, made, -⟩ := heap_first_row
  obtain ⟨o, given, start⟩ := starts heapInit
  have start := start s (Library.ok_inj (given.symm.trans made))
  obtain ⟨meets, answers⟩ := meets heapMemoryOf heapInit
  have sized : SettleSized heapMem heapMemoryOf (some noMemory) :=
    ⟨_, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩
  obtain ⟨_, _, l, run, settled, -⟩ := meets.call 0#u64 (.inr (.inl (0#usize, some noMemory))) sized start
  obtain ⟨⟨did, s'⟩, settle, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, brought, has⟩ := sized
  obtain rfl := Option.some.inj brought
  obtain ⟨rfl, opens⟩ := settles made has settle
  obtain ⟨_, _, _, run, -⟩ := meets.call 0#u64 (.inl (.OpenPassive 0#usize 80#u16 .Any, Slice.new U8)) trivial settled
  obtain ⟨⟨⟨answer, read⟩, _⟩, opened, -⟩ := Library.bind_ok_inv run
  obtain ⟨who, rfl⟩ := opens opened
  have kept := meets.kept settled
  obtain ⟨cs, reads, -⟩ := kept.allowed.1.1.1.1
  obtain ⟨ring, -, holds, -⟩ := heap_laws.owed s'.owed
  refine (answers s' l _ settled 0#u64 (.OpenPassive 0#usize 80#u16 .Any) (Slice.new U8) _ _ _ trivial opened ring
    holds cs reads).2 .InsufficientResources (.room (.inl ?_))
  rw [memory_of_settlement (l := l) kept]
  rintro (more | more | more) <;> cases more

/-- A `Tcp::refit` that answers `true` and leaves the old memory in the place is not TCP. -/
theorem kept_memory_refused : ¬ CallAnswers tcpTakes Tcp.settle keepsMemory inPlaceCall :=
  opens_without_memory_refused fun {s s' did _} made _ settle => by
    obtain ⟨_, _, again, found⟩ := heap_first_row
    obtain rfl := Option.some.inj (Library.ok_inj (again.symm.trans made))
    obtain rfl : did = true := (new_place_settled tcp_settle_answers made found did s').1 settle
    refine ⟨rfl, settled_place_opens (rows := s'.rows) made settle fun inv slot =>
      ⟨_, slot.choose_spec.2.2, rfl, rfl, rfl, ?_⟩⟩
    rw [heap_row_memory inv slot]
    exact .inl heap_place_buffers.1

end TcpLayerAcceptance
