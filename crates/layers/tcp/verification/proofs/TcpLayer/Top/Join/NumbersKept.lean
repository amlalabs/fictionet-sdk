import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.SettleOthers
import TcpLayer.Top.Join.SettleRel

/-! # A host call changes who holds no row but the one it opens or releases

A settlement writes generation 0; an OPEN that is answered with a name writes that name's on the row it
was asked for; no other call of the host writes one. A RELEASE leaves its row released, an OPEN and a
settlement leave theirs not released, and no other call changes that.

`RowsHeldBut mem opens before after`: outside the places `opens`, a row after the step is held as it was
(`HeldAs`). `NumbersKept` says less: it has the generation it had, or 0. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {before after : Tcp M Bf Rn Rw Ow}
  {opens : Usize → Prop}
  {sizes : Option RowPlaces}

def NumbersKept (mem : memory.Memory M Bf Rn Rw Ow) (opens : Usize → Prop) (before after : Tcp M Bf Rn Rw Ow) :
    Prop :=
  ∀ i row, SlotSome mem after i row → ¬ opens i →
    row.generation = 0#u64 ∨ ∃ old, SlotSome mem before i old ∧ row.generation = old.generation

/-- Outside the places `opens`, a row after the step is held as it was. -/
def RowsHeldBut (mem : memory.Memory M Bf Rn Rw Ow) (opens : Usize → Prop) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row → ¬ opens i → ∃ old, SlotSome mem before i old ∧ HeldAs old row

theorem RowsHeldBut.kept (step : RowsHeldBut mem opens before after) : NumbersKept mem opens before after :=
  fun i row slot other => .inr ((step i row slot other).imp fun _ found => ⟨found.1, found.2.generation⟩)

theorem RowsHeldBut.trans {a b c : Tcp M Bf Rn Rw Ow} (first : RowsHeldBut mem opens a b)
    (second : RowsHeldBut mem opens b c) : RowsHeldBut mem opens a c := fun i row slot other => by
  obtain ⟨mid, held, late⟩ := second i row slot other
  exact (first i mid held other).imp fun _ found => ⟨found.1, found.2.trans late⟩

theorem HoldersKept.heldBut (step : HoldersKept mem before after) : RowsHeldBut mem opens before after :=
  fun i row slot _ => step.back i row slot

theorem RowsKeptBut.heldBut {at_ : Usize} (others : RowsKeptBut mem at_ before after) (asked : opens at_) :
    RowsHeldBut mem opens before after := fun i row slot other =>
  (others.back i row (fun here => other (here ▸ asked)) slot).imp fun _ found => ⟨found.1, found.2.toHeldAs⟩

theorem HoldersKept.numbers (step : HoldersKept mem before after) : NumbersKept mem opens before after :=
  step.heldBut.kept

theorem NumbersKept.trans {a b c : Tcp M Bf Rn Rw Ow} (first : NumbersKept mem opens a b)
    (second : NumbersKept mem opens b c) : NumbersKept mem opens a c := fun i row slot other => by
  rcases second i row slot other with none_ | ⟨mid, held, same⟩
  · exact .inl none_
  · rw [same]; exact first i mid held other

/-- A place that had generation 0 has it after the step. -/
theorem NumbersKept.zero (step : NumbersKept mem opens before after) {i : Usize} (other : ¬ opens i)
    (zero : ∀ old, SlotSome mem before i old → old.generation = 0#u64) {row : conn.Conn Bf Rn}
    (slot : SlotSome mem after i row) : row.generation = 0#u64 := by
  rcases step i row slot other with none_ | ⟨old, held, same⟩
  · exact none_
  · rw [same]; exact zero old held

/-! ## A settlement -/

/-- A settlement leaves every other place, and its own where it let nothing go. A place it cleared has
generation 0, and one that rests and got memory keeps its generation. -/
theorem settle_held (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    RowsHeldBut mem (fun i => did = true ∧ i = at_) before after ∧
      (did = true → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64 ∨
        sizes.isSome ∧ ∃ old, SlotSome mem before at_ old ∧ HeldAs old row) := by
  -- Where the table has no count, no place holds a row after the step.
  have held : ∀ {i row}, SlotSome mem after i row →
      (did = false ∧ after = before) ∨ (did = true ∧ Cleared mem at_ before after) ∨
        sizes.isSome ∧ HoldersKept mem before after := fun slot => by
    obtain ⟨n, count, _⟩ := slot
    rcases settle_rows laws ⟨n, (TcpTop.settle_others laws run).count.symm.trans count⟩ run with
      ⟨no, same, _⟩ | ⟨yes, cleared, _⟩ | ⟨-, given, -, step⟩
    · exact .inl ⟨no, same⟩
    · exact .inr (.inl ⟨yes, cleared⟩)
    · exact .inr (.inr ⟨given, step.kept.holders⟩)
  refine ⟨fun i row slot other => ?_, fun yes row slot => ?_⟩
  · rcases held slot with ⟨_, rfl⟩ | ⟨yes, cleared⟩ | ⟨-, kept⟩
    · exact ⟨row, slot, .refl row⟩
    · exact cleared.others.heldBut (opens := fun i => did = true ∧ i = at_) ⟨yes, rfl⟩ i row slot other
    · exact kept.back i row slot
  · rcases held slot with ⟨no, _⟩ | ⟨_, cleared⟩ | ⟨given, kept⟩
    · rw [no] at yes; cases yes
    · exact .inl (cleared.fresh row slot).1
    · exact .inr ⟨given, kept.back at_ row slot⟩

/-- What `settle_held` says of the generations, where the settled place may be any. Without memory
a settlement only clears. -/
theorem settle_numbers (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : settleWith mem memoryOf before at_ sizes = ok (did, after)) :
    NumbersKept mem opens before after ∧
      (did = true → sizes = none → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64) := by
  obtain ⟨others, own⟩ := settle_held laws run
  refine ⟨fun i row slot _ => ?_, fun yes none_ row slot => (own yes row slot).resolve_right fun some_ => ?_⟩
  by_cases settled : did = true ∧ i = at_
  · obtain ⟨yes, rfl⟩ := settled
    exact (own yes row slot).imp_right fun ⟨_, old, prior, same⟩ => ⟨old, prior, same.generation⟩
  · exact .inr ((others i row slot settled).imp fun _ found => ⟨found.1, found.2.generation⟩)
  · rw [none_] at some_; exact nomatch some_.1

/-! ## A call -/

private theorem RowsHeldBut.of_callRows {at_ : Usize} {call answer} (rows : CallRows mem before after call answer)
    (opening : ∀ who, call ≠ .Release who) (named : ∀ who, answer = .Named who → who.row = at_)
    (asked : ∀ who, answer = .Named who → opens at_) : RowsHeldBut mem opens before after := by
  cases rows with
  | kept rows => exact rows.holders.heldBut
  | opened answered _ others =>
    obtain rfl := named _ answered
    exact others.heldBut (asked _ answered)
  | released asked => exact absurd asked (opening _)

private theorem named_row {at_ : Usize} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (answers : (∃ g, answer = .Named { row := at_, generation := g }) ∨ ∃ e, answer = .Refused e) :
    ∀ who, answer = .Named who → who.row = at_ := by
  rintro _ rfl
  rcases answers with ⟨_, ⟨⟩⟩ | ⟨_, ⟨⟩⟩
  rfl

theorem RowsHeldBut.of_host_call (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {call answer} (run : Tcp.host_call mem before now call = ok (answer, after))
    (asked : ∀ row, holderRow call = some row → (∃ who, answer = .Named who) ∨ answer = .Taken → opens row) :
    RowsHeldBut mem opens before after := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have counted' : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok n := by
    rw [(step_clock_rows clock).1]; exact counted
  refine (rowsKept_step_clock clock).holders.heldBut.trans ?_
  cases call with
  | OpenActive row here port there remote =>
    dsimp only at run
    exact .of_callRows (call := .OpenActive row here port there remote) (callRows_host_open_active laws counted' run)
      nofun (named_row (TcpTop.host_open_active_answer run)) (fun who said => asked row rfl (.inl ⟨who, said⟩))
  | OpenPassive row port bound =>
    dsimp only at run
    exact .of_callRows (call := .OpenPassive row port bound) (callRows_host_open_passive laws counted' run)
      nofun (named_row (TcpTop.host_open_passive_answer run)) (fun who said => asked row rfl (.inl ⟨who, said⟩))
  | SendWritten => dsimp only at run; exact (rowsKept_host_send laws run).holders.heldBut
  | ReceiveRead => dsimp only at run; exact (rowsTaken_host_receive laws run).holders.heldBut
  | Close => dsimp only at run; exact (rowsKept_host_close laws run).holders.heldBut
  | Abort => dsimp only at run; exact (rowsKept_host_abort laws run).1.holders.heldBut
  | Set => dsimp only at run; exact (rowsKept_host_set laws run).holders.heldBut
  | Status =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (HoldersKept.refl _).heldBut
  | Release who =>
    dsimp only at run
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases (TcpEffect.named_mut_effect mem clocked who o restore).mp named with
    | missing select =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_vacant laws select rfl).holders.heldBut
    | stale select _ =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_same_back laws select rfl).holders.heldBut
    | live select _ =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKeptBut.of_write laws select rfl).heldBut (asked _ rfl (.inr rfl))

/-- A SEND keeps who holds each row, whether the table has a count or not. -/
private theorem sent_holds (laws : TcpStorageLaws mem) {now : U64} {who count urgent answer}
    (run : Tcp.host_call mem before now (.SendWritten who count urgent) = ok (answer, after)) :
    RowsHeldBut mem opens before after := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  exact (rowsKept_step_clock clock).holders.heldBut.trans (rowsKept_host_send laws run).holders.heldBut

theorem RowsHeldBut.of_call (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now question = ok (answer, after))
    (within : NumbersWithin opens question answer) : RowsHeldBut mem opens before after := by
  match question with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact fun i row slot other => (settle_held laws settle).1 i row slot fun ⟨did, is⟩ => other (by subst did is; exact within)
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RunsKept.of_pull laws pull).holders.heldBut
  | .inl (call, data) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    cases call <;> dsimp only at inner
    case SendWritten =>
      obtain ⟨⟨room, back⟩, roomRun, inner⟩ := Library.bind_ok_inv inner
      simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      have written := rowsKept_send_room laws roomRun
      refine RowsHeldBut.trans (RowsKept.holders (opens := fun _ => False) ?_).heldBut (sent_holds laws host)
      split <;> exact written _
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨said, rfl⟩ := Library.ok_pair_inj inner
      cases said
      exact .of_host_call laws counted host fun row same said => by
        rcases said with ⟨_, rfl⟩ | rfl <;> exact within row same
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨said, rfl⟩ := Library.ok_pair_inj inner
      cases said
      exact .of_host_call laws counted host fun row same said => by
        rcases said with ⟨_, rfl⟩ | rfl <;> exact within row same

/-- The row an OPEN was answered for has the generation of the name it was given, which is not 0, and is not
released. -/
theorem opened_number (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {call} {data : Slice U8} {who : fictionet_interface_streams.tcp.TcpName} {octets : List U8}
    (run : TcpProtoSpec.HostCalls.inPlaceCall mem before now (call, data) = ok ((.Named who, octets), after))
    (opening : opensCall call = true) {row : conn.Conn Bf Rn} (slot : SlotSome mem after who.row row) :
    row.generation = who.generation ∧ who.generation ≠ 0#u64 ∧ row.orphaned = false := by
  cases callRows_in_place laws counted run with
  | kept _ unnamed => exact (unnamed opening who rfl).elim
  | opened answered later _ there holder =>
    cases answered
    obtain rfl := SlotSome.unique slot there
    exact ⟨UScalar.eq_of_val_eq (congrArg (·.1) holder),
      fun zero => (nomatch later.symm.trans (congrArg UScalar.val zero)), congrArg (·.2.2) holder⟩
  | released _ answered => cases answered

/-! ## The generations alone -/

/-- The answers after which each row has the generation it had: no name was given and no place settled. -/
def GivesNoNumber : TcpSettleAnswer → Prop
  | .inl (.Named _, _) | .inr (.inl true) => False
  | _ => True

/-- So a RELEASE too leaves the generations as they were. -/
theorem call_keeps_generation (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now question = ok (answer, after))
    (none_ : GivesNoNumber answer) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem after i row) :
    ∃ old, SlotSome mem before i old ∧ row.generation = old.generation := by
  match question with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨did, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    cases did with
    | true => exact none_.elim
    | false =>
      exact ((settle_held laws settle).1 i row slot nofun).imp fun _ found => ⟨found.1, found.2.generation⟩
  | .inr (.inr ()) =>
    exact (RowsHeldBut.of_call (opens := fun _ => False) laws counted run (by cases answer <;> trivial)
      i row slot id).imp
      fun _ found => ⟨found.1, found.2.generation⟩
  | .inl _ =>
    obtain ⟨⟨⟨_, _⟩, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    cases callRows_in_place laws counted inner with
    | kept rows => exact (rows.holders.back i row slot).imp fun _ found => ⟨found.1, found.2.generation⟩
    | opened answered => cases answered; exact none_.elim
    | @released who _ _ _ _ others prior _ there holder =>
      by_cases here : i = who.row
      · subst here
        obtain rfl := SlotSome.unique slot there
        exact ⟨_, prior, (SameHolder.of_waiter holder.2).generation⟩
      · exact (others.back i row here slot).imp fun _ found => ⟨found.1, found.2.generation⟩

/-- A call that gives no name leaves each row with the generation it had, or with none: it was cleared. -/
theorem call_numbers (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem memoryOf mtu).call before now question = ok (answer, after))
    (unnamed : ∀ who octets, answer ≠ .inl (.Named who, octets)) : NumbersKept mem opens before after := by
  have kept (none_ : GivesNoNumber answer) : NumbersKept mem opens before after :=
    fun _ _ slot _ => .inr (call_keeps_generation laws counted run none_ slot)
  match question with
  | .inr (.inl (_, _)) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (settle_numbers laws settle).1
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    exact kept trivial
  | .inl _ =>
    obtain ⟨⟨⟨said, octets⟩, _⟩, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    cases said with
    | Named who => exact (unnamed who octets rfl).elim
    | _ => exact kept trivial

#print axioms call_keeps_generation
#print axioms call_numbers

end TcpLayerTopJoin
