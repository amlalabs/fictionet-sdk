import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.RowsNumbered
import TcpLayer.Top.Join.SettleRel

/-! # A host call changes who holds no row but the one it opens or releases

A settlement writes generation 0; an OPEN that is answered with a name writes that name's on the row it
was asked for; no other call of the host writes one. A RELEASE leaves its row released, an OPEN and a
settlement leave theirs not released, and no other call changes that.

`RowsHeldBut mem opens before after`: outside the places `opens`, a row after the step is held as it was
(`HeldAs`). `RowsNumberedBut` says less: it has the generation it had and is released if it was. `NumbersKept`
says less still: it has that generation, or 0. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {opens : Usize → Prop}

def NumbersKept (mem : memory.Memory M Bf Rn Rw Ow) (opens : Usize → Prop) (before after : Tcp M Bf Rn Rw Ow) :
    Prop :=
  ∀ i row, SlotSome mem after i row → ¬ opens i →
    row.generation = 0#u64 ∨ ∃ old, SlotSome mem before i old ∧ row.generation = old.generation

/-- Outside the places `opens`, a row after the step is held as it was. -/
def RowsHeldBut (mem : memory.Memory M Bf Rn Rw Ow) (opens : Usize → Prop) (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem after i row → ¬ opens i → ∃ old, SlotSome mem before i old ∧ HeldAs old row

/-- Outside the places `opens`, a row after the step has the generation it had, and is released if it was. -/
def RowsNumberedBut (mem : memory.Memory M Bf Rn Rw Ow) (opens : Usize → Prop) (before after : Tcp M Bf Rn Rw Ow) :
    Prop :=
  ∀ i row, SlotSome mem after i row → ¬ opens i →
    ∃ old, SlotSome mem before i old ∧ row.generation = old.generation ∧ row.orphaned = old.orphaned

theorem RowsNumberedBut.kept (step : RowsNumberedBut mem opens before after) : NumbersKept mem opens before after :=
  fun i row slot other => .inr ((step i row slot other).imp fun _ found => ⟨found.1, found.2.1⟩)

theorem RowsNumbered.but (step : RowsNumbered mem before after) : RowsNumberedBut mem opens before after :=
  fun i row slot _ => step.back i row slot

theorem RowsHeldBut.numbered (step : RowsHeldBut mem opens before after) : RowsNumberedBut mem opens before after :=
  fun i row slot other => (step i row slot other).imp fun _ found => ⟨found.1, found.2.generation, found.2.orphaned⟩

theorem RowsHeldBut.trans {a b c : Tcp M Bf Rn Rw Ow} (first : RowsHeldBut mem opens a b)
    (second : RowsHeldBut mem opens b c) : RowsHeldBut mem opens a c := fun i row slot other => by
  obtain ⟨mid, held, late⟩ := second i row slot other
  exact (first i mid held other).imp fun _ found => ⟨found.1, found.2.trans late⟩

theorem RowsKept.heldBut (step : RowsKept mem before after) : RowsHeldBut mem opens before after :=
  fun i row slot _ => (step.back i row slot).imp fun _ found => ⟨found.1, found.2.toHeldAs⟩

theorem RowsKeptBut.heldBut {at_ : Usize} (others : RowsKeptBut mem at_ before after) (asked : opens at_) :
    RowsHeldBut mem opens before after := fun i row slot other =>
  (others.back i row (fun here => other (here ▸ asked)) slot).imp fun _ found => ⟨found.1, found.2.toHeldAs⟩

theorem RowsNumbered.kept (step : RowsNumbered mem before after) : NumbersKept mem opens before after :=
  step.but.kept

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

private theorem settle_count (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o, _, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
  | some row =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact congrArg _ (laws.rows.2.2.2 _ _ _ select)
        | some old =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact (laws.rows.2.1 _ _ _ _ select _).1
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
        · obtain ⟨_, flush, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨o1, back⟩, select, run⟩ := Library.bind_ok_inv run
          have same := (rowsKept_flush_row_reset laws flush).2.2
          cases o1 with
          | none =>
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact (congrArg _ (laws.rows.2.2.2 _ _ _ select)).trans same
          | some old =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
            exact (laws.rows.2.1 _ _ _ _ select _).1.trans same

/-- A settlement leaves every other place, and its own where it let nothing go. A place it settled has
generation 0. -/
theorem settle_held (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    RowsHeldBut mem (fun i => did = true ∧ i = at_) before after ∧
      (did = true → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64) := by
  -- Where the table has no count, no place holds a row after the step.
  have held : ∀ {i row}, SlotSome mem after i row →
      (did = false ∧ after = before) ∨ (did = true ∧ Cleared mem at_ before after) := fun slot => by
    obtain ⟨n, count, _⟩ := slot
    rcases settle_rows laws ⟨n, (settle_count laws run).symm.trans count⟩ run with ⟨no, same, _⟩ | ⟨yes, cleared, _⟩
    · exact .inl ⟨no, same⟩
    · exact .inr ⟨yes, cleared⟩
  refine ⟨fun i row slot other => ?_, fun yes row slot => ?_⟩
  · rcases held slot with ⟨_, rfl⟩ | ⟨yes, cleared⟩
    · exact ⟨row, slot, .refl row⟩
    · exact cleared.others.heldBut (opens := fun i => did = true ∧ i = at_) ⟨yes, rfl⟩ i row slot other
  · rcases held slot with ⟨no, _⟩ | ⟨_, cleared⟩
    · rw [no] at yes; cases yes
    · exact (cleared.fresh row slot).1

theorem settle_numbered (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    RowsNumberedBut mem (fun i => did = true ∧ i = at_) before after ∧
      (did = true → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64) :=
  (settle_held laws run).imp_left RowsHeldBut.numbered

/-- What `settle_numbered` says, where the settled place may be any. -/
theorem settle_numbers (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    NumbersKept mem opens before after ∧
      (did = true → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64) := by
  obtain ⟨others, zero⟩ := settle_numbered laws run
  refine ⟨fun i row slot _ => ?_, zero⟩
  by_cases settled : did = true ∧ i = at_
  · obtain ⟨yes, rfl⟩ := settled; exact .inl (zero yes row slot)
  · exact .inr ((others i row slot settled).imp fun _ found => ⟨found.1, found.2.1⟩)

/-! ## A call -/

private theorem RowsHeldBut.of_callRows {at_ : Usize} {call answer} (rows : CallRows mem before after call answer)
    (opening : ∀ who, call ≠ .Release who) (named : ∀ who, answer = .Named who → who.row = at_)
    (asked : ∀ who, answer = .Named who → opens at_) : RowsHeldBut mem opens before after := by
  cases rows with
  | kept rows => exact rows.heldBut
  | opened answered _ others =>
    obtain rfl := named _ answered
    exact others.heldBut (asked _ answered)
  | released asked => exact absurd asked (opening _)

private theorem open_passive_named {at_ : Usize} {port : U16} {bound answer}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) :
    ∀ who, answer = .Named who → who.row = at_ := by
  rintro who rfl
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound _ after).mp run
  rfl

private theorem open_active_named {now : U64} {at_ : Usize} {here there : fictionet_core.addresses.Address × U16}
    {mtu : U32} {answer} (run : Tcp.host_open_active mem before now at_ here there mtu = ok (answer, after)) :
    ∀ who, answer = .Named who → who.row = at_ := by
  obtain ⟨la, lp⟩ := here
  obtain ⟨ra, rp⟩ := there
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; rintro _ ⟨⟩; rfl)
    | (obtain ⟨rfl, _⟩ := Library.ok_pair_inj run; exact nofun)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))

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
  refine (rowsKept_step_clock clock).heldBut.trans ?_
  cases call with
  | OpenActive row here port there remote =>
    dsimp only at run
    exact .of_callRows (call := .OpenActive row here port there remote) (callRows_host_open_active laws counted' run)
      nofun (open_active_named run) (fun who said => asked row rfl (.inl ⟨who, said⟩))
  | OpenPassive row port bound =>
    dsimp only at run
    exact .of_callRows (call := .OpenPassive row port bound) (callRows_host_open_passive laws counted' run)
      nofun (open_passive_named run) (fun who said => asked row rfl (.inl ⟨who, said⟩))
  | SendWritten => dsimp only at run; exact (rowsKept_host_send laws run).heldBut
  | ReceiveRead => dsimp only at run; exact (rowsKept_host_receive laws run).heldBut
  | Close => dsimp only at run; exact (rowsKept_host_close laws run).heldBut
  | Abort => dsimp only at run; exact (rowsKept_host_abort laws run).1.heldBut
  | Set => dsimp only at run; exact (rowsKept_host_set laws run).heldBut
  | Status =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (RowsKept.refl _).heldBut
  | Release who =>
    dsimp only at run
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases (TcpEffect.named_mut_effect mem clocked who o restore).mp named with
    | missing select =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_vacant laws select rfl).heldBut
    | stale select _ =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_same_back laws select rfl).heldBut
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
  exact (rowsKept_step_clock clock).heldBut.trans (rowsKept_host_send laws run).heldBut

theorem RowsHeldBut.of_call (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now question = ok (answer, after))
    (within : NumbersWithin opens question answer) : RowsHeldBut mem opens before after := by
  match question with
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact fun i row slot other => (settle_held laws settle).1 i row slot fun here => other (here.2 ▸ within)
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨_, counted⟩ := counted
    exact ((RowsKept.refl before).of_pull laws counted pull).heldBut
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
      refine RowsHeldBut.trans (RowsKept.heldBut ?_) (sent_holds laws host)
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
    exact ⟨UScalar.eq_of_val_eq (congrArg (·.1) holder), fun zero => by rw [zero] at later; exact Nat.not_lt_zero _ later,
      congrArg (·.2.2) holder⟩
  | released _ answered => cases answered

end TcpLayerTopJoin
