import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Top.Join.SettleRel

/-! # A host call numbers no row but the one it opens

`NumbersKept mem opens before after`: outside the places `opens`, a row after the step has the
generation it had, or 0. A settlement writes 0; an OPEN writes the next generation on the row it
was asked for; no other call of the host writes one. -/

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

theorem NumbersKept.of_rows (step : RowsRel mem (fun _ old row => row.generation = old.generation) before after) :
    NumbersKept mem opens before after :=
  fun i row slot _ => .inr (step.back i row slot)

theorem HoldersKept.numbers (step : HoldersKept mem before after) : NumbersKept mem opens before after :=
  .of_rows (step.mono fun _ _ _ => HeldAs.generation)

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

/-- A settlement leaves every other place, and generation 0 at a place it settled. -/
theorem settle_numbers (laws : TcpStorageLaws mem) {at_ : Usize} {did : Bool}
    (run : Tcp.settle mem before at_ = ok (did, after)) :
    NumbersKept mem opens before after ∧
      (did = true → ∀ row, SlotSome mem after at_ row → row.generation = 0#u64) := by
  -- Where the table has no count, no place holds a row after the step.
  have held : ∀ {i row}, SlotSome mem after i row →
      (did = false ∧ after = before) ∨ (did = true ∧ Cleared mem at_ before after) := fun slot => by
    obtain ⟨n, count, _⟩ := slot
    rcases settle_rows laws ⟨n, (settle_count laws run).symm.trans count⟩ run with ⟨no, same, _⟩ | ⟨yes, cleared, _⟩
    · exact .inl ⟨no, same⟩
    · exact .inr ⟨yes, cleared⟩
  refine ⟨fun i row slot _ => ?_, fun yes row slot => ?_⟩
  · rcases held slot with ⟨_, rfl⟩ | ⟨_, cleared⟩
    · exact .inr ⟨row, slot, rfl⟩
    · by_cases here : i = at_
      · subst here; exact .inl (cleared.fresh row slot).1
      · obtain ⟨old, prior, same⟩ := cleared.others.back i row here slot
        exact .inr ⟨old, prior, same.generation⟩
  · rcases held slot with ⟨no, _⟩ | ⟨_, cleared⟩
    · rw [no] at yes; cases yes
    · exact (cleared.fresh row slot).1

/-! ## A call -/

private theorem NumbersKept.of_callRows {at_ : Usize} {call answer} (rows : CallRows mem before after call answer)
    (opening : ∀ who, call ≠ .Release who) (named : ∀ who, answer = .Named who → who.row = at_) (asked : opens at_) :
    NumbersKept mem opens before after := by
  cases rows with
  | kept rows => exact rows.holders.numbers
  | opened answered _ others =>
    intro i row slot other
    obtain rfl := named _ answered
    obtain ⟨old, prior, same⟩ := others.back i row (fun here => other (here ▸ asked)) slot
    exact .inr ⟨old, prior, same.generation⟩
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

theorem NumbersKept.of_host_call (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {call answer} (run : Tcp.host_call mem before now call = ok (answer, after))
    (asked : ∀ row, openedRow call = some row → opens row) : NumbersKept mem opens before after := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have counted' : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok n := by
    rw [(step_clock_rows clock).1]; exact counted
  refine (HoldersKept.of_step_clock clock).numbers.trans ?_
  cases call with
  | OpenActive row here port there remote =>
    dsimp only at run
    exact .of_callRows (call := .OpenActive row here port there remote) (callRows_host_open_active laws counted' run)
      nofun (open_active_named run) (asked row rfl)
  | OpenPassive row port bound =>
    dsimp only at run
    exact .of_callRows (call := .OpenPassive row port bound) (callRows_host_open_passive laws counted' run)
      nofun (open_passive_named run) (asked row rfl)
  | SendWritten => dsimp only at run; exact (rowsKept_host_send laws run).holders.numbers
  | ReceiveRead => dsimp only at run; exact (rowsKept_host_receive laws run).holders.numbers
  | Close => dsimp only at run; exact (rowsKept_host_close laws run).holders.numbers
  | Abort => dsimp only at run; exact (rowsKept_host_abort laws run).1.holders.numbers
  | Set => dsimp only at run; exact (rowsKept_host_set laws run).holders.numbers
  | Status =>
    dsimp only at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (HoldersKept.refl _).numbers
  | Release who =>
    dsimp only at run
    rw [TcpEffect.Tcp.host_release_eq] at run
    obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases (TcpEffect.named_mut_effect mem clocked who o restore).mp named with
    | missing select =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_vacant laws select rfl).holders.numbers
    | stale select _ =>
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact (RowsKept.of_same_back laws select rfl).holders.numbers
    | live select _ =>
      obtain ⟨closed, released, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
      exact .of_rows (.of_write laws (row := closed) select rfl (fun _ _ => rfl)
        (UScalar.eq_of_val_eq (TcpEffect.release_application_waiter released).2.generation))

/-- A SEND numbers no row, whether the table has a count or not. -/
private theorem sent_numbers (laws : TcpStorageLaws mem) {now : U64} {who count urgent answer}
    (run : Tcp.host_call mem before now (.SendWritten who count urgent) = ok (answer, after)) :
    NumbersKept mem opens before after := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  exact (HoldersKept.of_step_clock clock).numbers.trans (rowsKept_host_send laws run).holders.numbers

theorem NumbersKept.of_call (laws : TcpStorageLaws mem) {mtu : U32}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows = ok n)
    {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem mtu).call before now question = ok (answer, after))
    (within : OpensWithin opens question) : NumbersKept mem opens before after := by
  match question with
  | .inr (.inl at_) =>
    obtain ⟨⟨_, _⟩, settle, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (settle_numbers laws settle).1
  | .inr (.inr ()) =>
    obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact (HoldersKept.of_pull laws pull).numbers
  | .inl (call, data) =>
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    unfold TcpProtoSpec.HostCalls.inPlaceCall at inner
    cases call <;> dsimp only at inner
    case SendWritten =>
      obtain ⟨⟨room, back⟩, roomRun, inner⟩ := Library.bind_ok_inv inner
      simp only [uncurry_apply_pair] at inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      have written := rowsKept_send_room laws roomRun
      refine NumbersKept.trans (RowsKept.holders ?_).numbers (sent_numbers laws host)
      split <;> exact written _
    case ReceiveRead =>
      obtain ⟨_, _, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact .of_host_call laws counted host within
    all_goals
      obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
      exact .of_host_call laws counted host within

end TcpLayerTopJoin
