import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage

/-! # A fact about the stored TCP settings, through the two entry writers of a poll

Every write of one TCP entry but `set_options` leaves its settings, and the tag
of an entry in use, or makes it a new socket's. `TcpSettingsFrame` asks a fact to be kept by such a write. The
reports a poll pulls and its sweep of the leaving sockets are such writes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What a write of one entry leaves in it: its settings, and its tag while it names
a socket. Or the entry is a new socket's, with a tag of its own. -/
def TcpSettingsLeft (entries : Slice sockets.TcpEntry) (slot : Usize) (next : Option sockets.TcpEntry) : Prop :=
  ∀ new, next = some new → (new.settings = sockets.tcp.Settings.NEW ∧ new.tag ≠ 0#u64) ∨
    ∃ old, entries[slot]? = some old ∧ new.settings = old.settings ∧
      (new.state = .Named → old.state = .Named ∧ new.tag = old.tag)

/-- `I` reads the settings of the entries, and the tags of those in use, and holds
of a new socket's. -/
structure TcpSettingsFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → b.entries = a.entries → I b
  /-- One entry lent and given back. -/
  written : ∀ {a b : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {next : Option sockets.TcpEntry}, I a →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    b.entries = back (entries.set_opt slot next) → TcpSettingsLeft entries slot next → I b

variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

namespace TcpSettingsFrame

/-- Nothing given back where nothing was lent. -/
theorem none_written (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} (start : I a)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (given : b.entries = back (entries.set_opt slot none)) : I b :=
  frame.written start lent given nofun

/-- The lent entry given back with its settings. -/
theorem kept_written (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} {old new : sockets.TcpEntry} (start : I a)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (here : entries[slot]? = some old) (given : b.entries = back (entries.set_opt slot (some new)))
    (same : new.settings = old.settings)
    (named : new.state = .Named → old.state = .Named ∧ new.tag = old.tag := by
      first | exact fun h => ⟨h, rfl⟩ | exact nofun) : I b :=
  frame.written start lent given fun _ eq => .inr ⟨old, here, by cases eq; exact ⟨same, named⟩⟩

private theorem keep_report (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {socketName report}
    (run : sockets.tcp.TcpSockets.keep_report tcp a socketName report = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.keep_report at run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  cases here : entries[socketName.row]? with
  | none => rw [here] at run; cases Library.ok_inj run; exact frame.none_written start lent rfl
  | some e =>
    rw [here] at run
    obtain ⟨current, _, run⟩ := Library.bind_ok_inv run
    cases current with
    | false => cases Library.ok_inj run; exact frame.kept_written start lent here rfl rfl
    | true =>
      cases report with
      | Icmp _ _ _ | Abandoned _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact frame.kept_written start lent here rfl rfl
      | _ => cases Library.ok_inj run; exact frame.kept_written start lent here rfl rfl

private theorem pull_one (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {now : U64} {more : Bool}
    (run : sockets.tcp.TcpSockets.pull_one tcp a now = ok (more, b)) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.pull_one at run
  obtain ⟨⟨pulled, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases pulled with
  | Taken | Nothing => cases (Library.ok_pair_inj run).2; exact frame.same start rfl
  | Up notice =>
    cases notice with
    | Readable _ | Refused _ => cases (Library.ok_pair_inj run).2; exact frame.same start rfl
    | Report _ =>
      obtain ⟨_, keep, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      exact frame.keep_report keep (frame.same start rfl)

theorem pull_reports (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {now : U64} {more : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp a now = ok (more, b)) (start : I a) : I b := by
  have rest : ∀ (a b : TcpSocks), sockets.tcp.TcpSockets.keep_reports_loop tcp a now = ok b → I a → I b := by
    apply sockets.tcp.TcpSockets.keep_reports_loop.fixpoint_induct tcp now
      (motive := fun loop => ∀ a b, loop a = ok b → I a → I b)
    · exact Loop.answers_admissible1 _
    · intro loop ih a b run start
      obtain ⟨⟨more, mid⟩, one, run⟩ := Library.bind_ok_inv run
      have step := frame.pull_one one start
      cases more with
      | false => cases Library.ok_inj run; exact step
      | true => exact ih mid b run step
  unfold sockets.tcp.TcpSockets.pull_reports at run
  obtain ⟨⟨more, mid⟩, one, run⟩ := Library.bind_ok_inv run
  have step := frame.pull_one one start
  cases more with
  | false => cases (Library.ok_pair_inj run).2; exact step
  | true =>
    obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact rest mid _ loop step

private theorem sweep_loop (frame : TcpSettingsFrame tcp I) (rows : Usize) :
    ∀ (a : TcpSocks) (freed : Bool) (index : Usize) res,
      sockets.tcp.TcpSockets.sweep_leaving_loop tcp a freed rows index = ok res → I a → I res.2 := by
  apply sockets.tcp.TcpSockets.sweep_leaving_loop.fixpoint_induct tcp rows
    (motive := fun loop => ∀ a freed index res, loop a freed index = ok res → I a → I res.2)
  · exact Loop.answers_admissible3 _
  · intro loop ih a freed index res run start
    dsimp only at run
    split at run
    · obtain ⟨leaves, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨mid, _⟩, swept, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      refine ih _ _ _ _ run ?_
      cases leaves with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at swept
        cases (Library.ok_pair_inj swept).1; exact start
      | true =>
        simp only [↓reduceIte] at swept
        obtain ⟨⟨settled, _⟩, _, swept⟩ := Library.bind_ok_inv swept
        simp only [uncurry_apply_pair] at swept
        obtain ⟨⟨_, _, _⟩, wrote, swept⟩ := Library.bind_ok_inv swept
        cases (Library.ok_pair_inj swept).1
        cases settled with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at wrote
          obtain ⟨-, rfl, -⟩ := wrote; exact frame.same start rfl
        | true =>
          simp only [↓reduceIte] at wrote
          obtain ⟨⟨entries, back⟩, lent, wrote⟩ := Library.bind_ok_inv wrote
          simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at wrote
          obtain ⟨_, write, wrote⟩ := Library.bind_ok_inv wrote
          simp only [ok.injEq, Prod.mk.injEq] at wrote
          obtain ⟨-, rfl, -⟩ := wrote
          cases here : entries[index]? with
          | none => rw [here] at write; cases Library.ok_inj write; exact frame.none_written start lent rfl
          | some e => rw [here] at write; cases Library.ok_inj write; exact frame.kept_written start lent here rfl rfl
    · cases Library.ok_inj run; exact start

theorem sweep_leaving (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {now : U64} {freed : Bool}
    (run : sockets.tcp.TcpSockets.sweep_leaving tcp a now = ok (freed, b)) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.sweep_leaving at run
  obtain ⟨⟨_, _⟩, pull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨rows, _, run⟩ := Library.bind_ok_inv run
  exact frame.sweep_loop rows _ _ _ _ run (frame.pull_reports pull start)

/-- Such a fact goes through every part of a poll. -/
theorem entries (frame : TcpSettingsFrame tcp I) : TcpEntriesFrame tcp I :=
  ⟨frame.same, frame.pull_reports, frame.sweep_leaving⟩

end TcpSettingsFrame

#print axioms TcpSettingsFrame.entries

end StackGlue.Poll
