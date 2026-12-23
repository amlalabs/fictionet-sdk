import StackProofs.Effect.Sockets.TcpSweepLeaving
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

private theorem swept (frame : TcpSettingsFrame tcp I) {rows at_ : Usize} {a b : TcpSocks}
    (walk : StackEffect.Swept tcp rows at_ a b) : I a → I b := by
  induction walk with
  | over _ => exact id
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ _ _ ih => exact fun start => ih (frame.same start rfl)
  | @frees slot _ _ es _ _ _ _ _ _ _ lent _ ih =>
    refine fun start => ih ?_
    cases here : es[slot]? with
    | none => exact frame.none_written start lent rfl
    | some e => exact frame.kept_written start lent here rfl rfl

theorem sweep_leaving (frame : TcpSettingsFrame tcp I) {a b : TcpSocks} {now : U64} {told : Bool}
    (run : sockets.tcp.TcpSockets.sweep_leaving tcp a now = ok (told, b)) (start : I a) : I b := by
  obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp run
  exact frame.swept walk (frame.pull_reports pull start)

/-- Such a fact goes through every part of a poll. -/
theorem entries (frame : TcpSettingsFrame tcp I) : TcpEntriesFrame tcp I :=
  ⟨frame.same, frame.pull_reports, frame.sweep_leaving⟩

end TcpSettingsFrame

#print axioms TcpSettingsFrame.entries

end StackGlue.Poll
