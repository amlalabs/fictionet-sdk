import StackProofs.Effect.Sockets.TcpGrow
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollPublicReachedSettingsFrame
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage

/-! # A fact about the stored TCP settings, through the two entry writers of a poll

Every write of one TCP entry but `set_options` leaves its settings, and the tag
of an entry in use, or makes it a new socket's. `TcpSettingsFrame` asks a fact to be kept by such a write.
`TcpEntryFrame` asks less: `add_tcp` alone makes an entry a new socket's, and an OPEN alone writes the
generation an entry in use keeps. The reports a poll pulls and its sweep of the leaving sockets do neither:
`TcpPollFrame` asks a fact to be kept by these writes alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- What a write leaves of the handle that comes after an entry's own in the list of its listener: it, or none, or one
whose tag is not 0. -/
def TcpNextLeft (new old : sockets.TcpEntry) : Prop := ∀ h, new.next = some h → old.next = some h ∨ h.tag ≠ 0#u64

/-- What a write of one entry leaves in it: its settings, its tag while it names a socket, and which comes next. Or the
entry is a new socket's, with a tag of its own and none after it. -/
def TcpSettingsLeft (entries : Slice sockets.TcpEntry) (slot : Usize) (next : Option sockets.TcpEntry) : Prop :=
  ∀ new, next = some new → (new.settings = sockets.tcp.Settings.NEW ∧ new.tag ≠ 0#u64 ∧ new.next = none) ∨
    ∃ old, entries[slot]? = some old ∧ new.settings = old.settings ∧
      (new.state = .Named → old.state = .Named ∧ new.tag = old.tag) ∧ TcpNextLeft new old

/-- `I` reads the settings of the entries, the tags of those in use and which socket comes next, and holds of a new
socket's. -/
structure TcpSettingsFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → b.entries = a.entries → I b
  forgot : ∀ {a : TcpSocks} {entries : TE}, StackEffect.RoomsForgot tcp a { a with entries } → I a → I { a with entries }
  /-- One entry lent and given back. -/
  written : ∀ {a : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {next : Option sockets.TcpEntry}, I a →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    TcpSettingsLeft entries slot next → I { a with entries := back (entries.set_opt slot next) }
  /-- The table grew. -/
  grown : ∀ {a b : TcpSocks} {more : Bool}, I a → StackEffect.TcpTableGrown tcp a b more → I b

/-- What a write that is neither `add_tcp`'s, an OPEN's nor `set_options`' leaves in an entry: its settings,
which comes next, and while it names a socket its tag and the generation it opened. -/
def TcpEntryLeft (entries : Slice sockets.TcpEntry) (slot : Usize) (next : Option sockets.TcpEntry) : Prop :=
  ∀ new, next = some new → ∃ old, entries[slot]? = some old ∧ new.settings = old.settings ∧
    (new.state = .Named → old.state = .Named ∧ new.tag = old.tag ∧ new.opened = old.opened) ∧ TcpNextLeft new old

/-- `I` reads the entries, and such a write keeps it. -/
structure TcpEntryFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → b.entries = a.entries → I b
  forgot : ∀ {a : TcpSocks} {entries : TE}, StackEffect.RoomsForgot tcp a { a with entries } → I a → I { a with entries }
  /-- One entry lent and given back. -/
  written : ∀ {a : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {next : Option sockets.TcpEntry}, I a →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    TcpEntryLeft entries slot next → I { a with entries := back (entries.set_opt slot next) }

/-- `I` reads the entries, and the writes of a poll keep it: a poll writes in an entry
the reports it pulled for the entry's connection, and makes an entry free that its socket left. -/
structure TcpPollFrame (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) : Prop where
  same : ∀ {a b : TcpSocks}, I a → b.entries = a.entries → I b
  forgot : ∀ {a : TcpSocks} {entries : TE}, StackEffect.RoomsForgot tcp a { a with entries } → I a → I { a with entries }
  /-- Nothing given back where nothing was lent. -/
  unwritten : ∀ {a b : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize},
    I a → tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    b.entries = back (entries.set_opt slot none) → I b
  reported : ∀ {a b : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {old : sockets.TcpEntry} {icmp : Option fictionet_interface_datagrams.IcmpMessage} {abandoned : U64}, I a →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    entries[slot]? = some old →
    b.entries = back (entries.set_opt slot (some { old with icmp, abandoned })) → I b
  freed : ∀ {a b : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {slot : Usize}
    {old : sockets.TcpEntry}, I a → sockets.tcp.TcpSockets.leaving tcp a slot = ok true →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    entries[slot]? = some old →
    b.entries = back (entries.set_opt slot (some { old with state := .Free })) → I b

/-- An OPEN that was answered with a name keeps `I`: it writes the name's generation in the entry at
`slot`, and what goes with it. -/
def TcpOpenWritten (tcp : sockets.TcpMemory TM TE B G C O) (I : TcpSocks → Prop) (slot : Usize) : Prop :=
  ∀ {a b : TcpSocks} {entries : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE} {old : sockets.TcpEntry}
    {generation : U64} {listen : sockets.ListenEndpoint}, I a →
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back) →
    entries[slot]? = some old →
    b.entries = back (entries.set_opt slot (some
      { old with
        opened := some generation, listen := listen, icmp := none, abandoned := 0#u64, room := 0#usize,
        shown := 0#usize })) →
    I b

variable {I : sockets.tcp.TcpSockets TM TE B G C O → Prop}

theorem TcpSettingsFrame.entry (frame : TcpSettingsFrame tcp I) : TcpEntryFrame tcp I where
  same := frame.same
  forgot := frame.forgot
  written start lent left := frame.written start lent fun new eq =>
    let ⟨old, here, same, named, after⟩ := left new eq
    .inr ⟨old, here, same, fun state => ⟨(named state).1, (named state).2.1⟩, after⟩

theorem TcpSettingsFrame.opened (frame : TcpSettingsFrame tcp I) (slot : Usize) : TcpOpenWritten tcp I slot :=
  fun start lent here given => frame.same (frame.written start lent fun _ eq => .inr
    ⟨_, here, by cases eq; exact ⟨rfl, fun state => ⟨state, rfl⟩, fun _ => .inl⟩⟩) given

namespace TcpEntryFrame

/-- Nothing given back where nothing was lent. -/
theorem none_written (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} (start : I a)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (given : b.entries = back (entries.set_opt slot none)) : I b :=
  frame.same (frame.written (next := none) start lent nofun) given

/-- The lent entry given back with its settings, and the same one after it unless said. -/
theorem kept_written (frame : TcpEntryFrame tcp I) {a b : TcpSocks} {entries : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {slot : Usize} {old new : sockets.TcpEntry} (start : I a)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut a.entries = ok (entries, back))
    (here : entries[slot]? = some old) (given : b.entries = back (entries.set_opt slot (some new)))
    (same : new.settings = old.settings)
    (named : new.state = .Named → old.state = .Named ∧ new.tag = old.tag ∧ new.opened = old.opened := by
      first | exact fun h => ⟨h, rfl, rfl⟩ | exact nofun)
    (after : TcpNextLeft new old := by exact fun _ => .inl) : I b :=
  frame.same (frame.written start lent fun _ eq => ⟨old, here, by cases eq; exact ⟨same, named, after⟩⟩) given

/-- A poll's writes are such writes. -/
theorem polled (frame : TcpEntryFrame tcp I) : TcpPollFrame tcp I where
  same := frame.same
  forgot := frame.forgot
  unwritten := frame.none_written
  reported start lent here given := frame.kept_written start lent here given rfl
  freed start _ lent here given := frame.kept_written start lent here given rfl

end TcpEntryFrame

namespace TcpPollFrame

private theorem keep_report (frame : TcpPollFrame tcp I) {a b : TcpSocks} {socketName report}
    (run : sockets.tcp.TcpSockets.keep_report tcp a socketName report = ok b) (start : I a) : I b := by
  unfold sockets.tcp.TcpSockets.keep_report at run
  obtain ⟨⟨entries, back⟩, lent, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair, core.slice.Slice.get_mut, Std.bind_ok] at run
  cases here : entries[socketName.row]? with
  | none => rw [here] at run; cases Library.ok_inj run; exact frame.unwritten start lent rfl
  | some e =>
    rw [here] at run
    obtain ⟨current, _, run⟩ := Library.bind_ok_inv run
    cases current with
    | false => cases Library.ok_inj run; exact frame.reported start lent here rfl
    | true =>
      cases report with
      | Icmp _ _ _ | Abandoned _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact frame.reported start lent here rfl
      | _ => cases Library.ok_inj run; exact frame.reported start lent here rfl

private theorem pull_one (frame : TcpPollFrame tcp I) {a b : TcpSocks} {now : U64} {more : Bool}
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

theorem pull_reports (frame : TcpPollFrame tcp I) {a b : TcpSocks} {now : U64} {more : Bool}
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

private theorem swept (frame : TcpPollFrame tcp I) {rows at_ : Usize} {a b : TcpSocks}
    (walk : StackEffect.Swept tcp rows at_ a b) : I a → I b := by
  induction walk with
  | over _ => exact id
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ _ _ ih => exact fun start => ih (frame.same start rfl)
  | @frees slot _ _ es _ _ _ _ _ leaving _ lent _ ih =>
    refine fun start => ih ?_
    cases here : es[slot]? with
    | none => exact frame.unwritten start lent rfl
    | some e => exact frame.freed start leaving lent here rfl

theorem sweep_leaving (frame : TcpPollFrame tcp I) {a b : TcpSocks} {now : U64} {told : Bool}
    (run : sockets.tcp.TcpSockets.sweep_leaving tcp a now = ok (told, b)) (start : I a) : I b := by
  obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp run
  exact frame.swept walk (frame.pull_reports pull start)

/-- An entries-and-sizes fact supplies the native TCP phase frame. -/
theorem phase (frame : TcpPollFrame tcp I) : TcpPhaseFrame tcp I where
  same start entries _ _ := frame.same start entries
  clocked _ _ start := frame.same start rfl
  marked start entries _ := frame.same start entries
  learned start _ := frame.same start rfl
  failed start _ := frame.same start rfl
  reports := frame.pull_reports

end TcpPollFrame

#print axioms TcpPollFrame.phase

end StackGlue.Poll
