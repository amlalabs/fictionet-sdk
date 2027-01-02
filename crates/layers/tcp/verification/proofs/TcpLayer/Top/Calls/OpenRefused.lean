import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Top.Answers.ResetsOnRecord
import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Calls.OpenKeeps

/-! # An OPEN refused on a CLOSED row

"If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). With no
report waiting for its user, the cause is one of these:

* the row has no memory (`Tcp.has_memory`), or
* the host has issued its last name, or
* the row owes the reset of its last connection and the ring of resets is full (`ResetHeld`), or
* the ring has no room for the resets that leave before the SYN of an active OPEN (`ResetsHeld`).

An active OPEN is refused with "connection already exists" where its ends are in use (`EndsInUse`): another row has a
connection between them, or the ring holds a SYN,ACK with a cookie between them.

`ResetHeld.on_record`, `ResetsHeld.on_record` and `CookieQueued.on_record`: the log says so too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpName TcpBound TcpError)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {state : conn.State}
  {issued : U64}

/-- The last name the host gave is numbered `issued`, and the row of `nm`, which its user did not release, is in
`state`. -/
def RowStands (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (issued : U64) (nm : TcpName)
    (state : conn.State) : Prop :=
  s.generation = issued ∧ ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧
    row.orphaned = false ∧ row.incarnation.state = state

/-- The row of `nm` owes the reset of its connection, and the ring of resets is full. -/
def ResetHeld (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.reset ≠ .None ∧
    ((owedLaw laws).view s.owed).length ≤ s.owed_len.val

theorem RowStands.of_keeps (stands : RowStands mem s issued nm state) (keeps : OpenKeeps mem s s') :
    RowStands mem s' issued nm state := by
  obtain ⟨last, row, slot, rest⟩ := stands
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨keeps.generation.trans last, _, late, rest⟩

theorem ResetHeld.of_keeps (held : ResetHeld laws s nm) (keeps : OpenKeeps mem s s') : ResetHeld laws s' nm := by
  obtain ⟨row, slot, named, owes, full⟩ := held
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨_, late, named, owes, by rw [keeps.owed, keeps.owed_len]; exact full⟩

theorem CookieQueued.of_keeps {ends : conn.Ends} (queued : CookieQueued laws s ends) (keeps : OpenKeeps mem s s') :
    CookieQueued laws s' ends := by
  unfold CookieQueued
  rw [keeps.owed, keeps.owed_start, keeps.owed_len]
  exact queued

/-- A connection of another row stays one. -/
theorem TakenElsewhere.of_keeps {at_ : Usize} {ends : conn.Ends} (taken : TakenElsewhere mem s at_ ends)
    (keeps : OpenKeeps mem s s') : TakenElsewhere mem s' at_ ends := by
  obtain ⟨i, row, other, slot, four, same⟩ := taken
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth i row slot
  exact ⟨i, _, other, late, four, same⟩

/-- The ends are in use: another row has a connection between them, or the ring holds a SYN,ACK with a cookie between
them. -/
def EndsInUse (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends) : Prop :=
  TakenElsewhere mem s at_ ends ∨ CookieQueued laws s ends

theorem EndsInUse.of_keeps {at_ : Usize} {ends : conn.Ends} (used : EndsInUse laws s at_ ends)
    (keeps : OpenKeeps mem s s') : EndsInUse laws s' at_ ends :=
  used.imp (TakenElsewhere.of_keeps · keeps) (CookieQueued.of_keeps · keeps)

/-- An ABORT leaves the names, and the row of its name CLOSED (RFC 9293 3.10.5). -/
theorem RowStands.of_abort (laws : TcpStorageLaws mem) {now : U64} {answer} (stands : RowStands mem s issued nm state)
    (run : Tcp.host_call mem s now (.Abort nm) = ok (answer, s')) : RowStands mem s' issued nm .Closed := by
  obtain ⟨last, row, slot, named, owned, -⟩ := stands
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  have abort : Tcp.host_abort mem { s with clock := effNow s now } (effNow s now) nm = ok (answer, s') := run
  have closed := NameClosed.of_host_abort (before := { s with clock := effNow s now }) laws
    (fun _ other => SlotSome.unique slot other ▸ owned) abort
  obtain ⟨later, there, held⟩ := (rowsKept_host_abort laws abort).1.forth _ row slot
  have same := held.generation.trans named
  obtain ⟨_, _, rfl⟩ := TcpLayerGeneration.host_abort_only abort
  exact ⟨last, later, there, same, held.orphaned.trans owned,
    closed later there same⟩

theorem ResetHeld.on_record (held : ResetHeld laws s nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ st, owedState (project log) = some st ∧ (∃ reset, (tcpNameId nm, reset) ∈ st.aborts) ∧
      config.resets.val ≤ st.replies.length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨row, slot, named, owes, full⟩ := held
  obtain ⟨st, state, count, -, -, -, back⟩ := base.host_queue.owed_match
  cases reset : row.reset with
  | None => exact absurd reset owes
  | Owed =>
    obtain ⟨entry, member, -⟩ := back nm.row row _ _ _ _ _ _ _ slot reset
    rw [slotRecordId, named] at member
    exact ⟨st, state, ⟨entry, member⟩, count ▸ base.clock_inv.owed_room.trans full⟩

theorem CookieQueued.on_record {ends : conn.Ends} (queued : CookieQueued laws s ends)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ st, owedState (project log) = some st ∧ ∃ r ∈ st.replies, r.syn = true ∧ r.pair = endsToPair ends := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, -⟩ := base.witness
  exact (TcpLayerTopHandshakeOpen.cookieFor_iff_queued reads base.host_queue.owed_match ends).mp queued

/-- What the resets before a SYN are, the pulls do not change. -/
theorem ResetsFit.of_keeps (laws : TcpStorageLaws mem) {at_ : Usize} {ends : conn.Ends}
    (fits : ResetsFit laws s' at_ ends) (keeps : OpenKeeps mem s s') : ResetsFit laws s at_ ends := by
  intro resets run
  obtain ⟨n, counted, -⟩ := Library.bind_ok_inv run
  rw [← keeps.owed, ← keeps.owed_len]
  refine fits resets ((TcpEffect.resets_first_congr counted (keeps.rows.count.trans counted) fun i inside => ?_).trans run)
  obtain ⟨o, _, read, -⟩ := laws.rows.1 s.rows i
  obtain ⟨o', _, read', -⟩ := laws.rows.1 s'.rows i
  cases o with
  | some row =>
    obtain ⟨_, ⟨_, _, _, late⟩, _, rfl⟩ := keeps.rows.forth i row ⟨n, counted, inside, read⟩
    simp only [Tcp.reset_first, read, late, bind_ok]
  | none =>
    cases o' with
    | none => simp only [Tcp.reset_first, read, read']
    | some row =>
      obtain ⟨_, ⟨_, _, _, early⟩, -⟩ := keeps.rows.back i row ⟨n, keeps.rows.count.trans counted, inside, read'⟩
      cases Library.ok_inj (read.symm.trans early)

/-- The ring of resets has no room for those that leave before the SYN of an active OPEN of `ends` on the row of `nm`. -/
def ResetsHeld (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (ends : conn.Ends) : Prop :=
  (∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation) ∧ ¬ ResetsFit laws s nm.row ends

theorem ResetsHeld.of_keeps {ends : conn.Ends} (held : ResetsHeld laws s nm ends) (keeps : OpenKeeps mem s s') :
    ResetsHeld laws s' nm ends := by
  obtain ⟨⟨row, slot, named⟩, no⟩ := held
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨⟨_, late, named⟩, fun fits => no (ResetsFit.of_keeps laws fits keeps)⟩

theorem ResetsHeld.on_record {ends : conn.Ends} (held : ResetsHeld laws s nm ends)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ st, owedState (project log) = some st ∧ ∃ first : List (Nat × QueuedReply), first.Sublist st.aborts ∧
      (∀ a ∈ first, (a.1 = tcpNameId nm ∧
          ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.reset ≠ .None) ∨
        a.2.pair = endsToPair ends) ∧
      config.resets.val < st.replies.length + first.length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨⟨row, slot, named⟩, no⟩ := held
  obtain ⟨st, state, is⟩ := resetsFit_iff base.host_queue.owed_match ⟨_, slot.choose_spec.1⟩ nm.row ends
  obtain ⟨first, sub, all, more⟩ := is.mp no
  obtain ⟨_, state', -, -, -, forth, -⟩ := base.host_queue.owed_match
  cases state.symm.trans state'
  refine ⟨st, state, first, sub, fun a there => (all a there).imp_left fun here => ?_,
    Nat.lt_of_le_of_lt base.clock_inv.owed_room more⟩
  obtain ⟨i, late, _, _, _, _, _, _, _, seat, one, owes, -⟩ := forth a.1 a.2 (sub.subset there)
  obtain rfl : i = nm.row := UScalar.eq_of_val_eq ((slotRecordId_row i late).symm.trans (one ▸ here))
  cases SlotSome.unique slot seat
  exact ⟨by rw [← one, slotRecordId, named], row, slot, named, by rw [owes]; nofun⟩

/-- A CLOSED row with no report waiting cannot be opened: no name is left. -/
private theorem last_of_busy (closed : RowStands mem s issued nm .Closed) (none_ : NoReports mem s)
    {row : conn.Conn Bf Rn} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (no : ¬ CanReopen s row) : issued = core.num.U64.MAX := by
  obtain ⟨rfl, _, slot, -⟩ := closed
  cases Library.ok_inj (slot.choose_spec.2.2.symm.trans read)
  by_contra left
  exact no ⟨left, none_ _ _ slot⟩

/-- Where a pull finds no report after the refusal, there was none before it. -/
private theorem none_of_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {e : TcpError} (opens : opensCall call = true)
    (run : Tcp.host_call mem s now call = ok (.Refused e, s'))
    (none_ : ∃ t last, (tcpTakes mem).pull s' t = ok (.Nothing, last)) : NoReports mem s := by
  obtain ⟨_, _, none_⟩ := none_
  rw [open_refused_clock rel opens run] at none_
  exact .of_pull rel none_

theorem open_passive_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64} {port : U16}
    {bound : TcpBound} {e : TcpError} (closed : RowStands mem s issued nm .Closed)
    (none_ : e = .InsufficientResources → ∃ t last, (tcpTakes mem).pull s' t = ok (.Nothing, last))
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s')) :
    Tcp.has_memory mem s nm.row = ok false ∨ issued = core.num.U64.MAX ∨ ResetHeld laws s nm := by
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨-, row, slot, named, -, state⟩ := id closed
  have read := slot.choose_spec.2.2
  cases (call_open_passive_says base.toRel run).1 with
  | unfilled memory => exact .inl memory
  | listens read' listens =>
    cases Library.ok_inj (read'.symm.trans read)
    cases listens.symm.trans state
  | connected read' four =>
    cases Library.ok_inj (read'.symm.trans read)
    change HasFourTuple row.incarnation.state at four
    rw [state] at four
    exact four.elim
  | busy read' no => exact .inr (.inl (last_of_busy closed (none_of_refused rel rfl run (none_ rfl)) read' no))
  | stuck read' owes full =>
    cases Library.ok_inj (read'.symm.trans read)
    exact .inr (.inr ⟨row, slot, named, owes, full⟩)

/-- `valid`: the remote end is one a connection may go to. -/
theorem open_active_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {net : fictionet_proto_tcp.segment.Network} {e : TcpError}
    (one : network_of la ra = ok (some net))
    (valid : rp ≠ 0#u16 ∧ TcpEffect.unspecifiedRemote net = false ∧ TcpEffect.invalidRemote net = false)
    (closed : RowStands mem s issued nm .Closed)
    (none_ : e = .InsufficientResources → ∃ t last, (tcpTakes mem).pull s' t = ok (.Nothing, last))
    (run : Tcp.host_call mem s now (.OpenActive nm.row la lp ra rp) = ok (.Refused e, s')) :
    e = .ConnectionAlreadyExists ∧ EndsInUse laws s nm.row ⟨net, lp, rp⟩ ∨
      e = .InsufficientResources ∧ (Tcp.has_memory mem s nm.row = ok false ∨ issued = core.num.U64.MAX ∨
        ResetsHeld laws s nm ⟨net, lp, rp⟩) ∨
      e = .ConnectionIllegal ∧ lp = 0#u16 := by
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨-, row, slot, named, -, state⟩ := id closed
  have read := slot.choose_spec.2.2
  cases (call_open_active_says base.toRel run).1 with
  | localPort zero => exact .inr (.inr ⟨rfl, zero⟩)
  | versions mixed => cases Library.ok_inj (mixed.symm.trans one)
  | unfilled memory => exact .inr (.inl ⟨rfl, .inl memory⟩)
  | taken one' elsewhere =>
    cases Library.ok_inj (one'.symm.trans one)
    exact .inl ⟨rfl, .inl elsewhere⟩
  | listens read' listens =>
    cases Library.ok_inj (read'.symm.trans read)
    cases listens.symm.trans state
  | refused one' read' refusal =>
    cases Library.ok_inj (one'.symm.trans one)
    cases Library.ok_inj (read'.symm.trans read)
    obtain ⟨port, unspecified, invalid⟩ := valid
    simp [TcpEffect.openActiveRefusal, state, port, unspecified, invalid] at refusal
  | busy read' no => exact .inr (.inl ⟨rfl, .inr (.inl (last_of_busy closed (none_of_refused rel rfl run (none_ rfl)) read' no))⟩)
  | full one' no =>
    cases Library.ok_inj (one'.symm.trans one)
    exact .inr (.inl ⟨rfl, .inr (.inr ⟨⟨row, slot, named⟩, no⟩)⟩)
  | cookie one' queued =>
    cases Library.ok_inj (one'.symm.trans one)
    exact .inl ⟨rfl, .inr queued⟩

#print axioms RowStands.of_abort
#print axioms ResetHeld.on_record
#print axioms ResetsHeld.on_record
#print axioms CookieQueued.on_record
#print axioms open_passive_refused
#print axioms open_active_refused

end TcpTop
