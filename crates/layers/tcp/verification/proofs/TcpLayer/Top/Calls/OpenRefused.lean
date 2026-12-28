import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Calls.OpenKeeps

/-! # An OPEN refused on a CLOSED row

"If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). With no
report waiting for its user, the cause is one of these:

* the host has issued its last name,
* the row owes the reset of its last connection and the ring of resets is full (`ResetHeld`), or
* for an active OPEN also, the ring holds a reset between the same ends.

An active OPEN is refused with "connection already exists" where another row has a connection between its ends.

`ResetHeld.on_record` and `OwesResets.on_record`: the log says so too. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpName TcpBound TcpError)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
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

/-- The host owes a reset, in its ring or on a row. -/
def OwesResets (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  0 < s.owed_len.val ∨ ∃ i row, SlotSome mem s i row ∧ row.reset ≠ .None

theorem RowStands.of_keeps (stands : RowStands mem s issued nm state) (keeps : OpenKeeps mem s s') :
    RowStands mem s' issued nm state := by
  obtain ⟨last, row, slot, rest⟩ := stands
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨keeps.generation.trans last, _, late, rest⟩

theorem ResetHeld.of_keeps (held : ResetHeld laws s nm) (keeps : OpenKeeps mem s s') : ResetHeld laws s' nm := by
  obtain ⟨row, slot, named, owes, full⟩ := held
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth _ row slot
  exact ⟨_, late, named, owes, by rw [keeps.owed, keeps.owed_len]; exact full⟩

theorem OwesResets.of_keeps (owes : OwesResets mem s) (keeps : OpenKeeps mem s s') : OwesResets mem s' := by
  rcases owes with ring | ⟨i, row, slot, owes⟩
  · exact .inl (keeps.owed_len ▸ ring)
  · obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth i row slot
    exact .inr ⟨i, _, late, owes⟩

/-- A connection of another row stays one. -/
theorem TakenElsewhere.of_keeps {at_ : Usize} {ends : conn.Ends} (taken : TakenElsewhere mem s at_ ends)
    (keeps : OpenKeeps mem s s') : TakenElsewhere mem s' at_ ends := by
  obtain ⟨i, row, other, slot, four, same⟩ := taken
  obtain ⟨_, late, _, rfl⟩ := keeps.rows.forth i row slot
  exact ⟨i, _, other, late, four, same⟩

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
  exact ⟨(TcpLayerGeneration.host_abort_generation abort).trans last, later, there, same, held.orphaned.trans owned,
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

theorem OwesResets.on_record (owes : OwesResets mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ st, owedState (project log) = some st ∧ st ≠ .empty := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨st, state, count, -, -, -, back⟩ := base.host_queue.owed_match
  refine ⟨st, state, ?_⟩
  rintro rfl
  rcases owes with ring | ⟨i, row, slot, owes⟩
  · exact absurd count.symm (Nat.ne_of_gt ring)
  · cases reset : row.reset with
    | None => exact owes reset
    | Owed =>
      obtain ⟨_, member, -⟩ := back i row _ _ _ _ _ _ _ slot reset
      cases member

/-- A CLOSED row with no report waiting cannot be opened: no name is left, or it holds its reset. -/
private theorem reset_of_busy (closed : RowStands mem s issued nm .Closed) (none_ : NoReports mem s)
    {row : conn.Conn Bf Rn} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row))
    (no : ¬ CanReopen laws s row) : issued = core.num.U64.MAX ∨ ResetHeld laws s nm := by
  obtain ⟨rfl, _, slot, named, -⟩ := closed
  cases Library.ok_inj (slot.choose_spec.2.2.symm.trans read)
  refine Classical.or_iff_not_imp_left.mpr fun left => ⟨row, slot, named, ?_⟩
  by_contra room
  exact no ⟨left, none_ _ _ slot, fun owes => Nat.lt_of_not_le fun full => room ⟨owes, full⟩⟩

theorem open_passive_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64} {port : U16}
    {bound : TcpBound} {e : TcpError} (closed : RowStands mem s issued nm .Closed)
    (none_ : e = .InsufficientResources → NoReports mem s)
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s')) :
    issued = core.num.U64.MAX ∨ ResetHeld laws s nm := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨-, row, slot, -, -, state⟩ := id closed
  have read := slot.choose_spec.2.2
  cases (call_open_passive_says base.toRel run).1 with
  | vacant vacant => cases Library.ok_inj (vacant.symm.trans read)
  | listens read' listens =>
    cases Library.ok_inj (read'.symm.trans read)
    cases listens.symm.trans state
  | connected read' four =>
    cases Library.ok_inj (read'.symm.trans read)
    change HasFourTuple row.incarnation.state at four
    rw [state] at four
    exact four.elim
  | busy read' no => exact reset_of_busy closed (none_ rfl) read' no

/-- `valid`: the remote end is one a connection may go to. -/
theorem open_active_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {net : fictionet_proto_tcp.segment.Network} {e : TcpError}
    (one : network_of la ra = ok (some net))
    (valid : rp ≠ 0#u16 ∧ TcpEffect.unspecifiedRemote net = false ∧ TcpEffect.invalidRemote net = false)
    (closed : RowStands mem s issued nm .Closed) (none_ : e = .InsufficientResources → NoReports mem s)
    (run : Tcp.host_call mem s now (.OpenActive nm.row la lp ra rp) = ok (.Refused e, s')) :
    e = .ConnectionAlreadyExists ∧ TakenElsewhere mem s nm.row ⟨net, lp, rp⟩ ∨
      e = .InsufficientResources ∧ (issued = core.num.U64.MAX ∨ OwesResets mem s) ∨
      e = .ConnectionIllegal ∧ lp = 0#u16 := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨-, row, slot, -, -, state⟩ := id closed
  have read := slot.choose_spec.2.2
  cases (call_open_active_says base.toRel run).1 with
  | localPort zero => exact .inr (.inr ⟨rfl, zero⟩)
  | versions mixed => cases Library.ok_inj (mixed.symm.trans one)
  | vacant vacant => cases Library.ok_inj (vacant.symm.trans read)
  | taken one' elsewhere =>
    cases Library.ok_inj (one'.symm.trans one)
    exact .inl ⟨rfl, elsewhere⟩
  | listens read' listens =>
    cases Library.ok_inj (read'.symm.trans read)
    cases listens.symm.trans state
  | refused one' read' refusal =>
    cases Library.ok_inj (one'.symm.trans one)
    cases Library.ok_inj (read'.symm.trans read)
    obtain ⟨port, unspecified, invalid⟩ := valid
    simp [TcpEffect.openActiveRefusal, state, port, unspecified, invalid] at refusal
  | busy read' no =>
    exact .inr (.inl ⟨rfl, (reset_of_busy closed (none_ rfl) read' no).imp_right fun ⟨_, late, _, owes, _⟩ =>
      .inr ⟨_, _, late, owes⟩⟩)
  | reset _ queued =>
    obtain ⟨_, inside, -⟩ := queued
    exact .inr (.inl ⟨rfl, .inr (.inl (Nat.zero_lt_of_lt inside))⟩)

#print axioms RowStands.of_abort
#print axioms ResetHeld.on_record
#print axioms OwesResets.on_record
#print axioms open_passive_refused
#print axioms open_active_refused

end TcpTop
