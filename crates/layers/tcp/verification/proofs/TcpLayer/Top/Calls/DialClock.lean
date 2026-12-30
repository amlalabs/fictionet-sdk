import TcpLayer.Top.Calls.DialSyn
import TcpLayer.Top.Calls.DialsNumbered
import TcpLayer.Top.Calls.NumberClock
import TcpLayer.Top.Calls.NumbersFrom
import TcpLayer.Top.Join.OpenOthers

/-! # When the clock gives a dial its number

`DialClock mem s nm chosen` says what is known of the number of the dial `nm`. An OPEN leaves it without one
(`DialClock.of_open`), and so does every call of the application after it (`DialClock.of_host_call`). A run of calls that
may choose a number chooses it at a time of the run (`DialClock.step`, `NumbersFrom.new_number`). Then the number stays
(`DialRow.stays`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept
open fictionet_interface_streams.tcp (TcpName TcpHostCall)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {nm : TcpName}
  {old row : conn.Conn Bf Rn} {pair : Lookup.Pair Address} {time : Nat} {now : U64}

/-- The row was opened actively. It has no number yet, or the one that the clock gave at `time`, in microseconds. -/
def DialRow (chosen : Option Nat) (row : conn.Conn Bf Rn) : Prop :=
  row.incarnation.opened = .Active ∧ match chosen with
    | none => row.incarnation.isn = .Due
    | some time => row.incarnation.isn = .Seated ∧ row.incarnation.isn_chosen_at.val = time

/-- Each open row of `nm` is one of a dial, with what is known of its number. -/
def DialClock (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (chosen : Option Nat) : Prop :=
  ∀ row, SlotSome mem s nm.row row → row.generation = nm.generation → row.incarnation.state ≠ .Closed → DialRow chosen row

/-- A dial stays a dial. -/
theorem DialRow.opened_after {chosen : Option Nat} (had : DialRow chosen old) (onward : Onward old row) :
    row.incarnation.opened = .Active := onward.dial.opened.trans had.1

/-- **The number of a dial stays**, also when the row closes. -/
theorem DialRow.stays (had : DialRow (some time) old) (onward : Onward old row) (passive : PassiveListen old) :
    DialRow (some time) row := by
  have still := had.opened_after onward
  obtain ⟨active, seated, at_⟩ := had
  have numbers := ((onward.dial.dialed still).resolve_left fun listens =>
    nomatch active.symm.trans (passive listens)).2 seated
  simp only [TcpEffect.numbering, Prod.mk.injEq] at numbers
  exact ⟨still, numbers.2.1.trans seated, (congrArg (·.val) numbers.2.2.2.1).trans at_⟩

theorem DialClock.stays (clock : DialClock mem s nm (some time)) (marked : DialsMarked mem s) (kept : NameKept mem s s' nm) :
    DialClock mem s' nm (some time) := fun row slot same open_ =>
  let ⟨old, prior, was, onward⟩ := kept row slot same
  (clock old prior was (open_ ∘ onward.closed)).stays onward (marked _ old prior).1

/-- The log has the active OPEN of `nm` between the sockets of `pair`, to a port. -/
def DialTo (l : List TcpSettleEv) (nm : TcpName) (pair : Lookup.Pair Address) : Prop :=
  pair.remoteSocket.port ≠ 0 ∧ ∃ x, .conn (tcpNameId nm) x ∈ toHostLog (project l) ∧ Dials pair x

theorem OpenQuiet.dialTo (dialled : OpenQuiet l nm pair) : DialTo l nm pair :=
  let ⟨_, _, _, _, opened⟩ := dialled.opened
  ⟨dialled.port, _, opened, _, _, _, _, rfl⟩

theorem DialTo.append (on : DialTo l nm pair) : DialTo (l ++ es) nm pair :=
  ⟨on.1, on.2.imp fun _ => .imp_left fun opened => by
    rw [project_append, toHostLog_append]; exact List.mem_append_left _ opened⟩

/-- Where a dial had no number, it still has none, or one of a time in `times`. A row without a peer is left out. -/
def NewNumber (times : U64 → Prop) (old row : conn.Conn Bf Rn) : Prop :=
  PassiveListen old → row.incarnation.opened = .Active → row.incarnation.isn = .Seated →
    row.incarnation.ends.remote_port = 0#u16 ∨ old.incarnation.isn = .Seated ∨ times row.incarnation.isn_chosen_at

theorem NewNumber.of_kept {seat : Seat} {times : U64 → Prop} {old row : conn.Conn Bf Rn} (number : NumberKept seat row old)
    (within : ∀ ends time n, seat.numbers ends time n → times time) : NewNumber times old row := fun passive active seated =>
  (number.seated seated).imp_right fun
    | .inl ⟨_, _, of_, _⟩ => .inr (within _ _ _ of_)
    | .inr (.inl cookie) => nomatch active.symm.trans (cookie.2 passive)
    | .inr (.inr had) => .inl had.1

/-- After a step the dial has no number yet, or one of a time in `times`. -/
theorem DialRow.step {times : U64 → Prop} (had : DialRow none old) (onward : Onward old row) (passive : PassiveListen old)
    (number : NewNumber times old row) (port : row.incarnation.ends.remote_port ≠ 0#u16) : row.incarnation.opened = .Active ∧
      (row.incarnation.isn = .Due ∨ row.incarnation.isn = .Seated ∧ times row.incarnation.isn_chosen_at) := by
  have still := had.opened_after onward
  refine ⟨still, ?_⟩
  cases isn : row.incarnation.isn with
  | Due => exact .inl rfl
  | Seated =>
    exact .inr ⟨rfl, ((number passive still isn).resolve_left port).resolve_left fun was => nomatch had.2.symm.trans was⟩

/-- An open row of a dial has the port of its peer. -/
theorem DialTo.port_of_open (on : DialTo l nm pair) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s nm.row row) (same : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed)
    (dialled : row.incarnation.state ≠ .Listen) : row.incarnation.ends.remote_port ≠ 0#u16 := fun none_ => by
  obtain ⟨port, _, opened, _, _, _, _, rfl⟩ := on
  obtain ⟨_, _, _, row_, is⟩ := dialledRow_of_open rel opened slot same open_
  have ends := (row_.active.2.2.2.pair_eq (by cases state : row.state <;> trivial)).trans is
  exact port (by simpa [endsToPair, none_] using congrArg (·.remoteSocket.port) ends.symm)

/-- **A run that may choose numbers** leaves the dial without one, or with one of a time in `times`. -/
theorem DialClock.step {times : U64 → Prop} (clock : DialClock mem s nm none) (marked : DialsMarked mem s)
    (kept : NameKept mem s s' nm)
    (back : ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧ NewNumber times old row)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' l h) (on : DialTo l nm pair) (slot : SlotSome mem s' nm.row row)
    (same : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) : row.incarnation.opened = .Active ∧
      (row.incarnation.isn = .Due ∨ row.incarnation.isn = .Seated ∧ times row.incarnation.isn_chosen_at) := by
  obtain ⟨old, prior, was, onward⟩ := kept row slot same
  obtain ⟨_, prior', number⟩ := back _ row slot
  obtain rfl := SlotSome.unique prior prior'
  have had := clock old prior was (open_ ∘ onward.closed)
  have passive := (marked _ old prior).1
  have dialled := ((onward.dial.dialed (had.opened_after onward)).resolve_left fun listens =>
    nomatch had.1.symm.trans (passive listens)).1
  exact had.step onward passive number (on.port_of_open rel slot same open_ dialled)

/-- A step that chooses no number. -/
theorem DialClock.quiet (clock : DialClock mem s nm none) (marked : DialsMarked mem s) (kept : NameKept mem s s' nm)
    (back : ∀ i row, SlotSome mem s' i row → ∃ old, SlotSome mem s i old ∧ NewNumber (fun _ => False) old row)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' l h) (on : DialTo l nm pair) : DialClock mem s' nm none :=
  fun _ slot same open_ => (clock.step marked kept back rel on slot same open_).imp_right (·.resolve_right And.right)

/-- **A run of calls that may choose numbers** gives one at a time of the run, or none. -/
theorem NumbersFrom.new_number {start : Nat} (numbers : NumbersFrom mem start s s') {i : Usize} (slot : SlotSome mem s' i row) :
    ∃ old, SlotSome mem s i old ∧ NewNumber (fun time => ∃ ms, start ≤ ms ∧ ms ≤ s'.clock.val ∧
      time.val = numberClock ms s.micros) old row :=
  let ⟨n, counted, inside, read⟩ := slot
  let ⟨old, prior, number⟩ := numbers.rows i row read
  ⟨old, ⟨n, numbers.count.symm.trans counted, inside, prior⟩,
    .of_kept number fun _ _ _ ⟨now, from_, upTo, chosen, _⟩ =>
      ⟨now.val, from_, upTo, chosen ▸ isnTime_val now s.micros⟩⟩

/-- The setting that offers ECN leaves the numbers. -/
theorem offer_numbers (laws : TcpStorageLaws mem) {slot : TcpName} {answer}
    (run : Tcp.host_call mem s now (.Set slot (.Ecn true)) = ok (answer, s')) :
    RowsRel mem (fun _ old row => NumberKept default row old) s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (RowsRel.of_rows (R := fun _ old row => row = old) (fun _ _ => rfl) (step_clock_rows clock).1).comp
    (S := fun _ old row => NumberKept default row old) ?_ fun _ _ _ _ same kept => same ▸ kept
  refine .of_host_set laws (fun _ => .same rfl) (fun {old _ _} _ _ applied => ?_) run
  rw [TcpLayerTopHandshakeRowSpecs.apply_setting_ecn_readback] at applied
  rcases TcpLayerWalk.ite_cases applied with ⟨-, refresh⟩ | ⟨-, same⟩
  · have number : NumberKept default _ _ :=
      («fictionet_layer_tcp.conn.Conn.refresh_cold_mask» (seat := default) refresh).number.trans (c := old) (.same rfl)
    exact ⟨number, number.written⟩
  · obtain rfl := Library.ok_inj same
    exact ⟨.same rfl, .same rfl⟩

/-- **No call of the application gives a dial its number.** -/
theorem DialClock.of_host_call (clock : DialClock mem s nm none) (marked : DialsMarked mem s)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (on : DialTo l nm pair)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {q : TcpSettleCall} {a : TcpSettleAnswer}
    (run : (tcpHostApiWithSettleOn mem deviceMtu).call s now q = ok (a, s')) : DialClock mem s' nm none := by
  refine clock.quiet marked (.of_api rel (mem_names_of_conn_mem on.2.choose_spec.1) run) (fun i row slot => ?_) rel' on.append
  by_cases offers : ∃ call, q = .inl call ∧ OffersEcn call.1
  · obtain ⟨⟨_, _⟩, rfl, _, rfl⟩ := offers
    obtain ⟨⟨_, _⟩, inner, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    obtain ⟨⟨_, _⟩, host, inner⟩ := Library.bind_ok_inv inner
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj inner
    exact ((offer_numbers laws host).back i row slot).imp fun _ => .imp_right fun number => .of_kept number fun _ _ _ => id
  · obtain ⟨-, _, inv, -⟩ := rel
    -- No time is after the clock that the call leaves.
    have table := (settle_call_kept (scope := ⟨s'.clock.val + 1, True, True, True⟩) inv run
      (fun call is offer => offers ⟨call, is, offer⟩) fun _ _ _ => trivial).table
    obtain ⟨n, counted, inside, read⟩ := slot
    obtain ⟨old, prior, -, -, number⟩ := table.rows i row read
    exact ⟨old, ⟨n, table.count.symm.trans counted, inside, prior⟩,
      .of_kept number fun _ _ _ ⟨_, late, early, _⟩ => absurd (late.trans early) (by simp)⟩

/-- A write on a row of the table that chooses no number. -/
theorem DialClock.of_write (clock : DialClock mem s nm none) (marked : DialsMarked mem s) (kept : NameKept mem s s' nm)
    {at_ : Usize} {old new : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (number : NumberKept default new old) (written : s'.rows = back (some new))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s' l h) (on : DialTo l nm pair) : DialClock mem s' nm none :=
  clock.quiet marked kept (RowsRel.of_write laws place written (fun _ _ _ _ seated => .inr (.inl seated))
    (.of_kept number fun _ _ _ => id)).back rel on

/-- **An active OPEN** leaves its connection without a number. -/
theorem DialClock.of_open (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {place : Usize}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    (run : Tcp.host_call mem s now (.OpenActive place la lp ra rp) = ok (.Named nm, s')) : DialClock mem s' nm none := by
  obtain ⟨-, _, base, -⟩ := rel
  have named : nm.row = place := by cases (TcpLayerAnswers.call_open_active_says base.toRel run).1; rfl
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, refused⟩, -⟩ | ⟨-, _, _, _, _, _, _, _, -, -, -, select, opened, written, -⟩ := open_active_rows laws run
  · cases refused
  intro row ⟨_, _, _, read⟩ _ _
  rw [written, named, (laws.rows.2.1 _ _ _ _ select _).2, ite_eq_left rfl] at read
  obtain rfl := Option.some.inj (Library.ok_inj read)
  cases (TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp opened with
  | opened _ _ _ _ _ _ starts _ refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq _ _ _ _ _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    exact (TcpEffect.start_sending_fresh starts).2.imp_right And.left

#print axioms DialClock.stays
#print axioms DialClock.step
#print axioms NumbersFrom.new_number
#print axioms DialClock.of_host_call
#print axioms DialClock.of_write
#print axioms DialClock.of_open

end TcpTop
