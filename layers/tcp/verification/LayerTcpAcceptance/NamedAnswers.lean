import LayerTcpAcceptance.CallAnswers
import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Top.Answers.Reading
import TcpLayer.Top.Answers.Receive

/-! # The answers to calls on a name, in the invariant's reading

The rows of the host and the last connection log of each name (`TcpLayer.Top.Answers`) give the
answers of `NamedAnswer` to ABORT, RECEIVE, RELEASE, SET and STATUS on a name whose row holds it. Not
here: SEND and CLOSE, any other reading of the log, and that a name the application holds has its
row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock TcpEffect
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeArriveDispatch TcpLayerTopCloseSpec
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {row : conn.Conn Bf Rn} {inc : Inc Msg} {who : TcpName} {now : U64} {answer : TcpHostAnswer}

/-! ## The last log, and what stands -/

theorem lastLog_of_last {logs : List (Inc Msg)} (last : logs.getLast? = some inc)
    (some_ : inc.log ≠ []) : lastLog logs = some inc := by
  obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.mp last
  simp [lastLog, List.filter_append, some_]

theorem log_ne_nil_of_ended (over : ended inc.proto = true) : inc.log ≠ [] := by
  intro none_
  change ended (proj (entries inc.log)) = true at over
  rw [none_] at over
  cases over

theorem log_ne_nil_of_active {slot : Usize}
    (active : ActiveRowInc deviceMtu mem laws s cs l slot row inc) : inc.log ≠ [] := by
  intro none_
  have matched := active.2.2.2
  by_cases listens : row.state = .Listen
  · have heard := (matched.listen_sync listens).2.1
    rw [none_] at heard
    cases heard
  · have four : HasFourTuple row.state := by
      have open_ := active.2.1
      cases state : row.state <;> trivial
    have live := (matched.live_sync four).1
    rw [none_] at live
    simp [connectionLive, entries, proj, TcpLayerCookieTrace.phase_nil] at live

/-- What stands for the name of a row that is not CLOSED. -/
theorem stands_of_active {slot : Usize}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s slot row) (open_ : row.state ≠ .Closed) :
    standsOf (recordAt cs (toHostLog l) (slotRecordId slot row)) =
      match row.state with | .Listen => .listens | _ => .connected := by
  by_cases listens : row.state = .Listen
  · rw [recordAt_listen reads rows present listens, listens]
    rfl
  · have four : HasFourTuple row.state := by
      cases state : row.state <;> trivial
    rw [recordAt_tcb reads rows present four]
    cases state : row.state <;> first | rfl | exact absurd state listens

/-- Nothing stands for a name whose last log ended. -/
theorem stands_of_ended {nm : Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (named : nm ∈ names (toHostLog l)) (last : (cs nm).getLast? = some inc)
    (over : ended inc.proto = true) :
    standsOf (recordAt cs (toHostLog l) nm) = .closed := by
  rcases recordAt_of_mem_names reads rows named with none_ | ⟨i, row, slot, rfl, listens, -⟩ |
      ⟨i, row, slot, rfl, four, -⟩
  · rw [none_]
    rfl
  · obtain ⟨-, inc', last', matched, -⟩ := (rows.slot_wf i row slot).listener listens
    obtain rfl := Option.some.inj (last.symm.trans last')
    exact Bool.noConfusion (over.symm.trans matched.not_ended)
  · obtain ⟨inc', last', matched, -⟩ := slot_tcb_inc rows slot four
    obtain rfl := Option.some.inj (last.symm.trans last')
    exact Bool.noConfusion (over.symm.trans matched.not_ended)

/-! ## The time a call has reached -/

theorem exists_time_of_le_latest {receiveBytes : Usize} {t : Nat} (positive : 0 < t)
    (seen : t ≤ (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l) :
    ∃ e ∈ l, ∃ at_, CallsEv.time e = some at_ ∧ t ≤ at_ := by
  induction l with
  | nil => exact absurd seen (Nat.not_le.mpr positive)
  | cons e rest ih =>
    simp only [Rfc.latest] at seen
    rcases le_max_iff.mp seen with here | later
    · cases time : CallsEv.time e with
      | none =>
        change t ≤ (CallsEv.time e).getD 0 at here
        rw [time] at here
        exact absurd here (Nat.not_le.mpr positive)
      | some at_ =>
        change t ≤ (CallsEv.time e).getD 0 at here
        rw [time] at here
        exact ⟨e, List.mem_cons_self, at_, time, here⟩
    · obtain ⟨e', member, found⟩ := ih later
      exact ⟨e', List.mem_cons_of_mem _ member, found⟩

/-! ## The answers -/

/-- ABORT on a connection. -/
theorem abort_named {log : List TcpSettleEv} (base : project log = l)
    (clock : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s l)
    (bounds : NotBeforeInv deviceMtu mem laws s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation)
    (run : Tcp.host_abort mem (stepped s now) (effNow s now) who = ok (answer, s'))
    {stands : Stands} (stand : stands ≠ .closed) :
    AbortAnswer inc.agreed (entries inc.log) (Reached log now) answer stands := by
  have holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
      who.row = ok (some row) := by
    rw [stepped_eq]
    exact active.1.choose_spec.2.2
  obtain ⟨-, ongoing, over⟩ := abort_answer laws.rows holds run
  suffices answer = .Taken ∨ (answer = .Refused .ConnectionDoesNotExist ∧
      timeWait inc.agreed inc.proto = true ∧
      Reached log now (twAnchor inc.agreed inc.proto + 2 * mslMs)) by
    cases stands with
    | closed => exact absurd rfl stand
    | listens | connected => exact this
  cases due : isTimeWaitDue row (effNow s now) with
  | false => exact .inl (ongoing ⟨active.2.1, named⟩ due)
  | true =>
    obtain ⟨waits, ran⟩ := time_wait_over bounds clock.clock_lt_far active due
    refine .inr ⟨over ⟨active.2.1, named⟩ due, waits, ran.imp_right fun seen => ?_⟩
    rw [clock.clock_eq] at seen
    rw [base]
    exact exists_time_of_le_latest (by unfold mslMs; omega) seen

/-- RECEIVE on a connection. -/
theorem receive_named {count : Usize}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l who.row row inc)
    (named : ownsName row who.generation)
    (run : Tcp.host_receive mem (stepped s now) (effNow s now) who count = ok (answer, s'))
    {stands : Stands} (stand : stands ≠ .closed) :
    ReceiveAnswer inc.agreed (entries inc.log) count.val answer stands := by
  obtain ⟨-, owned⟩ := receive_answer rows (by rw [stepped_eq]) active.1 run
  obtain ⟨refused, gives⟩ := owned named
  obtain ⟨octets, some_, none_⟩ := receive_open reads rows active
  unfold ReceiveAnswer
  change if 0 < unread inc.agreed (entries inc.log) then
      ∃ n, answer = .Received n ∧ n.val = min count.val (unread inc.agreed (entries inc.log)) else _
  rw [octets]
  split
  · next more => exact gives (some_ more)
  · next empty =>
    have empty : row.recv_buffer.len.val = 0 := by omega
    have refusal := none_ empty
    split
    · next fin =>
      rw [ite_eq_left fin] at refusal
      obtain ⟨told, said, is⟩ := refused _ refusal
      rw [tcp_error_of_eq] at said
      obtain rfl := Library.ok_inj said
      exact is
    · next fin =>
      rw [ite_eq_right fin] at refusal
      obtain ⟨n, is, octets⟩ := gives refusal
      cases stands with
      | closed => exact absurd rfl stand
      | listens | connected => exact ⟨n, is, by rw [octets, empty]; omega⟩

/-- RECEIVE on a connection that ended and was not given up. -/
theorem receive_named_ended {count : Usize}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s who.row row) (closed : row.state = .Closed)
    (kept : ClosedRowHeld (bufLaw laws) row inc) (after : heldAfterEnd (entries inc.log) = true)
    (named : ownsName row who.generation)
    (run : Tcp.host_receive mem (stepped s now) (effNow s now) who count = ok (answer, s')) :
    ReceiveAnswer inc.agreed (entries inc.log) count.val answer .closed := by
  obtain ⟨-, owned⟩ := receive_answer rows (by rw [stepped_eq]) present run
  obtain ⟨refused, gives⟩ := owned named
  obtain ⟨octets, some_, none_⟩ := receive_ended closed kept after
  unfold ReceiveAnswer
  change if 0 < unread inc.agreed (entries inc.log) then
      ∃ n, answer = .Received n ∧ n.val = min count.val (unread inc.agreed (entries inc.log)) else _
  rw [octets]
  split
  · next more => exact gives (some_ more)
  · next empty =>
    obtain ⟨e, told, refusal, said, why⟩ := none_ (by omega)
    obtain ⟨told', said', is⟩ := refused e refusal
    obtain rfl := Library.ok_inj (said'.symm.trans said)
    split
    · next fin =>
      rw [ite_eq_left fin] at why
      rw [is, why]
    · next fin =>
      rw [ite_eq_right fin] at why
      rcases why with ⟨e', matches_, report⟩ | ⟨rfl, nothing⟩
      · exact .inl ⟨_, e', is, matches_, report⟩
      · exact .inr ⟨is, nothing⟩

/-- STATUS, on a row the name holds. -/
theorem status_named
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s who.row row) (named : ownsName row who.generation)
    (run : Tcp.host_status mem (stepped s now) who = ok answer) :
    (row.state = .Closed → StatusAnswer answer .closed) ∧
    (row.state ≠ .Closed → ∀ stands, stands ≠ Stands.closed → StatusAnswer answer stands) := by
  have holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
      who.row = ok (some row) := by
    rw [stepped_eq]
    exact present.choose_spec.2.2
  obtain ⟨given, ran, answers⟩ := host_status_spec laws (stepped s now) who (by
    intro other read
    obtain rfl := Option.some.inj (Library.ok_inj (holds.symm.trans read))
    exact (rows.slot_wf who.row row present).send_ring)
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  rcases answers with ⟨other, read, -, open_, -, -, status, -, is⟩ | ⟨none_ | ⟨other, read, why⟩, is⟩
  · obtain rfl := Option.some.inj (Library.ok_inj (holds.symm.trans read))
    refine ⟨fun closed => absurd closed open_, fun _ stands stand => ?_⟩
    cases stands with
    | closed => exact absurd rfl stand
    | listens | connected => exact ⟨status, is⟩
  · cases Library.ok_inj (holds.symm.trans none_)
  · obtain rfl := Option.some.inj (Library.ok_inj (holds.symm.trans read))
    refine ⟨fun _ => is, fun open_ => ?_⟩
    rcases why with other | closed
    · exact absurd named other
    · exact absurd closed open_

/-- RELEASE and SET, from what the row answers. -/
theorem taken_named (named : ownsName row who.generation)
    (said : (¬ namesLiveRow who row → answer = .Refused .ConnectionDoesNotExist) ∧
      (namesLiveRow who row → answer = .Taken)) :
    (row.state = .Closed → TakenUnlessClosed answer .closed) ∧
    (row.state ≠ .Closed → ∀ stands, stands ≠ Stands.closed → TakenUnlessClosed answer stands) := by
  refine ⟨fun closed => said.1 fun live => live.1 closed, fun open_ stands stand => ?_⟩
  cases stands with
  | closed => exact absurd rfl stand
  | listens | connected => exact said.2 ⟨open_, named⟩

end TcpLayerAcceptance
