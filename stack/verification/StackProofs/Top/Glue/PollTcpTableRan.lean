import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpHostIgnoresMtu
import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Effect.Sockets.TcpTableClockKept

/-! # One table call as its host calls

`TcpTableRan` says that the way from one TCP table to the next is a list of host
calls. It is read at the interface's device MTU: no call but an active open reads
the host's own, and that one writes the interface's first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (OpensWithin TcpSettleCall TcpSettleAnswer holderRow tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp) in
/-- The way from `before` to `after` is a list of host calls at the clock of the table, whose OPENs and
settlements ask for rows of `opens`. The table keeps its clock. -/
def TcpTableRan (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (mtu : U32) (opens : Usize → Prop) (timed : Bool)
    (before after : TcpSocks) : Prop :=
  (∃ calls, TcpHostRan TcpMem laws mtu opens timed before.now (tcpAtMtu before.host mtu) calls (tcpAtMtu after.host
    mtu)) ∧
    (after.host.device_mtu = before.host.device_mtu ∨ after.host.device_mtu = mtu) ∧ after.now = before.now

variable {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32}
  {opens : Usize → Prop} {timed : Bool}
  {one two three : sockets.tcp.TcpSockets TM TE B G C O}

variable (tcp) in
/-- The way from `before` to `after` is the host calls `calls`, in order, at the clock of the table, whose
OPENs and settlements ask for rows of `opens`. The table keeps its clock. -/
def TcpTableRanCalls (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (mtu : U32) (opens : Usize → Prop) (timed : Bool)
    (before : TcpSocks) (calls : List (TcpSettleCall × TcpSettleAnswer)) (after : TcpSocks) : Prop :=
  TcpHostRan TcpMem laws mtu opens timed before.now (tcpAtMtu before.host mtu) calls (tcpAtMtu after.host mtu) ∧
    (after.host.device_mtu = before.host.device_mtu ∨ after.host.device_mtu = mtu) ∧ after.now = before.now

variable {calls more : List (TcpSettleCall × TcpSettleAnswer)}

theorem TcpTableRanCalls.ran (named : TcpTableRanCalls tcp laws mtu opens timed one calls two) :
    TcpTableRan tcp laws mtu opens timed one two :=
  ⟨⟨calls, named.1⟩, named.2⟩

theorem TcpTableRanCalls.refl (table : TcpSocks) : TcpTableRanCalls tcp laws mtu opens timed table
    [] table := ⟨.nil _, .inl rfl, rfl⟩

theorem TcpTableRanCalls.trans (first : TcpTableRanCalls tcp laws mtu opens timed one calls two)
    (then_ : TcpTableRanCalls tcp laws mtu opens timed two more three) : TcpTableRanCalls tcp laws mtu opens timed one
      (calls ++ more) three :=
  ⟨first.1.trans (by have next := then_.1; rw [first.2.2] at next; exact next), then_.2.1.elim (fun same =>
    first.2.1.imp same.trans same.trans) .inr,
    then_.2.2.trans first.2.2⟩

/-- A step that leaves the host alone. -/
theorem TcpTableRanCalls.of_host (same : two.host = one.host) (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one [] two :=
  ⟨by rw [same]; exact .nil _, .inl (by rw [same]), clock⟩

theorem TcpTableRanCalls.then_host (first : TcpTableRanCalls tcp laws mtu opens timed one calls two)
    (same : three.host = two.host)
    (clock : three.now = two.now := by rfl) : TcpTableRanCalls tcp laws mtu opens timed one calls three := by
  have all := first.trans (.of_host (laws := laws) (mtu := mtu) same clock)
  rwa [List.append_nil] at all

/-- One host call. -/
theorem TcpTableRanCalls.of_call {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (admitted : (tcpHostApiWithSettleOn TcpMem mtu).admits (tcpAtMtu one.host mtu) question)
    (within : OpensWithin opens question)
    (ran : (tcpHostApiWithSettleOn TcpMem mtu).call (tcpAtMtu one.host mtu) one.now question =
      ok (answer, tcpAtMtu two.host mtu))
    (kept : two.host.device_mtu = one.host.device_mtu ∨ two.host.device_mtu = mtu)
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one [(question, answer)] two := ⟨.call admitted within ran (.nil _),
      kept, clock⟩

theorem TcpTableRan.refl (table : TcpSocks) : TcpTableRan tcp laws mtu opens timed table table :=
    (TcpTableRanCalls.refl table).ran

theorem TcpTableRan.trans (first : TcpTableRan tcp laws mtu opens timed one two)
    (then_ : TcpTableRan tcp laws mtu opens timed two three) :
    TcpTableRan tcp laws mtu opens timed one three := by
  obtain ⟨⟨calls, ran⟩, kept⟩ := first
  obtain ⟨⟨more, ran'⟩, kept'⟩ := then_
  exact (TcpTableRanCalls.trans ⟨ran, kept⟩ ⟨ran', kept'⟩).ran

/-- A step that leaves the host alone. -/
theorem TcpTableRan.of_host (same : two.host = one.host) (clock : two.now = one.now := by rfl) :
    TcpTableRan tcp laws mtu opens timed one two := (TcpTableRanCalls.of_host same clock).ran

theorem TcpTableRan.then_host (first : TcpTableRan tcp laws mtu opens timed one two) (same : three.host = two.host)
    (clock : three.now = two.now := by rfl) : TcpTableRan tcp laws mtu opens timed one three :=
  first.trans (.of_host same clock)

/-- The host's MTU is the interface's from the first active open on. -/
theorem TcpTableRan.mtu_set (ran : TcpTableRan tcp laws mtu opens timed one two) (set : one.host.device_mtu = mtu) :
    two.host.device_mtu = mtu := ran.2.1.elim (fun same => same.trans set) id

/-- One host call. -/
theorem TcpTableRan.of_call {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (admitted : (tcpHostApiWithSettleOn TcpMem mtu).admits (tcpAtMtu one.host mtu) question)
    (within : OpensWithin opens question)
    (ran : (tcpHostApiWithSettleOn TcpMem mtu).call (tcpAtMtu one.host mtu) one.now question =
      ok (answer, tcpAtMtu two.host mtu))
    (kept : two.host.device_mtu = one.host.device_mtu ∨ two.host.device_mtu = mtu)
    (clock : two.now = one.now := by rfl) :
    TcpTableRan tcp laws mtu opens timed one two := (TcpTableRanCalls.of_call admitted within ran kept clock).ran

/-- What a call that carries no octets is given. -/
def tcpNoOctets : Slice U8 := Slice.from [] (by decide)

/-- The host calls that carry no octets. -/
def TcpCallPlain (call : fictionet_interface_streams.tcp.TcpHostCall) : Prop :=
  (∀ nm n u, call ≠ .SendWritten nm n u) ∧ ∀ nm n, call ≠ .ReceiveRead nm n

private theorem inPlace_plain {host next : Tcp TM B G C O} {now : U64}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (plain : TcpCallPlain call) (ran : Tcp.host_call TcpMem host now call = ok (answer, next)) (none_ : Slice U8) :
    (tcpHostApiWithSettleOn TcpMem mtu).call host now (.inl (call, none_)) = ok (.inl (answer, []), next) := by
  dsimp only [tcpHostApiWithSettleOn, TcpProtoSpec.HostCalls.inPlaceCall]
  cases call with
  | SendWritten nm n u => exact absurd rfl (plain.1 nm n u)
  | ReceiveRead nm n => exact absurd rfl (plain.2 nm n)
  | OpenActive _ _ _ _ _ | OpenPassive _ _ _ | Close _ | Release _ | Abort _ | Status _ | Set _ _ =>
    simp only [ran, Std.bind_ok, Std.uncurry_apply_pair]

/-- A host call other than an active open. -/
theorem TcpTableRanCalls.of_host_call {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (plain : TcpCallPlain call)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote)
    (within : ∀ row, holderRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem one.host one.now call = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one [(.inl (call, tcpNoOctets), .inl (answer, []))] two := by
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) one.now call passive
  refine TcpTableRanCalls.of_call (question := .inl (call, tcpNoOctets)) ?_ within
    (inPlace_plain plain (ignores.at ran mtu) _) (.inl (ignores.keeps ran)) clock
  cases call with
  | OpenActive row here port there remote => exact absurd rfl (passive row here port there remote)
  | _ => trivial

theorem TcpTableRan.of_host_call {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (plain : TcpCallPlain call)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote)
    (within : ∀ row, holderRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem one.host one.now call = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) : TcpTableRan tcp laws mtu opens timed one two :=
  (TcpTableRanCalls.of_host_call plain passive within ran clock).ran

/-- An active open, on a host that has the interface's MTU. -/
theorem TcpTableRanCalls.of_open_active {row : Usize} {here there : fictionet_core.addresses.Address}
    {port remote : U16} {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (set : one.host.device_mtu = mtu)
    (v6 : ∀ a, there = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) (asked : opens row)
    (ran : Tcp.host_call TcpMem one.host one.now (.OpenActive row here port there remote) = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one
      [(.inl (.OpenActive row here port there remote, tcpNoOctets), .inl (answer, []))] two := by
  have kept := tcp_host_call_keeps_mtu ran
  have plain : TcpCallPlain (.OpenActive row here port there remote) :=
    ⟨(fun _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  have here_ : tcpAtMtu one.host mtu = one.host := by rw [← set]
  have next_ : tcpAtMtu two.host mtu = two.host := by rw [← set, ← kept]
  refine TcpTableRanCalls.of_call (question := .inl (.OpenActive row here port there remote, tcpNoOctets)) ?_
    (fun _ same => by cases same; exact asked)
    (by rw [here_, next_]; exact inPlace_plain plain ran _) (.inl kept) clock
  show TcpProtoSpec.HostCalls.tcpAdmits mtu (.OpenActive row here port there remote, tcpNoOctets)
  unfold TcpProtoSpec.HostCalls.tcpAdmits
  cases here <;> cases there <;> first | trivial | exact v6 _ rfl

theorem TcpTableRan.of_open_active {row : Usize} {here there : fictionet_core.addresses.Address} {port remote : U16}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (set : one.host.device_mtu = mtu)
    (v6 : ∀ a, there = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) (asked : opens row)
    (ran : Tcp.host_call TcpMem one.host one.now (.OpenActive row here port there remote) = ok (answer, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRan tcp laws mtu opens timed one two := (TcpTableRanCalls.of_open_active set v6 asked ran clock).ran

/-- A settle the table ran, with its place and its answer. -/
theorem TcpTableRanCalls.of_settle {at_ : Usize} {settled : Bool} (asked : opens at_)
    (ran : Tcp.settle TcpMem one.host at_ = ok (settled, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRanCalls tcp laws mtu opens timed one [(.inr (.inl at_), .inr (.inl settled))] two := by
  have ignores := tcp_settle_ignores_mtu (mem := TcpMem) at_
  refine TcpTableRanCalls.of_call (question := .inr (.inl at_)) (answer := .inr (.inl settled)) trivial asked ?_
    (.inl (ignores.keeps ran)) clock
  dsimp only [tcpHostApiWithSettleOn]
  rw [ignores.at ran mtu, Std.bind_ok, Std.uncurry_apply_pair]

theorem TcpTableRan.of_settle {at_ : Usize} {settled : Bool} (asked : opens at_)
    (ran : Tcp.settle TcpMem one.host at_ = ok (settled, two.host))
    (clock : two.now = one.now := by rfl) :
    TcpTableRan tcp laws mtu opens timed one two := (TcpTableRanCalls.of_settle asked ran clock).ran

private theorem ran_of_replay {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {rows : C} (plain : TcpCallPlain call)
    (admitted : TcpProtoSpec.HostCalls.tcpAdmits mtu (call, tcpNoOctets))
    (within : ∀ row, holderRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem (tcpAtMtu one.host mtu) one.now call = ok (answer, { tcpAtMtu two.host mtu with rows }))
    (agree : RowsAgree TcpRows two.host.rows rows) (kept : two.host.device_mtu = one.host.device_mtu)
    (clock : two.now = one.now) :
    TcpTableRanCalls tcp laws mtu opens timed one [(.inl (call, tcpNoOctets), .inl (answer, []))] two :=
  ⟨.call (question := .inl (call, tcpNoOctets)) admitted within (inPlace_plain plain ran _)
    (.rows (rows := two.host.rows) agree (.nil _)), .inl kept, clock⟩

variable (tcp) in
/-- The host call a CLOSE at the place `at_` is: CLOSE of the name `tcpPlaceName` gives for what the
place holds, with the answer the host gives it. -/
def tcpCloseAtCall (host : Tcp TM B G C O) (now : U64) (at_ : Usize) : Result (TcpSettleCall × TcpSettleAnswer) := do
  let place ← layer.Rows.row_mut TcpRows host.rows at_
  let said ← Tcp.host_call TcpMem host now (.Close (tcpPlaceName at_ place.1))
  ok (.inl (.Close (tcpPlaceName at_ place.1), tcpNoOctets), .inl (said.1, []))

variable (tcp) in
/-- The host call an ABORT at the place `at_` is, the same way. -/
def tcpAbortAtCall (host : Tcp TM B G C O) (now : U64) (at_ : Usize) : Result (TcpSettleCall × TcpSettleAnswer) := do
  let place ← layer.Rows.row_mut TcpRows host.rows at_
  let said ← Tcp.host_call TcpMem host now (.Abort (tcpPlaceName at_ place.1))
  ok (.inl (.Abort (tcpPlaceName at_ place.1), tcpNoOctets), .inl (said.1, []))

theorem TcpTableRanCalls.of_close_at (law : RowsLawful TcpRows) {at_ : Usize} {result}
    (ran : stream.Tcp.close_at TcpMem one.host one.now at_ = ok (result, two.host))
    (clock : two.now = one.now := by rfl) :
    ∃ call, tcpCloseAtCall tcp one.host one.now at_ = ok call ∧ TcpTableRanCalls tcp laws mtu opens timed one
      [call] two := by
  have ignores := tcp_close_at_ignores_mtu (mem := TcpMem) one.now at_
  obtain ⟨val, put, answer, rows, read, call, agree, _⟩ :=
    tcp_close_at_to_host_call_named law (Machines.Storage.RowsAgree.refl _ _) ran
  have native : Tcp.host_call TcpMem one.host one.now (.Close (tcpPlaceName at_ val)) =
      ok (answer, { two.host with rows }) := call
  have atMtu := (tcp_host_call_ignores_mtu (mem := TcpMem) one.now (.Close (tcpPlaceName at_ val)) nofun).at native mtu
  refine ⟨_, ?_, ran_of_replay (call := .Close (tcpPlaceName at_ val)) ⟨nofun, nofun⟩ trivial nofun atMtu agree
    (ignores.keeps ran) clock⟩
  simp only [tcpCloseAtCall, read, Std.bind_ok, native]

theorem TcpTableRanCalls.of_abort_at (law : RowsLawful TcpRows) {at_ : Usize} {result}
    (ran : stream.Tcp.abort_at TcpMem one.host one.now at_ = ok (result, two.host))
    (clock : two.now = one.now := by rfl) :
    ∃ call, tcpAbortAtCall tcp one.host one.now at_ = ok call ∧ TcpTableRanCalls tcp laws mtu opens timed one
      [call] two := by
  have ignores := tcp_abort_at_ignores_mtu (mem := TcpMem) one.now at_
  obtain ⟨val, put, answer, rows, read, call, agree, _⟩ :=
    tcp_abort_at_to_host_call_named law (Machines.Storage.RowsAgree.refl _ _) ran
  have native : Tcp.host_call TcpMem one.host one.now (.Abort (tcpPlaceName at_ val)) =
      ok (answer, { two.host with rows }) := call
  have atMtu := (tcp_host_call_ignores_mtu (mem := TcpMem) one.now (.Abort (tcpPlaceName at_ val)) nofun).at native mtu
  refine ⟨_, ?_, ran_of_replay (call := .Abort (tcpPlaceName at_ val)) ⟨nofun, nofun⟩ trivial nofun atMtu agree
    (ignores.keeps ran) clock⟩
  simp only [tcpAbortAtCall, read, Std.bind_ok, native]

theorem TcpTableRan.of_close_at (law : RowsLawful TcpRows) {at_ : Usize} {result}
    (ran : stream.Tcp.close_at TcpMem one.host one.now at_ = ok (result, two.host))
    (clock : two.now = one.now := by rfl) : TcpTableRan tcp laws mtu opens timed one two := by
  obtain ⟨_, _, named⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) law ran clock
  exact named.ran

theorem TcpTableRan.of_abort_at (law : RowsLawful TcpRows) {at_ : Usize} {result}
    (ran : stream.Tcp.abort_at TcpMem one.host one.now at_ = ok (result, two.host))
    (clock : two.now = one.now := by rfl) : TcpTableRan tcp laws mtu opens timed one two := by
  obtain ⟨_, _, named⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) law ran clock
  exact named.ran

end StackGlue.Poll
