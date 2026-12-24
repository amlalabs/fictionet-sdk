import StackProofs.Top.Glue.PollTcpHostRan
import StackProofs.Top.Glue.PollTcpHostIgnoresMtu
import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows
import StackProofs.Top.Glue.PollClosingSweepRows

/-! # One table call as its host calls

`TcpTableRan` says that the way from one TCP table to the next is a list of host
calls. It is read at the interface's device MTU: no call but an active open reads
the host's own, and that one writes the interface's first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (OpensWithin TcpSettleCall TcpSettleAnswer openedRow tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp) in
/-- The way from `before` to `after` is a list of host calls, whose OPENs ask for rows of `opens`. -/
def TcpTableRan (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (mtu : U32) (opens : Usize → Prop)
    (before after : TcpSocks) : Prop :=
  (∃ calls, TcpHostRan TcpMem laws mtu opens (tcpAtMtu before.host mtu) calls (tcpAtMtu after.host mtu)) ∧
    (after.host.device_mtu = before.host.device_mtu ∨ after.host.device_mtu = mtu)

variable {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
  {one two three : sockets.tcp.TcpSockets TM TE B G C O}

variable (tcp) in
/-- The way from `before` to `after` is the host calls `calls`, in order, whose OPENs ask for rows of `opens`. -/
def TcpTableRanCalls (laws : TcpLayerTopInv.TcpStorageLaws TcpMem) (mtu : U32) (opens : Usize → Prop)
    (before : TcpSocks) (calls : List (TcpSettleCall × TcpSettleAnswer)) (after : TcpSocks) : Prop :=
  TcpHostRan TcpMem laws mtu opens (tcpAtMtu before.host mtu) calls (tcpAtMtu after.host mtu) ∧
    (after.host.device_mtu = before.host.device_mtu ∨ after.host.device_mtu = mtu)

variable {calls more : List (TcpSettleCall × TcpSettleAnswer)}

theorem TcpTableRanCalls.ran (named : TcpTableRanCalls tcp laws mtu opens one calls two) : TcpTableRan tcp laws mtu opens one two :=
  ⟨⟨calls, named.1⟩, named.2⟩

theorem TcpTableRanCalls.refl (table : TcpSocks) : TcpTableRanCalls tcp laws mtu opens table [] table := ⟨.nil _, .inl rfl⟩

theorem TcpTableRanCalls.trans (first : TcpTableRanCalls tcp laws mtu opens one calls two)
    (then_ : TcpTableRanCalls tcp laws mtu opens two more three) : TcpTableRanCalls tcp laws mtu opens one (calls ++ more) three :=
  ⟨first.1.trans then_.1, then_.2.elim (fun same => first.2.imp same.trans same.trans) .inr⟩

/-- A step that leaves the host alone. -/
theorem TcpTableRanCalls.of_host (same : two.host = one.host) : TcpTableRanCalls tcp laws mtu opens one [] two :=
  ⟨by rw [same]; exact .nil _, .inl (by rw [same])⟩

theorem TcpTableRanCalls.then_host (first : TcpTableRanCalls tcp laws mtu opens one calls two) (same : three.host = two.host) :
    TcpTableRanCalls tcp laws mtu opens one calls three := by
  have all := first.trans (.of_host (laws := laws) (mtu := mtu) same)
  rwa [List.append_nil] at all

/-- One host call. -/
theorem TcpTableRanCalls.of_call {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (admitted : (tcpHostApiWithSettleOn TcpMem mtu).admits (tcpAtMtu one.host mtu) question)
    (within : OpensWithin opens question)
    (ran : (tcpHostApiWithSettleOn TcpMem mtu).call (tcpAtMtu one.host mtu) now question =
      ok (answer, tcpAtMtu two.host mtu))
    (kept : two.host.device_mtu = one.host.device_mtu ∨ two.host.device_mtu = mtu) :
    TcpTableRanCalls tcp laws mtu opens one [(question, answer)] two := ⟨.call admitted within ran (.nil _), kept⟩

theorem TcpTableRan.refl (table : TcpSocks) : TcpTableRan tcp laws mtu opens table table := (TcpTableRanCalls.refl table).ran

theorem TcpTableRan.trans (first : TcpTableRan tcp laws mtu opens one two) (then_ : TcpTableRan tcp laws mtu opens two three) :
    TcpTableRan tcp laws mtu opens one three := by
  obtain ⟨⟨calls, ran⟩, kept⟩ := first
  obtain ⟨⟨more, ran'⟩, kept'⟩ := then_
  exact (TcpTableRanCalls.trans ⟨ran, kept⟩ ⟨ran', kept'⟩).ran

/-- A step that leaves the host alone. -/
theorem TcpTableRan.of_host (same : two.host = one.host) : TcpTableRan tcp laws mtu opens one two :=
  (TcpTableRanCalls.of_host same).ran

theorem TcpTableRan.then_host (first : TcpTableRan tcp laws mtu opens one two) (same : three.host = two.host) :
    TcpTableRan tcp laws mtu opens one three := first.trans (.of_host same)

/-- The host's MTU is the interface's from the first active open on. -/
theorem TcpTableRan.mtu_set (ran : TcpTableRan tcp laws mtu opens one two) (set : one.host.device_mtu = mtu) :
    two.host.device_mtu = mtu := ran.2.elim (fun same => same.trans set) id

/-- One host call. -/
theorem TcpTableRan.of_call {now : U64} {question : TcpSettleCall} {answer : TcpSettleAnswer}
    (admitted : (tcpHostApiWithSettleOn TcpMem mtu).admits (tcpAtMtu one.host mtu) question)
    (within : OpensWithin opens question)
    (ran : (tcpHostApiWithSettleOn TcpMem mtu).call (tcpAtMtu one.host mtu) now question =
      ok (answer, tcpAtMtu two.host mtu))
    (kept : two.host.device_mtu = one.host.device_mtu ∨ two.host.device_mtu = mtu) :
    TcpTableRan tcp laws mtu opens one two := (TcpTableRanCalls.of_call admitted within ran kept).ran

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
theorem TcpTableRanCalls.of_host_call {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (plain : TcpCallPlain call)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote)
    (within : ∀ row, openedRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem one.host now call = ok (answer, two.host)) :
    TcpTableRanCalls tcp laws mtu opens one [(.inl (call, tcpNoOctets), .inl (answer, []))] two := by
  have ignores := tcp_host_call_ignores_mtu (mem := TcpMem) now call passive
  refine TcpTableRanCalls.of_call (question := .inl (call, tcpNoOctets)) ?_ within
    (inPlace_plain plain (ignores.at ran mtu) _) (.inl (ignores.keeps ran))
  cases call with
  | OpenActive row here port there remote => exact absurd rfl (passive row here port there remote)
  | _ => trivial

theorem TcpTableRan.of_host_call {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (plain : TcpCallPlain call)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote)
    (within : ∀ row, openedRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem one.host now call = ok (answer, two.host)) : TcpTableRan tcp laws mtu opens one two :=
  (TcpTableRanCalls.of_host_call plain passive within ran).ran

/-- An active open, on a host that has the interface's MTU. -/
theorem TcpTableRanCalls.of_open_active {now : U64} {row : Usize} {here there : fictionet_core.addresses.Address}
    {port remote : U16} {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (set : one.host.device_mtu = mtu)
    (v6 : ∀ a, there = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) (asked : opens row)
    (ran : Tcp.host_call TcpMem one.host now (.OpenActive row here port there remote) = ok (answer, two.host)) :
    TcpTableRanCalls tcp laws mtu opens one
      [(.inl (.OpenActive row here port there remote, tcpNoOctets), .inl (answer, []))] two := by
  have kept := tcp_host_call_keeps_mtu ran
  have plain : TcpCallPlain (.OpenActive row here port there remote) :=
    ⟨(fun _ _ _ h => nomatch h), fun _ _ h => nomatch h⟩
  have here_ : tcpAtMtu one.host mtu = one.host := by rw [← set]
  have next_ : tcpAtMtu two.host mtu = two.host := by rw [← set, ← kept]
  refine TcpTableRanCalls.of_call (now := now) (question := .inl (.OpenActive row here port there remote, tcpNoOctets)) ?_
    (fun _ same => by cases same; exact asked)
    (by rw [here_, next_]; exact inPlace_plain plain ran _) (.inl kept)
  show TcpProtoSpec.HostCalls.tcpAdmits mtu (.OpenActive row here port there remote, tcpNoOctets)
  unfold TcpProtoSpec.HostCalls.tcpAdmits
  cases here <;> cases there <;> first | trivial | exact v6 _ rfl

theorem TcpTableRan.of_open_active {now : U64} {row : Usize} {here there : fictionet_core.addresses.Address} {port remote : U16}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} (set : one.host.device_mtu = mtu)
    (v6 : ∀ a, there = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) (asked : opens row)
    (ran : Tcp.host_call TcpMem one.host now (.OpenActive row here port there remote) = ok (answer, two.host)) :
    TcpTableRan tcp laws mtu opens one two := (TcpTableRanCalls.of_open_active set v6 asked ran).ran

/-- A settle the table ran, with its place and its answer. -/
theorem TcpTableRanCalls.of_settle {at_ : Usize} {settled : Bool}
    (ran : Tcp.settle TcpMem one.host at_ = ok (settled, two.host)) :
    TcpTableRanCalls tcp laws mtu opens one [(.inr (.inl at_), .inr (.inl settled))] two := by
  have ignores := tcp_settle_ignores_mtu (mem := TcpMem) at_
  refine TcpTableRanCalls.of_call (now := 0#u64) (question := .inr (.inl at_)) (answer := .inr (.inl settled)) trivial trivial ?_
    (.inl (ignores.keeps ran))
  dsimp only [tcpHostApiWithSettleOn]
  rw [ignores.at ran mtu, Std.bind_ok, Std.uncurry_apply_pair]

theorem TcpTableRan.of_settle {at_ : Usize} {settled : Bool} (ran : Tcp.settle TcpMem one.host at_ = ok (settled, two.host)) :
    TcpTableRan tcp laws mtu opens one two := (TcpTableRanCalls.of_settle ran).ran

private theorem ran_of_replay {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {rows : C} (plain : TcpCallPlain call)
    (admitted : TcpProtoSpec.HostCalls.tcpAdmits mtu (call, tcpNoOctets))
    (within : ∀ row, openedRow call = some row → opens row)
    (ran : Tcp.host_call TcpMem (tcpAtMtu one.host mtu) now call = ok (answer, { tcpAtMtu two.host mtu with rows }))
    (agree : RowsAgree TcpRows two.host.rows rows) (kept : two.host.device_mtu = one.host.device_mtu) :
    TcpTableRanCalls tcp laws mtu opens one [(.inl (call, tcpNoOctets), .inl (answer, []))] two :=
  ⟨.call (now := now) (question := .inl (call, tcpNoOctets)) admitted within (inPlace_plain plain ran _)
    (.rows (rows := two.host.rows) agree (.nil _)), .inl kept⟩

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

theorem TcpTableRanCalls.of_close_at (law : RowsLawful TcpRows) {now : U64} {at_ : Usize} {result}
    (ran : stream.Tcp.close_at TcpMem one.host now at_ = ok (result, two.host)) :
    ∃ call, tcpCloseAtCall tcp one.host now at_ = ok call ∧ TcpTableRanCalls tcp laws mtu opens one [call] two := by
  have ignores := tcp_close_at_ignores_mtu (mem := TcpMem) now at_
  obtain ⟨val, put, answer, rows, read, call, agree, _⟩ :=
    tcp_close_at_to_host_call_named law (Machines.Storage.RowsAgree.refl _ _) ran
  have native : Tcp.host_call TcpMem one.host now (.Close (tcpPlaceName at_ val)) =
      ok (answer, { two.host with rows }) := call
  have atMtu := (tcp_host_call_ignores_mtu (mem := TcpMem) now (.Close (tcpPlaceName at_ val)) nofun).at native mtu
  refine ⟨_, ?_, ran_of_replay (call := .Close (tcpPlaceName at_ val)) ⟨nofun, nofun⟩ trivial nofun atMtu agree
    (ignores.keeps ran)⟩
  simp only [tcpCloseAtCall, read, Std.bind_ok, native]

theorem TcpTableRanCalls.of_abort_at (law : RowsLawful TcpRows) {now : U64} {at_ : Usize} {result}
    (ran : stream.Tcp.abort_at TcpMem one.host now at_ = ok (result, two.host)) :
    ∃ call, tcpAbortAtCall tcp one.host now at_ = ok call ∧ TcpTableRanCalls tcp laws mtu opens one [call] two := by
  have ignores := tcp_abort_at_ignores_mtu (mem := TcpMem) now at_
  obtain ⟨val, put, answer, rows, read, call, agree, _⟩ :=
    tcp_abort_at_to_host_call_named law (Machines.Storage.RowsAgree.refl _ _) ran
  have native : Tcp.host_call TcpMem one.host now (.Abort (tcpPlaceName at_ val)) =
      ok (answer, { two.host with rows }) := call
  have atMtu := (tcp_host_call_ignores_mtu (mem := TcpMem) now (.Abort (tcpPlaceName at_ val)) nofun).at native mtu
  refine ⟨_, ?_, ran_of_replay (call := .Abort (tcpPlaceName at_ val)) ⟨nofun, nofun⟩ trivial nofun atMtu agree
    (ignores.keeps ran)⟩
  simp only [tcpAbortAtCall, read, Std.bind_ok, native]

theorem TcpTableRan.of_close_at (law : RowsLawful TcpRows) {now : U64} {at_ : Usize} {result}
    (ran : stream.Tcp.close_at TcpMem one.host now at_ = ok (result, two.host)) : TcpTableRan tcp laws mtu opens one two := by
  obtain ⟨_, _, named⟩ := TcpTableRanCalls.of_close_at (laws := laws) (mtu := mtu) law ran
  exact named.ran

theorem TcpTableRan.of_abort_at (law : RowsLawful TcpRows) {now : U64} {at_ : Usize} {result}
    (ran : stream.Tcp.abort_at TcpMem one.host now at_ = ok (result, two.host)) : TcpTableRan tcp laws mtu opens one two := by
  obtain ⟨_, _, named⟩ := TcpTableRanCalls.of_abort_at (laws := laws) (mtu := mtu) law ran
  exact named.ran

end StackGlue.Poll
