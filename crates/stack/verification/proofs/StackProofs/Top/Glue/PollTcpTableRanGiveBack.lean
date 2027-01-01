import StackProofs.Lemmas.TcpSettleAsked
import StackProofs.Top.Glue.PollTcpTableRan

/-! # The settlements of a row as host calls

One that gives the row other memory (`tcpRefitCalls`), which is how a row gets the memory of a new socket, and how it gives
back what it needs no more (`tcpGiveBackCalls`). And one of the table, which is the latter and then a plain one
(`TcpTableRanCalls.of_settle`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect (TcpGaveBack TcpRowFitted TcpSettled noPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws memoryPlaces)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
  {one two : sockets.tcp.TcpSockets TM TE B G C O} {at_ : Usize}

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

variable (tcp) in
/-- The host calls that give the row at `at_` memory of `places`, read off the path of `fitted_row`: none where the storage
refuses it. -/
def tcpRefitCalls (host : Tcp TM B G C O) (at_ : Usize) (places : sockets.layout.TcpPlaces) : Result HostCalls := do
  let (memory, rows) ← tcp.row_memory host.rows places
  match memory with
  | none => ok []
  | some memory => do
    let (did, _) ← Tcp.refit Mem { host with rows } at_ memory
    ok [(.inr (.inl (at_, some (memoryPlaces places))), .inr (.inl did))]

theorem _root_.StackEffect.TcpRowFitted.calls (memory : TcpMemoryLaws tcp) {places found host} (open_ : opens at_)
    (fitted : TcpRowFitted tcp one.host at_ places found host) :
    ∃ calls, tcpRefitCalls tcp one.host at_ places = ok calls ∧
      (calls = [] ∧ found = none ∨ ∃ did : Bool, found = (if did then some at_ else none) ∧
        calls = [(.inr (.inl (at_, some (memoryPlaces places))), .inr (.inl did))]) ∧
      TcpTableRanCalls tcp laws mtu opens one calls { one with host } := by
  obtain ⟨_, _, brought, same, has, -⟩ := memory.rowMemory one.host.rows places
  have rows (rows) (is : rows = _) :
      TcpTableRanCalls tcp laws mtu opens one [] { one with host := { one.host with rows } } :=
    ⟨.rows (is ▸ same) (.nil _), .inl rfl, rfl⟩
  cases fitted with
  | refused refused =>
    exact ⟨[], by simp only [tcpRefitCalls, refused, Std.bind_ok, uncurry_apply_pair], .inl ⟨rfl, rfl⟩,
      rows _ (Library.ok_pair_inj (refused.symm.trans brought)).2⟩
  | fits given refit =>
    obtain ⟨is, same⟩ := Library.ok_pair_inj (given.symm.trans brought)
    exact ⟨_, by simp only [tcpRefitCalls, given, refit, Std.bind_ok, uncurry_apply_pair], .inr ⟨_, rfl, rfl⟩,
      (rows _ same).trans (.of_settleWith (memoryOf := fun _ => some _) ⟨_, rfl, has _ is.symm⟩ open_ refit)⟩

variable (tcp) in
/-- The host calls by which the row at `at_` gives back the memory it needs no more, read off the path of
`give_memory_back`. -/
def tcpGiveBackCalls (host : Tcp TM B G C O) (at_ : Usize) : Result HostCalls := do
  let atOpen ← tcp.AT_OPEN
  if atOpen then do
    let has ← Tcp.has_memory Mem host at_
    if has then tcpRefitCalls tcp host at_ .NONE else ok []
  else ok []

/-- A call that comes before the settlement of an entry that leaves: a report is pulled, or, where a row takes its memory at
an open, the row is offered memory that has no place. -/
inductive TcpClearCall (tcp : sockets.TcpMemory TM TE B G C O) (at_ : Usize) : TcpSettleCall × TcpSettleAnswer → Prop
  | pull {report} : TcpClearCall tcp at_ (.inr (.inr ()), .inr (.inr report))
  | back {did} (gives : tcp.AT_OPEN = ok true) : TcpClearCall tcp at_ (.inr (.inl (at_, some noPlaces)), .inr (.inl did))

theorem TcpClearCall.unnamed {c : TcpSettleCall × TcpSettleAnswer} (is : TcpClearCall tcp at_ c) :
    ∀ who octets, c.2 ≠ .inl (.Named who, octets) := by cases is <;> nofun

/-- The calls that give memory back are such calls, and carry no report. -/
theorem tcpGiveBackCalls_clear {host : Tcp TM B G C O} {calls : HostCalls} (named : tcpGiveBackCalls tcp host at_ = ok calls) :
    ∀ c ∈ calls, TcpClearCall tcp at_ c ∧ ∀ report, c.2 ≠ .inr (.inr report) := by
  unfold tcpGiveBackCalls at named
  obtain ⟨atOpen, whether, named⟩ := Library.bind_ok_inv named
  cases atOpen with
  | false => cases Library.ok_inj named; exact List.forall_mem_nil _
  | true =>
    obtain ⟨has, -, named⟩ := Library.bind_ok_inv named
    cases has with
    | false => cases Library.ok_inj named; exact List.forall_mem_nil _
    | true =>
      obtain ⟨⟨_ | _, _⟩, -, named⟩ := Library.bind_ok_inv named
      · cases Library.ok_inj named; exact List.forall_mem_nil _
      · obtain ⟨⟨_, _⟩, -, named⟩ := Library.bind_ok_inv named
        cases Library.ok_inj named
        exact List.forall_mem_singleton.mpr ⟨.back whether, nofun⟩

theorem _root_.StackEffect.TcpGaveBack.calls (memory : TcpMemoryLaws tcp) {host} (open_ : opens at_)
    (back : TcpGaveBack tcp one.host at_ host) :
    ∃ calls, tcpGiveBackCalls tcp one.host at_ = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens one calls { one with host } := by
  cases back with
  | keeps whether =>
    exact ⟨[], by simp only [tcpGiveBackCalls, whether, Std.bind_ok, Bool.false_eq_true, ↓reduceIte], .refl _⟩
  | bare whether none_ =>
    exact ⟨[], by simp only [tcpGiveBackCalls, whether, none_, Std.bind_ok, Bool.false_eq_true, ↓reduceIte],
      .refl _⟩
  | offers whether has fitted =>
    obtain ⟨calls, named, -, ran⟩ := fitted.calls (laws := laws) (mtu := mtu) memory open_
    exact ⟨calls, by simp only [tcpGiveBackCalls, whether, has, named, Std.bind_ok, ↓reduceIte], ran⟩

/-- A settlement the table ran, with its place and its answer, after the calls that gave memory back. -/
theorem TcpTableRanCalls.of_settle (memory : TcpMemoryLaws tcp) {settled : Bool} (asked : opens at_)
    (ran : TcpSettled tcp one.host at_ settled two.host) (clock : two.now = one.now := by rfl) :
    ∃ back, tcpGiveBackCalls tcp one.host at_ = ok back ∧
      TcpTableRanCalls tcp laws mtu opens one (back ++ [(.inr (.inl (at_, none)), .inr (.inl settled))]) two := by
  obtain ⟨gave, settle⟩ := ran
  obtain ⟨calls, named, first⟩ := gave.calls (laws := laws) (mtu := mtu) memory asked
  exact ⟨calls, named, first.trans (.of_settleWith (memoryOf := fun _ => none) trivial asked settle clock)⟩

end StackGlue.Poll
