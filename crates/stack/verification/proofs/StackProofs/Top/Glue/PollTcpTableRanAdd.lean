import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollTcpTableRan

/-! # `add_tcp` as host calls

The table grows where it has to, which is no call of the host. Then the row for the new socket gets its memory in a
settlement, where a row takes it at an open. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open StackEffect (TcpRowFitted TcpRowFound TcpRowGiven TcpTableGrown)
open StackEffect.StorageSliceVec (TcpMemoryLaws memoryPlaces)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {buffers : sockets.layout.TcpBuffers}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The host calls that give the row for a new socket its memory. `found` is that row, where there is one. -/
inductive TcpRowCalls (tcp : sockets.TcpMemory TM TE B G C O) (buffers : sockets.layout.TcpBuffers) :
    Option Usize → List (TcpSettleCall × TcpSettleAnswer) → Prop
  /-- The row keeps what it has, or no row got any. -/
  | none {found} (stays : tcp.AT_OPEN = ok true → found = none) : TcpRowCalls tcp buffers found []
  /-- The settlement of a row, with memory of the size asked for. -/
  | settled {at_ places} {did : Bool} (gives : tcp.AT_OPEN = ok true) (asked : sockets.layout.TcpPlaces.at_open buffers = ok places) :
      TcpRowCalls tcp buffers (if did then some at_ else none)
        [(.inr (.inl (at_, some (memoryPlaces places))), .inr (.inl did))]

variable (tcp) in
/-- The host calls that give the row at `at_` memory of the size asked for, read off the path of `fitted_row`: none where
the storage refuses it. -/
def tcpFitCalls (table : TcpSocks) (buffers : sockets.layout.TcpBuffers) (at_ : Usize) : Result (List (TcpSettleCall × TcpSettleAnswer)) := do
  let places ← sockets.layout.TcpPlaces.at_open buffers
  let (memory, rows) ← tcp.row_memory table.host.rows places
  match memory with
  | none => ok []
  | some memory => do
    let (did, _) ← fictionet_layer_tcp.Tcp.refit tcp.fictionet_layer_tcpmemoryMemoryInst { table.host with rows } at_ memory
    ok [(.inr (.inl (at_, some (memoryPlaces places))), .inr (.inl did))]

variable (tcp) in
/-- The host calls of `add`, read off its own path: where a row takes its memory at an open, those that give it to the free
row, or to the one the table grew. -/
def tcpAddCalls (table : TcpSocks) (buffers : sockets.layout.TcpBuffers) : Result (List (TcpSettleCall × TcpSettleAnswer)) := do
  let atOpen ← tcp.AT_OPEN
  if atOpen then do
    let rows ← sockets.tcp.TcpSockets.rows tcp table
    let free ← sockets.tcp.TcpSockets.free_row tcp table ⟨0#usize, 0#usize⟩
    match free with
    | some at_ => tcpFitCalls tcp table buffers at_
    | none => do
      let (more, larger) ← sockets.tcp.TcpSockets.grow tcp table
      if more then tcpFitCalls tcp larger buffers rows else ok []
  else ok []

theorem TcpRowFitted.calls (memory : TcpMemoryLaws tcp) {larger : TcpSocks} {at_ places found host}
    (gives : tcp.AT_OPEN = ok true) {opens : Usize → Prop} (open_ : opens at_)
    (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
    (fitted : TcpRowFitted tcp larger.host at_ places found host) :
    ∃ calls, tcpFitCalls tcp larger buffers at_ = ok calls ∧ TcpRowCalls tcp buffers found calls ∧
      TcpTableRanCalls tcp laws mtu opens larger calls { larger with host } := by
  obtain ⟨_, _, brought, same, has, -⟩ := memory.rowMemory larger.host.rows places
  have rows (rows) (is : rows = _) : TcpTableRanCalls tcp laws mtu opens larger [] { larger with host := { larger.host with rows } } := ⟨.rows (is ▸ same) (.nil _), .inl rfl, rfl⟩
  cases fitted with
  | refused refused =>
    exact ⟨[], by simp only [tcpFitCalls, asked, refused, Std.bind_ok, uncurry_apply_pair], .none fun _ => rfl,
      rows _ (Library.ok_pair_inj (refused.symm.trans brought)).2⟩
  | fits given refit =>
    obtain ⟨is, same⟩ := Library.ok_pair_inj (given.symm.trans brought)
    exact ⟨_, by simp only [tcpFitCalls, asked, given, refit, Std.bind_ok, uncurry_apply_pair],
      .settled gives asked, (rows _ same).trans (.of_settleWith (memoryOf := fun _ => some _)
        ⟨_, rfl, has _ is.symm⟩ open_ refit)⟩

/-- Only a free row is settled. -/
theorem TcpRowGiven.calls (memory : TcpMemoryLaws tcp) {larger fitted : TcpSocks} {found : Option Usize}
    (given : TcpRowGiven tcp larger buffers found fitted) : ∃ calls,
      TcpTableRanCalls tcp laws mtu (sockets.tcp.TcpSockets.free tcp larger · = ok true) larger calls fitted := by
  cases given with
  | kept | full => exact ⟨[], .refl _⟩
  | fitted gives free asked fit =>
    obtain ⟨calls, -, -, ran⟩ := TcpRowFitted.calls memory gives
      (opens := (sockets.tcp.TcpSockets.free tcp larger · = ok true)) free asked fit
    exact ⟨calls, ran⟩

/-- The calls of `add` up to the row that has its memory (`mid`). -/
theorem _root_.StackEffect.TcpRowFound.calls (memory : TcpMemoryLaws tcp) {before larger mid : TcpSocks} {found : Option Usize}
    (looked : TcpRowFound tcp before buffers larger found mid) :
    ∃ more calls, TcpTableGrown tcp before larger more ∧ tcpAddCalls tcp before buffers = ok calls ∧
      TcpRowCalls tcp buffers found calls ∧ TcpTableRanCalls tcp laws mtu (fun _ => True) larger calls mid := by
  have grew {larger more} := StackEffect.tcpSockets_grown (before := before) (after := larger) (more := more) laws.rows memory
  cases looked with
  | kept keeps =>
    exact ⟨_, [], .same laws.rows _, by simp only [tcpAddCalls, keeps, Std.bind_ok, Bool.false_eq_true, ↓reduceIte],
      .none fun gives => (nomatch Library.ok_inj (keeps.symm.trans gives)), .refl _⟩
  | free gives counted looked asked fit =>
    obtain ⟨calls, are, settles, ran⟩ := TcpRowFitted.calls (laws := laws) (mtu := mtu) memory gives
      (opens := fun _ => True) trivial asked fit
    exact ⟨_, calls, .same laws.rows _, by simp only [tcpAddCalls, gives, counted, looked, are, Std.bind_ok, ↓reduceIte],
      settles, ran⟩
  | full gives counted looked ran =>
    exact ⟨_, [], grew gives ran, by simp only [tcpAddCalls, gives, counted, looked, ran, Std.bind_ok, uncurry_apply_pair,
      Bool.false_eq_true, ↓reduceIte], .none fun _ => rfl, .refl _⟩
  | made gives counted looked ran asked fit =>
    obtain ⟨calls, are, settles, fits⟩ := TcpRowFitted.calls (laws := laws) (mtu := mtu) memory gives
      (opens := fun _ => True) trivial asked fit
    exact ⟨_, calls, grew gives ran, by simp only [tcpAddCalls, gives, counted, looked, ran, are, Std.bind_ok,
      uncurry_apply_pair, ↓reduceIte], settles, fits⟩

/-- `add_tcp` grows the table (`larger`), and makes the calls that give a row (`found`) its memory. -/
theorem public_tcp_add_calls (memory : TcpMemoryLaws tcp) (entriesLaw : SliceLawful
      tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss after : Socks} {answer}
    (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    ∃ more larger found calls, TcpTableGrown tcp ss.tcp larger more ∧ tcpAddCalls tcp ss.tcp buffers = ok calls ∧
      TcpRowCalls tcp buffers found calls ∧ ((∀ h, answer = .Ok h → found = some (UScalar.cast .Usize h.row)) ∧
        (StackEffect.TcpTableSized tcp ss.tcp → ∀ e, answer = .Err e → found = none)) ∧
      TcpTableRanCalls tcp laws mtu (fun _ => True) larger calls after.tcp := by
  obtain ⟨_, found, mid, looked, last⟩ := StackEffect.tcpSockets_add_ran (StackEffect.add_tcp_iff.mp run).1
  have ⟨named, host, now⟩ : ((∀ h, answer = .Ok h → found = some (UScalar.cast .Usize h.row)) ∧
        (StackEffect.TcpTableSized tcp ss.tcp → ∀ e, answer = .Err e → found = none)) ∧
      after.tcp.host = mid.host ∧ after.tcp.now = mid.now := by
    cases found with
    | none =>
      obtain ⟨rfl, is⟩ := last
      exact ⟨⟨nofun, fun _ _ _ => rfl⟩, by rw [is], by rw [is]⟩
    | some at_ =>
      obtain ⟨_, -, named⟩ := StackEffect.tcpSockets_name_ran entriesLaw last
      generalize after.tcp = left at named
      cases named with
      | named row => exact ⟨⟨fun _ is => by cases is; rw [row], nofun⟩, rfl, rfl⟩
      | unnamed =>
        exact ⟨⟨nofun, fun sized _ _ => (looked.answered laws memory entriesLaw sized last).elim⟩, rfl, rfl⟩
  obtain ⟨_, calls, grown, are, settles, ran⟩ := looked.calls (laws := laws) (mtu := mtu) memory
  exact ⟨_, _, found, calls, grown, are, settles, named, ran.then_host host now⟩

/-- `add_tcp` changes the TCP table alone. -/
theorem tcp_add_only {ss after : Socks} {answer} {buffers} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    after = { ss with tcp := after.tcp } := (StackEffect.add_tcp_iff.mp run).2

end StackGlue.Poll
