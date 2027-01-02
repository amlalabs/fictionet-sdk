import TcpLayer.Top.Calls.RanPlaces
import TcpLayer.Top.Calls.SendAnyMtu
import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_data_TcpSockets_send_slice

/-! # `send_slice` as the host's SEND

The table writes the octets in the row's free room and counts them there, in one lookup. So
the call is a SEND of the octets that `write_send_at` took (`TcpTop.CallsRan.of_write`), or none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

/-- The first `count` octets of `data`. -/
def tcpTakenOctets (data : Slice U8) (count : Usize) : Slice U8 :=
  Slice.from (data.val.take count.val) (by
    have hd := data.property; simp only [List.length_take]; omega)

/-- The host calls of `write_send_at`, read off what it gave: none when it took no octet; else one SEND
of the octets it took, of the name of the row at the place. -/
def tcpWriteCalls (mem : memory.Memory TM B G C O) (host : Tcp TM B G C O) (now : U64) (at_ : Usize)
    (data : Slice U8) : Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let wrote ← stream.Tcp.write_send_at mem host now at_ data
  let place ← layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_
  match wrote.1 with
  | .Err _ => ok []
  | .Ok count =>
    if count = 0#usize then ok []
    else
      match place with
      | none => ok []
      | some row =>
        ok [(.inl (.SendWritten ⟨at_, row.generation⟩ (Slice.len (tcpTakenOctets data count)) false,
          tcpTakenOctets data count), .inl (.Taken, []))]

/-- `write_send_at` makes the host calls `tcpWriteCalls` names. -/
private theorem tcp_write_calls {mem : memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {log : List TcpLayerTopJoin.TcpSettleEv} {events : List TcpLayerTopJoin.LayerEvSettle} {mtu : U32}
    {opens : Usize → Prop} {now : U64} {host next : Tcp TM B G C O} {at_ : Usize} {data : Slice U8} {said}
    (live : TcpTop.TcpRel mem laws config key cookieKey mtu (tcpAtMtu host mtu) log events)
    (wrote : stream.Tcp.write_send_at mem host now at_ data = ok (said, next)) :
    ∃ calls, tcpWriteCalls mem host now at_ data = ok calls ∧
      TcpTop.CallsRan mem mtu opens now (tcpAtMtu host mtu) calls (tcpAtMtu next mtu) := by
  have atMtu := TcpTop.write_send_at_any_mtu wrote mtu
  obtain ⟨_, _, place, _⟩ := laws.rows.1 host.rows at_
  cases said with
  | Err _ => exact ⟨[], by simp only [tcpWriteCalls, wrote, place, Std.bind_ok], .unsent atMtu nofun (.nil _)⟩
  | Ok count =>
    by_cases none_ : count = 0#usize
    · exact ⟨[], by simp only [tcpWriteCalls, wrote, place, Std.bind_ok, none_, ↓reduceIte],
        .unsent atMtu (fun _ is => by cases is; exact none_) (.nil _)⟩
    · obtain ⟨_, read, ran⟩ := TcpTop.CallsRan.of_write (taken := tcpTakenOctets data count) live atMtu none_ (Slice.from_val _ _)
      dsimp only at read
      exact ⟨_, by simp only [tcpWriteCalls, wrote, read, Std.bind_ok, none_, ↓reduceIte], ran⟩

variable {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List TcpLayerTopJoin.LayerEvSettle}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O}

variable (tcp) in
/-- The host calls of `send_slice`, read off its own path: none for a handle the table does not hold;
else those of `write_send_at` at the handle's place, on the host as `drop_room` left it. -/
def tcpSendSliceCalls (ts : sockets.tcp.TcpSockets TM TE B G C O) (h : sockets.TcpHandle) (data : Slice U8) :
    Result (List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)) := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ =>
    let dropped ← if ts.room_given then sockets.tcp_calls.TcpSockets.drop_room tcp ts at_ else ok ts
    tcpWriteCalls tcp.fictionet_layer_tcpmemoryMemoryInst dropped.host dropped.now at_ data

/-- `send_slice` makes the host calls `tcpSendSliceCalls` names. -/
theorem public_tcp_send_slice_calls {h : sockets.TcpHandle} {data : Slice U8}
    {result : core.result.Result Usize sockets.tcp.SendError}
    (live : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (result, ts')) :
    ∃ calls, tcpSendSliceCalls tcp ts h data = ok calls ∧ TcpTableRanCalls tcp mtu opens ts calls ts' := by
  have clock := ((StackEffect.Kept.send_slice_leaves (StackEffect.Kept.TableKept.refl _)).of_run run).clock
  unfold sockets.tcp_data.TcpSockets.send_slice at run
  obtain ⟨found, held, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [tcpSendSliceCalls, held, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    dsimp only at run
    obtain ⟨ts1, dropped, run⟩ := Library.bind_ok_inv run
    obtain ⟨first, still⟩ : ts1.host = ts.host ∧ ts1.now = ts.now := by
      split at dropped
      · exact ⟨tcp_drop_room_host dropped,
          (StackEffect.Kept.drop_room_leaves (StackEffect.Kept.TableKept.refl _) _ dropped).clock⟩
      · cases Library.ok_inj dropped; exact ⟨rfl, rfl⟩
    obtain ⟨⟨said, t⟩, wrote, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have last : ts'.host = t := by
      cases said with
      | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl
      | Ok count =>
        dsimp only at run
        split at run
        · obtain ⟨ts2, mark, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          simpa using tcp_mark_input_host mark
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; rfl)
    rw [first, still] at wrote
    obtain ⟨calls, named, ran⟩ := tcp_write_calls (opens := opens) live wrote
    exact ⟨calls, by simp only [tcpSendSliceCalls, held, Std.bind_ok, dropped, first, still, named], last ▸ ran,
      .inl (last ▸ TcpTop.write_send_at_keeps_mtu wrote), clock⟩

/-- `send_slice` makes one SEND of the octets it took, or none when it took none. -/
theorem public_tcp_send_slice_ran {h : sockets.TcpHandle} {data : Slice U8}
    {result : core.result.Result Usize sockets.tcp.SendError}
    (live : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu (tcpAtMtu ts.host mtu) log events)
    (run : sockets.tcp_data.TcpSockets.send_slice tcp ts h data = ok (result, ts')) :
      TcpTableRan tcp mtu opens ts ts' := by
  obtain ⟨_, _, named⟩ := public_tcp_send_slice_calls live run
  exact named.ran

#print axioms public_tcp_send_slice_ran
#print axioms public_tcp_send_slice_calls

end StackGlue.Poll
