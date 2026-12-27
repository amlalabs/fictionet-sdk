import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import StackWork.Tcp.HostCall.Bounded
import TcpLayer.Lemmas.Handshake.Open.Returns
import TcpLayer.Lemmas.Data.Recv.ReceiveRow
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Top.Join.RowsKept

/-! # The work of `host_call`

Under `TcpTopInvPlus` a request of the host API returns and its counted run
takes at most `hostCallBound`: `n` the rows' `count`, `O` the owed ring's
places. A RECEIVE returns by `tcp_host_receive_spec`, any other request the API admits by
`tcp_meets_rfc_plus` (its `call` clause); the one it does not, an active OPEN of an IPv6 connection on a
device that does not carry IPv6, returns by `host_open_active_returns`.

The API makes a SEND in place: the caller's octets are first written into
the row's send room (`stream.Tcp.send_room`), and `host_call` runs on the
state that holds them (`sendWrittenState`). Every other request runs on the
state itself. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The state a SEND's `host_call` runs on: `data` written over the send
room `send_room` gave, as the host API writes it. -/
def sendWrittenState
    (room : Option (Slice U8 × Slice U8)) (back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow)
    (data : Slice U8) : Tcp M Bf Rn Rw Ow :=
  match room with
  | none => back none
  | some (a, b) =>
    back (some (TcpProtoSpec.HostCalls.writtenOver a data.val,
      TcpProtoSpec.HostCalls.writtenOver b (data.val.drop a.val.length)))

/-- A request other than a SEND returns, within `hostCallBound`. -/
theorem tcp_host_call_work
    (hBuf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (key : Std.Array U8 32#usize) {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h)
    (now : U64) (call : fictionet_interface_streams.tcp.TcpHostCall)
    (notSend : ∀ nm k u, call ≠ .SendWritten nm k u) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.host_call mem s now call).run = ok (out, w) ∧
      w ≤ hostCallBound n.val ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed).length := by
  have hok : ∃ r, fictionet_layer_tcp.Tcp.host_call mem s now call = ok r := by
    by_cases admitted : tcpAdmits deviceMtu (call, Slice.new U8)
    swap
    · -- An active OPEN on a device that does not carry it still returns.
      cases call with
      | OpenActive row la lp ra rp =>
        rw [TcpEffect.Tcp.host_call_eq]
        obtain ⟨eff, hclk, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
        rw [hclk, bind_ok]
        exact TcpLayerTopHandshakeOpenReturns.host_open_active_returns ⟨hBuf, hRuns, hRows, hOwed⟩
          { s with clock := eff } eff row la lp ra rp s.device_mtu hn
          inv.clock_inv.owed_cap_pos inv.clock_inv.owed_cap_ok inv.clock_inv.owed_start_lt
          inv.clock_inv.owed_len_le
      | _ => exact absurd trivial admitted
    by_cases receive : ∃ nm k, call = .ReceiveRead nm k
    · obtain ⟨nm, k, rfl⟩ := receive
      obtain ⟨_, _, rows, _⟩ := inv.witness
      rw [TcpEffect.Tcp.host_call_eq]
      obtain ⟨eff, hclk, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
      rw [hclk, bind_ok]
      obtain ⟨answer, after, ran, _⟩ := TcpLayerTopDataUser.tcp_host_receive_spec mem ⟨hBuf, hRuns, hRows, hOwed⟩
        { s with clock := eff } eff nm k fun row read => TcpLayerTopDataRecv.receive_row rows.1
          (TcpLayerTopJoin.slotSome_of_read ⟨hBuf, hRuns, hRows, hOwed⟩ ⟨n, hn⟩ read)
      exact ⟨_, ran⟩
    obtain ⟨x, s', es, hcall, -⟩ :=
      (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) mem hBuf hRuns
        hRows hOwed config key).call now (call, Slice.new U8) ⟨admitted, receive⟩ inv
    cases call with
    | SendWritten nm k u => exact absurd rfl (notSend nm k u)
    | ReceiveRead nm k => exact absurd ⟨nm, k, rfl⟩ receive
    | _ =>
      dsimp only at hcall
      obtain ⟨r, hr, -⟩ := bind_ok_inv hcall
      exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := hok
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.host_call.erase mem s now call r).mp hr
  exact ⟨r, w, hw,
    (tcp_host_call_bounded mem ⟨hBuf, hRuns, hRows, hOwed⟩ s now call hn).run_le hw⟩

/-- A SEND of `data` returns, within `hostCallBound`, on the state that holds
`data` in the send room: `n` that state's rows, `O` its owed ring's places. -/
theorem tcp_host_call_send_work
    (hBuf : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (key : Std.Array U8 32#usize) {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (inv : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey deviceMtu s l h)
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (k : Usize) (urgent : Bool)
    (data : Slice U8) {room : Option (Slice U8 × Slice U8)}
    {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (hroom : fictionet_layer_tcp.stream.Tcp.send_room mem s nm = ok (room, back)) {n : Usize}
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
      (sendWrittenState room back data).rows = ok n) :
    ∃ out w, (fictionet_layer_tcp.Counted.Tcp.host_call mem (sendWrittenState room back data)
        now (.SendWritten nm (Slice.len data) urgent)).run = ok (out, w) ∧
      w ≤ hostCallBound n.val
        ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view (sendWrittenState room back data).owed).length := by
  obtain ⟨x, s', es, hcall, -⟩ :=
    (TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu) mem hBuf hRuns
      hRows hOwed config key).call now (.SendWritten nm k urgent, data) ⟨trivial, nofun⟩ inv
  dsimp only at hcall
  obtain ⟨p, hp, hrest⟩ := bind_ok_inv hcall
  rw [hroom, ok.injEq] at hp
  subst hp
  obtain ⟨r, hr, -⟩ := bind_ok_inv hrest
  obtain ⟨w, hw⟩ := (fictionet_layer_tcp.Counted.Tcp.host_call.erase mem _ now _ r).mp hr
  exact ⟨r, w, hw,
    (tcp_host_call_bounded mem ⟨hBuf, hRuns, hRows, hOwed⟩ _ now _ hn).run_le hw⟩

end StackWork.Tcp
