import StackProofs.Top.Glue.PollPublicSocketSyncApplicationState
import StackProofs.Top.Glue.PollReceivePrepBootstrap

/-! # The branch a public `sync_sockets` took, and TCP after it -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What the native check compares: the two generations without the bootstrap bit. -/
private theorem needs_iff {a b : U64} {needs : Bool} (tested : facade.needs_config_sync a b = ok needs) :
    needs = true ↔ a &&& ~~~9223372036854775808#u64 ≠ b := by
  unfold facade.needs_config_sync at tested
  simp only [aux_gen_bit_ok, Std.bind_ok, lift] at tested
  obtain rfl := Library.ok_inj tested
  exact bne_iff_ne

/-- TCP after a slow sync, read off the two native calls on its host. -/
theorem SyncSocketsSlowReturn.tcp_done
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ret : SyncSocketsSlowReturn tcp udp s ss ss') : PublicSyncTcp tcp s ss.tcp ss'.tcp := by
  have facade := congrArg (·.tcp) ret.fields
  have run := ret.tcpHost
  rw [TcpEffect.Tcp.layer_unblocked_eq] at run
  by_cases marked : ss.tcp.host.deferred_mask = 0#u8
  · simp only [marked, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    have host := (Library.ok_inj run).symm
    refine ⟨facade, ret.tcpHost, ?_, by rw [host], fun i row' => ?_⟩
    · rw [ite_eq_left marked]; conv_lhs => rw [host]
      rw [host]
    · rw [host, marked]
      have off : ((0#u8 &&& fictionet_layer_tcp.DEFERRED_ROWS) != 0#u8) = false := by
        simp [fictionet_layer_tcp.DEFERRED_ROWS]
      rw [off]
      exact ⟨fun h => ⟨row', h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
  · simp only [bne_iff_ne.mpr marked, ↓reduceIte] at run
    obtain ⟨t', cleared, count, slots⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec
      tcp.fictionet_layer_tcpmemoryMemoryInst tcpRows { ss.tcp.host with device_mtu := s.cx.device_ip_mtu }
      fun on => by
        rw [TcpEffect.Tcp.clear_deferred_eq] at run
        simp only [lift, Std.bind_ok, on, ↓reduceIte] at run
        obtain ⟨n, read, _⟩ := Library.bind_ok_inv run
        exact ⟨n, read⟩
    have host := Library.ok_inj (run.symm.trans cleared)
    refine ⟨facade, ret.tcpHost, ?_, by rw [host]; exact count, fun i row' => by rw [host]; exact slots i row'⟩
    rw [ite_eq_right marked]; conv_lhs => rw [host]
    rw [host]

/-- Only the sockets of the whole state are written. -/
theorem PublicSyncCall.whole {before after : State} (call : PublicSyncCall tcp udp before after) :
    after = { before with sockets := after.sockets } := by
  obtain ⟨_, _, _⟩ := after
  obtain ⟨_, rfl, rfl⟩ := call
  rfl

/-- Every successful call took one of the two branches. Only TCP's row law is
asked for. -/
theorem PublicSyncCall.branch {before after : State}
    (tcpRows : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (call : PublicSyncCall tcp udp before after) : ∃ needs, PublicSyncBranch tcp udp before after needs := by
  obtain ⟨needs, tested, done⟩ := public_sync_sockets_of_run call.ran
  have generation := needs_iff tested
  have whole := call.whole
  cases needs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at done
    refine ⟨_, .fast tested (by_contra fun h => by simpa using generation.mpr h) ?_⟩
    rw [whole, ← Library.ok_inj done]
  | true =>
    simp only [↓reduceIte] at done
    have ret := sync_sockets_slow_return done
    refine ⟨_, .slow tested (generation.mp rfl) done whole ?_ ret.generation (ret.tcp_done tcpRows)⟩
    conv_lhs => rw [ret.fields]
    conv_rhs => rw [ret.fields]

/-- A second call with the same interface writes nothing. `clean` says the
interface's own generation has the bootstrap bit clear, as every configured
interface has. -/
theorem PublicSyncCall.repeated {before after again : State}
    (clean : facade.has_aux_flag before.ifaceState.stack.config_gen = ok false)
    (first : PublicSyncCall tcp udp before after) (second : PublicSyncCall tcp udp after again) :
    again = after := by
  have settled : facade.needs_config_sync after.sockets.config_gen after.ifaceState.stack.config_gen = ok false := by
    rw [first.ifaceEq]
    obtain ⟨needs, tested, done⟩ := public_sync_sockets_of_run first.ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at done
      rw [← Library.ok_inj done]; exact tested
    | true =>
      simp only [↓reduceIte] at done
      obtain ⟨flag, _, set_⟩ := (sync_sockets_slow_return done).generation
      exact needs_config_sync_aux_gen_self flag clean set_
  obtain ⟨needs, tested, done⟩ := public_sync_sockets_of_run second.ran
  obtain rfl := Library.ok_inj (tested.symm.trans settled)
  simp only [Bool.false_eq_true, ↓reduceIte] at done
  rw [second.whole, ← Library.ok_inj done]

/-- TCP's history goes on with no event when the device MTU is the one it was
opened at. -/
theorem PublicSyncCall.tcp_fixed_mtu {before after : State}
    {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {log : List TcpLayerTopJoin.TcpSettleEv} {h : List TcpLayerTopJoin.LayerEvSettle}
    (call : PublicSyncCall tcp udp before after) (mtu : before.ifaceState.cx.device_ip_mtu = deviceMtu)
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey deviceMtu before.sockets.tcp.host log h) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst laws config key
      cookieKey deviceMtu after.sockets.tcp.host log h := by
  obtain ⟨needs, _, done⟩ := public_sync_sockets_of_run call.ran
  cases needs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at done
    rw [← Library.ok_inj done]; exact rel
  | true =>
    simp only [↓reduceIte] at done
    have run := (sync_sockets_slow_return done).tcpHost
    have held := TcpTop.setDeviceMtu rel
    rw [← mtu, TcpEffect.Tcp.set_device_mtu_eq] at held
    have same_ := Library.ok_inj held
    have run : (TcpLayerTopInv.tcpTakes tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.unblocked before.sockets.tcp.host =
        ok after.sockets.tcp.host := by rw [← same_] at run ⊢; exact run
    obtain ⟨kept, base, related⟩ := rel
    obtain ⟨next, ran, related⟩ := TcpLayerTopJoin.tcp_resolution_unblocked related
      (TcpLayerTopJoin.lasting_settledBefore log)
    obtain rfl := Library.ok_inj (ran.symm.trans run)
    exact ⟨kept, base, related⟩

#print axioms SyncSocketsSlowReturn.tcp_done
#print axioms PublicSyncCall.whole
#print axioms PublicSyncCall.branch
#print axioms PublicSyncCall.repeated
#print axioms PublicSyncCall.tcp_fixed_mtu

end StackGlue.Poll
