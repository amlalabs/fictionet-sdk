import NetProofs.Lemmas.Calls.FreshMemory
import NetProofs.Lemmas.Calls.OwnedMemory
import NetProofs.Lemmas.Calls.SetOf
import StackProofs.Lemmas.OwnedSocketSetNew
import StackProofs.Top.SocketLayout
import TcpLayer.Top.Calls.InUse
import TcpLayer.Top.Calls.Sizes
import UdpLayer.Top.InUse
import UdpLayer.Top.New

/-! # What `build::set_of` answers on new heap memory

`set_of` makes both transport layers and the socket set, on memory already
allocated. On memory of the sizes `cfg`'s layout asks for it always answers.

That `Builder::build` takes such memory from the heap, or answers its refusal, is in `NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetAccept (HeapMemory)
open StackEffect
open StackTop.SocketLayout (Valid Fits)

set_option autoImplicit false

namespace NetCalls

/-- Rows are numbered by `u32`, and at most half of `usize` resets are owed at once. -/
structure Numbered (cfg : sockets.layout.SocketConfig) : Prop where
  resets : cfg.tcp.resets.val ≤ Usize.max / 2
  connections : cfg.tcp.connections.val ≤ U32.max
  sockets : cfg.udp.sockets.val ≤ U32.max

/-- **`set_of` answers on new heap memory for any `cfg` whose layout fits `usize`**: a socket set exactly when
the layers take the sizes and the rows can be numbered. Without the layout, `Builder::layout` refuses first. -/
theorem set_of_answers {A G : Type} (acquire : Bool) (later : fictionet_net.iface.heap.Heap G A)
    {cfg : sockets.layout.SocketConfig} {g : G} {memory : HeapMemory A G} (fresh : FreshMemory cfg g memory) (fits : Fits cfg) (keys : fictionet_net.iface.build.SetKeys) :
    ∃ made, fictionet_net.iface.build.set_of
        (fictionet_net.iface.owned.OwnedTcp.Insts.Fictionet_stackSocketsTcpMemoryBlockTcpEntryABlockU8ABlockRunABlockConnBlockU8ABlockRunAABlockOwedA A)
        (ownedUdp acquire later) cfg memory keys = ok made ∧
      (made.isSome ↔ Valid cfg ∧ Numbered cfg) := by
  obtain ⟨tcpRows, tcpOwed, tcpEntries, udpRows, udpAddresses, udpEntries⟩ := memory
  obtain ⟨⟨row, new, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := fresh
  obtain ⟨_, _, _, _, _, _, metas, bytes⟩ := fits
  rw [owned_tcp]
  let udpMem := (ownedUdp acquire later).fictionet_layer_udpmemoryMemoryInst
  obtain ⟨tcpMade, tcpRun, tcpSome, tcpRows⟩ := vec_tcp_new_answers new.on keys.isn.seed
  cases tcpMade with
  | none =>
    refine ⟨none, set_of_tcp_refused tcpRun, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at tcpSome ⊢
    exact fun ⟨⟨some_reset, receive, send, _, _⟩, numbered⟩ => tcpSome ⟨receive, send, some_reset, numbered.resets⟩
  | some tcp =>
  obtain ⟨receive, send, some_reset, resets⟩ := tcpSome.mp rfl
  have tcpFree := TcpLayerTopStart.tcp_new_not_in_use _ StorageSliceVec.vecTcpStorageLaws.rows tcpRun
  obtain ⟨host, installed, hostRows, hostFree⟩ : ∃ host,
      TcpLayerTopStart.InstallsCookieKey StorageSliceVec.vecTcpMemory tcp host (keys.cookie.map (·.seed)) ∧
      host.rows = tcp.rows ∧ fictionet_layer_tcp.stream.Tcp.in_use StorageSliceVec.vecTcpMemory host = ok false := by
    cases keys.cookie with
    | none => exact ⟨tcp, rfl, rfl, tcpFree⟩
    | some k =>
      obtain ⟨keyed, run, rows, free⟩ := TcpLayerTopStart.set_cookie_key_in_use StorageSliceVec.vecTcpMemory tcp k
      exact ⟨keyed, run, rows, free.trans tcpFree⟩
  obtain ⟨udpMade, udpRun, udpSome, udpRows⟩ := udp_new_answers (mem := udpMem) (owned_udp_bootstrap acquire later) rfl rfl rfl
    (owned_udp_lawful acquire later).simRows cfg.udp
    (rows := ⟨⟨SameVec.same (emptySocket cfg.udp) cfg.udp.sockets, cfg.udp.sockets⟩, g⟩)
    (SameVec.thenOk (on_heap_as_ref _) (congrArg ok (SameVec.same_len _ _)))
    (fun i => SameVec.thenOk (on_heap_as_ref _) (congrArg (ok ·[i.val]?) (SameVec.same_val _ _))) metas bytes
    keys.udp_ports.seed
  cases udpMade with
  | none =>
    refine ⟨none, set_of_udp_refused tcpRun installed udpRun, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at udpSome ⊢
    exact fun ⟨⟨_, _, _, entries, payload⟩, _⟩ => udpSome ⟨entries, payload⟩
  | some udp =>
  obtain ⟨entries, payload⟩ := udpSome.mp rfl
  have udpFree := UdpLayerTop.udp_new_not_in_use udpMem (owned_udp_lawful acquire later).rows udpRun
  obtain ⟨setMade, setRun, meaning⟩ := socket_set_new_answers (udpMem := ownedUdp acquire later) cfg.id (tcp := host)
    (udp := udp) ((congrArg (·.slice.len) hostRows).trans (tcpRows tcp rfl)) (udpRows udp rfl)
    (table_as_mut ⟨SameVec.same sockets.UdpEntry.EMPTY cfg.udp.sockets, cfg.udp.sockets⟩) rfl hostFree udpFree (capacitiesOf cfg)
    ⟨_, _, (TcpTop.installs_buffer_sizes installed).trans (TcpTop.new_buffer_sizes tcpRun),
      UdpLayerSim.udp_new_tells_config udpRun, rfl⟩
  have valid : Valid cfg := ⟨some_reset, receive, send, entries, payload⟩
  split at meaning
  next small =>
    obtain ⟨set, rfl⟩ := meaning
    exact ⟨some set, set_of_layers_made (made := .Ok set) tcpRun installed udpRun setRun,
      fun _ => ⟨valid, resets, small.1, small.2⟩, fun _ => rfl⟩
  next big =>
    subst meaning
    refine ⟨none, set_of_layers_made (made := .Err .TooManyRows) tcpRun installed udpRun setRun, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun ⟨_, numbered⟩ => big ⟨numbered.connections, numbered.sockets⟩

end NetCalls
