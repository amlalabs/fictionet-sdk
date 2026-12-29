import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicClockContextObservationsTime
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Time.TotalMicros

/-! # The public wake reads against the joined deadline

`public_wake_reads_of_joined` turns the checked equations of `PollWake` into the
answer of both reads at every timestamp. `public_wake_selected` gives the joined
deadline itself: the least of the Link and IP, TCP and UDP deadlines, whatever
the fast path of the socket set skips. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined lm im TM UM B G C O U P Rows Addr

/-- The deadline of the TCP host of a socket set. -/
abbrev tcpHostWake (tcp : sockets.TcpMemory TM TE B G C O) (ss : Socks) : Result U64 :=
  fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    tcp.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host

/-- The deadline of the UDP layer of a socket set. -/
abbrev udpLayerWake (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Result U64 :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
    udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp

/-- The two facts under which the socket set may skip a transport's deadline. -/
structure PublicWakeReady (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Prop where
  tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX
  udpIdle : ss.udp.count = 0#usize → udpLayerWake udp ss = ok core.num.U64.MAX

/-- Where the joined deadline comes from: each layer's own deadline, the one the
socket set answers, and the least of them. -/
structure PublicWakeSelected (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im) (ss : Socks)
    (wake : U64) : Prop where
  layers : ∃ lower tcpWake udpWake socketWake, Stack.lower_wake lm.mem im.mem s.stack = ok lower ∧
    tcpHostWake tcp ss = ok tcpWake ∧ udpLayerWake udp ss = ok udpWake ∧
    sockets.upper.SocketSet.wake tcp udp ss = ok socketWake ∧
    socketWake.val = min tcpWake.val udpWake.val ∧
    wake.val = min lower.val (min tcpWake.val udpWake.val)

/-- What both public wake reads answer, with the interface they return. -/
structure PublicWakeReads (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im) (ss : Socks)
    (timestamp : time.Instant) (wake : U64) : Prop where
  reads : ∃ at_ delay, iface.InterfaceOf.poll_at lm.mem im.mem tcp udp s timestamp ss = ok (at_, s) ∧
    iface.InterfaceOf.poll_delay lm.mem im.mem tcp udp s timestamp ss = ok (delay, s) ∧
    PublicWakeAnswer s.stack.last_now timestamp wake at_ delay

/-- The least of two deadlines as the native comparisons choose it. -/
theorem wake_min_val (a b : U64) : (if a < b then a else b).val = min a.val b.val := by
  by_cases lt : a < b
  · have : a.val < b.val := lt
    rw [ite_eq_left lt]; omega
  · have : ¬ a.val < b.val := lt
    rw [ite_eq_right lt]; omega

/-- The joined deadline exists and is the least deadline of the four layers. -/
theorem public_wake_selected
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s : ifaceOn! lm im} {ss : Socks} {control : Control} {joined : Layers}
    {lower tcpWake udpWake : U64}
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (ready : PublicWakeReady tcp udp ss)
    (lowerRead : Stack.lower_wake lm.mem im.mem s.stack = ok lower)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpLayerWake udp ss = ok udpWake) :
    ∃ wake, ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst lm im joined = ok wake ∧
      PublicWakeSelected tcp udp s ss wake := by
  have plain := StackGlue.wake_of_layers_eq
    tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
    s.stack ⟨{ ss.tcp.host with rows := joined.upper.first.rows }, ss.udp.udp⟩
    control.holder control.networkPending control.transportPending
  change _ = ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst
    udp.fictionet_layer_udpmemoryMemoryInst lm im
    (withTcpRows (joinedView s ss control) joined.upper.first.rows) at plain
  rw [← related.2, lowerRead, Std.bind_ok] at plain
  have tcpRows := TcpLayerTop.wake_rows (tcp := tcp.fictionet_layer_tcpmemoryMemoryInst) related.1
  rw [← tcpRows] at plain
  unfold tcpHostWake at tcpRead
  unfold udpLayerWake at udpRead
  rw [tcpRead, Std.bind_ok, udpRead, Std.bind_ok] at plain
  refine ⟨_, plain.symm, ⟨lower, tcpWake, udpWake, if tcpWake < udpWake then tcpWake else udpWake,
    lowerRead, tcpRead, udpRead, ?_, wake_min_val _ _, ?_⟩⟩
  · rw [socket_set_wake_eq tcp udp ss s.stack.turn control.holder ready.tcpIdle ready.udpIdle]
    unfold StackDriven.Prepare.transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake
    simp only [tcpRead, udpRead, Std.bind_ok]
    split <;> rfl
  · rw [wake_min_val, wake_min_val]

/-- Both public wake reads answer the joined deadline at every timestamp and
return the interface they were called on. -/
theorem public_wake_reads_of_joined
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s : ifaceOn! lm im} {ss : Socks} {control : Control} {joined : Layers} {wake : U64}
    (related : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s ss control joined)
    (ready : PublicWakeReady tcp udp ss)
    (joinedWake : ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst lm im joined = ok wake) (timestamp : time.Instant) :
    PublicWakeReads tcp udp s ss timestamp wake := by
  have atEq := poll_at_joined_eq tcp udp s ss control joined timestamp wake related
    ready.tcpIdle ready.udpIdle joinedWake
  have delayEq := poll_delay_joined_eq tcp udp s ss control joined timestamp wake related
    ready.tcpIdle ready.udpIdle joinedWake
  obtain ⟨raw, rawRun, _⟩ := micros_to_ms_spec timestamp.micros
  have rawRead : iface.instant_to_ms timestamp = ok raw := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [rawRun]
  let now : U64 := if raw < s.stack.last_now then s.stack.last_now else raw
  have nowRead : Stack.clamped_now lm.mem im.mem s.stack raw = ok now := by
    rw [StackEffect.clamped_now_eq, StackEffect.clampedNow]
  obtain ⟨base, at_, delay, baseRun, atRun, delayRun, answer⟩ :=
    public_wake_answer_of_formula s.stack.last_now timestamp wake now (by
      intro raw' run
      obtain rfl := Library.ok_inj (rawRun.symm.trans run)
      rfl)
  rw [baseRun, rawRead, Std.bind_ok, Std.bind_ok, nowRead, Std.bind_ok] at atEq delayEq
  dsimp only at atEq delayEq
  rw [atRun, Std.bind_ok] at atEq delayEq
  refine ⟨⟨_, _, ?_, ?_, answer⟩⟩
  · rw [atEq]; cases at_ <;> rfl
  · rw [delayEq]
    cases at_ with
    | none => cases Library.ok_inj delayRun; rfl
    | some w =>
      dsimp only at delayRun ⊢
      obtain ⟨d, run, rest⟩ := Library.bind_ok_inv delayRun
      cases Library.ok_inj rest
      rw [run, Std.bind_ok]; rfl

#print axioms public_wake_selected
#print axioms public_wake_reads_of_joined

end StackGlue.Poll
