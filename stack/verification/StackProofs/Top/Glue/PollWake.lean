import StackProofs.Effect.Facade.Clock
import StackProofs.Top.Glue.PollTcpWakeRows
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.Wake
import FictionetStack.Groups.Stack_lower_wake
import FictionetStack.Groups.time_Duration
import FictionetStack.Groups.sockets_tcp_TcpSockets_live
import Library
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros
import FictionetStack.Groups.Stack_next_poll_ms
import FictionetStack.Groups.iface_InterfaceOf_poll_at
import FictionetStack.Groups.iface_InterfaceOf_poll_delay
import FictionetStack.Groups.sockets_upper_SocketSet_wake

/-! Public wake readback (`poll_at` and `poll_delay`) against the joined layers. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Wake of the full four-layer joined state. -/
abbrev ifaceWake
    (tcp : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udp : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (R MB : Usize) :=
  layer.Chain.Insts.Fictionet_coreLayerLayer.wake
    (transportsTakes tcp udp) (transportsTakes tcp udp).LayerInst
    (networkTakes R MB) (networkTold R MB) (transportsLearns tcp udp)

/-- When inactive socket sets report idle wakes, `SocketSet.wake` equals the
transport pair's wake. -/
theorem socket_set_wake_eq
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (turn holder : layer.Turn)
    (tcpIdle : socketSet.tcp.count = 0#usize → socketSet.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host = ok core.num.U64.MAX)
    (udpIdle : socketSet.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp = ok core.num.U64.MAX) :
    sockets.upper.SocketSet.wake tcpMem udpMem socketSet =
      (transportsTakes tcpMem.fictionet_layer_tcpmemoryMemoryInst
        udpMem.fictionet_layer_udpmemoryMemoryInst).LayerInst.wake
        ⟨socketSet.tcp.host, fictionet_layer_tcp.PROTOCOL, socketSet.udp.udp,
         fictionet_layer_udp.PROTOCOL, turn, holder⟩ := by
  unfold sockets.upper.SocketSet.wake sockets.tcp.TcpSockets.live transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake
  simp only [Std.bind_ok]
  have hTcpStep :
      (if (socketSet.tcp.count > 0#usize || socketSet.tcp.pending) = true then do
        let tcp_wake1 ←
          fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
            tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host
        ok (socketSet.tcp, tcp_wake1)
      else ok (socketSet.tcp, core.num.U64.MAX)) =
      (do
        let tcp_wake1 ←
          fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
            tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host
        ok (socketSet.tcp, tcp_wake1)) := by
    by_cases hLive : (socketSet.tcp.count > 0#usize) || socketSet.tcp.pending
    · simp only [hLive, ↓reduceIte]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hLive
      have hCount : socketSet.tcp.count = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hNotPos : ¬ (0 < socketSet.tcp.count.val) := hLive.1
        change socketSet.tcp.count.val = 0
        omega
      have hIdle := tcpIdle hCount hLive.2
      simp only [hCount, hLive.2, show ¬ (0#usize > 0#usize) by decide,
        decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hIdle, Std.bind_ok]
  have hUdpStep :
      (if socketSet.udp.count > 0#usize then
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp
      else ok core.num.U64.MAX) =
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp := by
    by_cases hPos : socketSet.udp.count > 0#usize
    · simp only [hPos, ↓reduceIte]
    · have hCount : socketSet.udp.count = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hNotPos : ¬ (0 < socketSet.udp.count.val) := hPos
        change socketSet.udp.count.val = 0
        omega
      simp only [hPos, ↓reduceIte, udpIdle hCount]
  rw [hTcpStep]
  simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair, hUdpStep]
  by_cases hTcpLive : (socketSet.tcp.count > 0#usize) || socketSet.tcp.pending
  · have hSelTcp : (socketSet.tcp.count > 0#usize ||
        core.convert.num.FromUsizeBool.from socketSet.tcp.pending > 0#usize) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hTcpLive ⊢
      rcases hTcpLive with hC | hP
      · exact Or.inl hC
      · rw [hP]; exact Or.inr (by decide)
    congr 1
    funext tcpWake
    by_cases hUdpPos : socketSet.udp.count > 0#usize
    · congr 1
      funext udpWake
      simp only [lift, Std.bind_ok, facade.select_transport_wake, hSelTcp, hUdpPos, ↓reduceIte]
    · have hUdpCount : socketSet.udp.count = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hNotPos : ¬ (0 < socketSet.udp.count.val) := hUdpPos
        change socketSet.udp.count.val = 0
        omega
      rw [udpIdle hUdpCount]
      simp only [Std.bind_ok, lift, facade.select_transport_wake, hSelTcp, hUdpPos, ↓reduceIte]
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hTcpLive
    have hTcpCount : socketSet.tcp.count = 0#usize := by
      apply UScalar.eq_of_val_eq
      have hNotPos : ¬ (0 < socketSet.tcp.count.val) := hTcpLive.1
      change socketSet.tcp.count.val = 0
      omega
    rw [tcpIdle hTcpCount hTcpLive.2]
    simp only [Std.bind_ok]
    have hSelTcpFalse : (socketSet.tcp.count > 0#usize ||
        core.convert.num.FromUsizeBool.from socketSet.tcp.pending > 0#usize) = false := by
      rw [hTcpCount, hTcpLive.2]; decide
    by_cases hUdpPos : socketSet.udp.count > 0#usize
    · congr 1
      funext udpWake
      simp only [lift, Std.bind_ok, facade.select_transport_wake, hSelTcpFalse,
        Bool.false_eq_true, hUdpPos, ↓reduceIte]
    · have hUdpCount : socketSet.udp.count = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hNotPos : ¬ (0 < socketSet.udp.count.val) := hUdpPos
        change socketSet.udp.count.val = 0
        omega
      rw [udpIdle hUdpCount]
      simp only [Std.bind_ok, lift, facade.select_transport_wake, hSelTcpFalse,
        Bool.false_eq_true, hUdpPos, ↓reduceIte]

/-- Public `poll_at` reads the joined wake, clamps against `timestamp`, and
leaves the interface state unchanged. -/
theorem poll_at_joined_eq
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (timestamp : time.Instant) (wake : U64)
    (related : RelatedByRows
      tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s socketSet control joined)
    (tcpIdle : socketSet.tcp.count = 0#usize → socketSet.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host = ok core.num.U64.MAX)
    (udpIdle : socketSet.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp = ok core.num.U64.MAX)
    (joinedWake : ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
      udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined = ok wake) :
    iface.InterfaceOf.poll_at tcpMem udpMem s timestamp socketSet = (do
      let base ← facade.effective_micros s.stack.last_now timestamp.micros
      let rawMs ← iface.instant_to_ms timestamp
      let now ← Stack.clamped_now s.stack rawMs
      let nextMs :=
        if wake = core.num.U64.MAX then none
        else if wake < now then some now
        else some wake
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some { micros := «at» }, s)) := by
  have hWakeLayers := StackGlue.wake_of_layers_eq
    tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst
    s.stack ⟨socketSet.tcp.host, socketSet.udp.udp⟩
    control.holder control.networkPending control.transportPending
  change _ = ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst R MB (joinedView s socketSet control) at hWakeLayers
  have hWrittenWake := StackGlue.wake_of_layers_eq
    tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst
    s.stack ⟨{ socketSet.tcp.host with rows := joined.upper.first.rows }, socketSet.udp.udp⟩
    control.holder control.networkPending control.transportPending
  change _ = ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
    udpMem.fictionet_layer_udpmemoryMemoryInst R MB
    (withTcpRows (joinedView s socketSet control) joined.upper.first.rows) at hWrittenWake
  rw [related.2, ← hWrittenWake, ← tcp_wake_rows related.1, hWakeLayers] at joinedWake
  rw [joinedWake] at hWakeLayers
  obtain ⟨lowerWake, hLower, hRest1⟩ := Library.bind_ok_inv hWakeLayers
  obtain ⟨tcpWake, hTcp, hRest2⟩ := Library.bind_ok_inv hRest1
  obtain ⟨udpWake, hUdp, hRest3⟩ := Library.bind_ok_inv hRest2
  have hWakeVal : (if lowerWake < (if tcpWake < udpWake then tcpWake else udpWake) then lowerWake
      else if tcpWake < udpWake then tcpWake else udpWake) = wake :=
    Library.ok_inj hRest3
  have hSocketWake :
      sockets.upper.SocketSet.wake tcpMem udpMem socketSet =
        ok (if tcpWake < udpWake then tcpWake else udpWake) := by
    rw [socket_set_wake_eq tcpMem udpMem socketSet s.stack.turn control.holder tcpIdle udpIdle]
    unfold transportsTakes
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.wake
    simp only [hTcp, hUdp, Std.bind_ok]
    split <;> rfl
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  obtain ⟨rawMs, hRawMs, _⟩ := micros_to_ms_spec timestamp.micros
  have hRaw : iface.instant_to_ms timestamp = ok rawMs := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [hRawMs]
  have hClampEx : ∃ now, Stack.clamped_now s.stack rawMs = ok now := by
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨now, hNow⟩ := hClampEx
  let nextMs : Option U64 :=
    if wake = core.num.U64.MAX then none
    else if wake < now then some now
    else some wake
  obtain ⟨atOpt, hAt, _⟩ := poll_at_micros_spec base nextMs
  unfold iface.InterfaceOf.poll_at Stack.next_poll_ms
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq, StackTime.from_micros_eq]
  have hMinOk :
      (if lowerWake < (if tcpWake < udpWake then tcpWake else udpWake) then ok lowerWake
       else ok (if tcpWake < udpWake then tcpWake else udpWake) : Result U64) = ok wake := by
    rw [← hWakeVal]
    split_ifs <;> rfl
  simp only [Std.bind_ok, hBase, hRaw, hSocketWake, hNow, hLower, hMinOk]
  have hNextEq :
      (if wake = core.num.U64.MAX then ok none
       else if wake < now then ok (some now)
       else ok (some wake) : Result (Option U64)) = ok nextMs := by
    dsimp only [nextMs]
    split_ifs <;> rfl
  rw [hNextEq, Std.bind_ok]
  change (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some ({ micros := «at» } : time.Instant), s)) =
    (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» => ok (some ({ micros := «at» } : time.Instant), s))
  rfl

/-- Public `poll_delay` computes the delay from the same joined wake and leaves
the interface state unchanged. -/
theorem poll_delay_joined_eq
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (timestamp : time.Instant) (wake : U64)
    (related : RelatedByRows
      tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s socketSet control joined)
    (tcpIdle : socketSet.tcp.count = 0#usize → socketSet.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host = ok core.num.U64.MAX)
    (udpIdle : socketSet.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp = ok core.num.U64.MAX)
    (joinedWake : ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
      udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined = ok wake) :
    iface.InterfaceOf.poll_delay tcpMem udpMem s timestamp socketSet = (do
      let base ← facade.effective_micros s.stack.last_now timestamp.micros
      let rawMs ← iface.instant_to_ms timestamp
      let now ← Stack.clamped_now s.stack rawMs
      let nextMs :=
        if wake = core.num.U64.MAX then none
        else if wake < now then some now
        else some wake
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at»
        ok (some { micros := d }, s)) := by
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  obtain ⟨rawMs, hRawMs, _⟩ := micros_to_ms_spec timestamp.micros
  have hRaw : iface.instant_to_ms timestamp = ok rawMs := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [hRawMs]
  have hClampEx : ∃ now, Stack.clamped_now s.stack rawMs = ok now := by
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨now, hNow⟩ := hClampEx
  let nextMs : Option U64 :=
    if wake = core.num.U64.MAX then none
    else if wake < now then some now
    else some wake
  obtain ⟨atOpt, hAt, _⟩ := poll_at_micros_spec base nextMs
  unfold iface.InterfaceOf.poll_delay time.Duration.from_micros
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq]
  rw [poll_at_joined_eq tcpMem udpMem s socketSet control joined timestamp wake
    related tcpIdle udpIdle joinedWake]
  simp only [Std.bind_ok, hBase, hRaw, hNow]
  change (do
      let (o, self1) ← (do
        let o ← facade.poll_at_micros base nextMs
        match o with
        | none => ok (none, s)
        | some «at» => ok (some ({ micros := «at» } : time.Instant), s))
      match o with
      | none => ok (none, self1)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at».micros
        ok (some ({ micros := d } : time.Duration), self1)) =
    (do
      let o ← facade.poll_at_micros base nextMs
      match o with
      | none => ok (none, s)
      | some «at» =>
        let d ← facade.poll_delay_micros base «at»
        ok (some ({ micros := d } : time.Duration), s))
  cases atOpt with
  | none =>
    rw [hAt]
    simp only [bind_tc_eq, Std.bind_ok]
  | some w =>
    rw [hAt]
    obtain ⟨d, hD, _⟩ := poll_delay_micros_spec base w
    simp only [bind_tc_eq, Std.bind_ok, hD]

/-- When the joined stack has no wake (`U64.MAX`), `poll_at` returns `none`. -/
theorem poll_at_none_of_joined_max
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (related : RelatedByRows
      tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s socketSet control joined)
    (tcpIdle : socketSet.tcp.count = 0#usize → socketSet.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host = ok core.num.U64.MAX)
    (udpIdle : socketSet.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp = ok core.num.U64.MAX)
    (joinedWake : ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
      udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined = ok core.num.U64.MAX) :
    iface.InterfaceOf.poll_at tcpMem udpMem s timestamp socketSet = ok (none, s) := by
  rw [poll_at_joined_eq tcpMem udpMem s socketSet control joined timestamp core.num.U64.MAX
    related tcpIdle udpIdle joinedWake]
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  obtain ⟨rawMs, hRaw, _⟩ := micros_to_ms_spec timestamp.micros
  have hInst : iface.instant_to_ms timestamp = ok rawMs := by
    unfold iface.instant_to_ms
    simp only [StackTime.total_micros_eq]
    simp [hRaw]
  have hClamp : ∃ now, Stack.clamped_now s.stack rawMs = ok now := by
    simp only [StackEffect.clamped_now_eq, StackEffect.clampedNow]
    split_ifs <;> exact ⟨_, rfl⟩
  obtain ⟨now, hNow⟩ := hClamp
  simp [hBase, hInst, hNow, poll_at_micros_none]

/-- When the joined stack has no wake (`U64.MAX`), `poll_delay` returns `none`. -/
theorem poll_delay_none_of_joined_max
    (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : iface.InterfaceOf R MB)
    (socketSet : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (timestamp : time.Instant)
    (related : RelatedByRows
      tcpMem.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      s socketSet control joined)
    (tcpIdle : socketSet.tcp.count = 0#usize → socketSet.tcp.pending = false →
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        tcpMem.fictionet_layer_tcpmemoryMemoryInst socketSet.tcp.host = ok core.num.U64.MAX)
    (udpIdle : socketSet.udp.count = 0#usize →
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
        udpMem.fictionet_layer_udpmemoryMemoryInst socketSet.udp.udp = ok core.num.U64.MAX)
    (joinedWake : ifaceWake tcpMem.fictionet_layer_tcpmemoryMemoryInst
      udpMem.fictionet_layer_udpmemoryMemoryInst R MB joined = ok core.num.U64.MAX) :
    iface.InterfaceOf.poll_delay tcpMem udpMem s timestamp socketSet = ok (none, s) := by
  unfold iface.InterfaceOf.poll_delay
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq]
  obtain ⟨base, hBase, _⟩ := effective_micros_spec s.stack.last_now timestamp.micros
  rw [Std.bind_ok, Std.bind_ok, hBase, Std.bind_ok,
    poll_at_none_of_joined_max tcpMem udpMem s socketSet control joined timestamp
      related tcpIdle udpIdle joinedWake]
  simp only [Std.bind_ok, uncurry_apply_pair]

#print axioms socket_set_wake_eq
#print axioms poll_at_joined_eq
#print axioms poll_delay_joined_eq
#print axioms poll_at_none_of_joined_max
#print axioms poll_delay_none_of_joined_max

end StackGlue.Poll
