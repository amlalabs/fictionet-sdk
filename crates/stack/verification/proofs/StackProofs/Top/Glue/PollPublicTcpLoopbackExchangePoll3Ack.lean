import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeAckTx
import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept
import TcpLayer.Top.Calls.EmitFixed

/-! # Bare-IP loopback TCP third poll: SYN-ACK ingress and bare ACK egress

Proves the actual third poll (`InterfaceOf.poll` at `loopbackZeroInstant` on
`bareIpLoopbackDevice` carrying `p2.synAckFrame`): skips `sync_sockets_slow`,
delivers the 32-byte SYN-ACK to client `row 1` (`SynSent -> Established`),
empties the receive queue, emits the exact 40-byte IPv4+TCP bare ACK frame
(`Ipv4Encodes` + RFC `TcpProtoSpec.WireRoundTrip.encode`) into
`dev.queue = [ackFrame]`, and preserves `BareIpLoopbackStackQuiet`. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4 {α β γ δ ε : Type} {run : Result (α × β × γ × δ)} {a : α} {b : β} {c : γ}
    {d : δ} {f : α → β → γ → δ → Result ε} {target : Result ε}
    (first : run = ok (a, b, c, d)) (rest : f a b c d = target) :
    (do let (x, y, z, w) ← run; f x y z w) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- Result bundle for the concrete bare-IP loopback third-poll TCP bare ACK
prepare, emit, and post-ACK quiet check at `now = 0`. -/
structure BareIpLoopbackAckTxOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool) where
  srvAck32 : U32
  clientQuiet : LoopbackTcpRow
  hostPrep : AppVecTcpHost
  hostAfter : AppVecTcpHost
  ackBuilt : output.Built
  srvAckWire : seq.wire p2.synAckTx.srvNext64 = ok srvAck32
  srvAckVal : srvAck32.val = (p2.synAckTx.srvIss32.val + 1) % 2 ^ 32
  prepareAck :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory
      { p2.synAckTx.hostAfter with
        rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
        advice_owed := adv }
      0#u64 =
      ok (some { len := 20#usize, requested := loopbackAckIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { p2.synAckTx.hostAfter with
      rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
      advice_owed := adv
      prepared := .Row 1#usize
      built := ackBuilt }
  emitAck : ∀ (out : Slice U8), out.length = 20 →
    ∃ out' : Slice U8,
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
        vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
      out'.length = 20 ∧
      TcpSegmentRfc.tb out'.val =
        TcpProtoSpec.WireRoundTrip.encode
          (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
          (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 srvAck32)
  hostAfterEq : hostAfter =
    { p2.synAckTx.hostAfter with
      rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientQuiet
      advice_owed := adv
      turn := 0#usize
      prepared := .Nothing
      built := ackBuilt }
  clientMask : clientQuiet.incarnation.cold_mask = clientEstab.incarnation.cold_mask
  clientFields : LoopbackClientQuietEstabFields clientQuiet serverPort clientPort
    p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)

/-- Two-row bare-IP loopback third-poll TCP bare ACK prepare, RFC wire emission,
and post-ACK quiet check for client `row 1` at `now = 0`. -/
theorem bare_ip_loopback_tcp_ack_tx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool)
    (hSrvEdgeVal : srvEdge64.val = p2.synAckTx.srvNext64.val + 8192)
    (hE : LoopbackClientEstabFields clientEstab serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64) :
    Nonempty (BareIpLoopbackAckTxOutcome p2 clientEstab srvEdge64 adv) := by
  let host0 : AppVecTcpHost :=
    { p2.synAckTx.hostAfter with
      rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
      advice_owed := adv }
  have hHost0Clk : p2.synAckTx.hostAfter.clock = 0#u64 := by
    rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostClock
  have hHost0Owed : host0.owed_len = 0#usize := by
    change p2.synAckTx.hostAfter.owed_len = 0#usize
    rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostOwedLen
  have hHost0Def : host0.deferred_mask = 0#u8 := by
    change p2.synAckTx.hostAfter.deferred_mask = 0#u8
    rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostDeferredMask
  have hHost0Turn : host0.turn = 1#usize := by
    change p2.synAckTx.hostAfter.turn = 1#usize; rw [p2.synAckTx.hostAfterEq]
  have hCliAckWire : seq.wire p1.synTx.next64 = ok p2.synAckTx.cliAck32 := by
    have hEqNext : p2.cliNext64 = p1.synTx.next64 := by
      apply UScalar.eq_of_val_eq
      rw [p2.cliNextVal, p2.cliIssVal, p1.synTx.nextVal, p1.synTx.issVal]
    rw [← hEqNext]; exact p2.synAckTx.cliAckWire
  obtain ⟨srvAck32, clientQuiet, hSrvAckWire, hSrvAckVal, hPlan, hBuild, hWrite, hSent, hQuietF, clientMask⟩ :=
    loopback_conn_ack_tx_and_mask clientEstab serverPort clientPort
      p1.synTx.iss32 p2.synAckTx.cliAck32 p2.synAckTx.srvIss32
      p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64
      hE p1.synTx.issVal p1.synTx.nextVal hCliAckWire
      p2.synAckTx.srvIssVal p2.synAckTx.srvNextVal hSrvEdgeVal
  let ackPlan : output.Plan := { seq := p1.synTx.next64, text := 0#u64, flags := arrive.ACK }
  let ackBuilt : output.Built := { plan := ackPlan, header := 20#usize, window := 8192#u16 }
  let hostPrep : AppVecTcpHost :=
    { host0 with prepared := .Row 1#usize, built := ackBuilt }
  have hCast0 : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have hHost0Key : p2.synAckTx.hostAfter.key = tcpKey := by
    rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostKey
  have hPlanRow : plan_row bRef bMut eRef eMut clientEstab tcpKey host0.micros host0.built 0#u64 =
      ok (1#u8, clientEstab, ackBuilt) := by
    rw [TcpEffect.plan_row_eq, loopback_clock_kept hE.now, Std.bind_ok]
    have hUnsentF : user.Conn.syn_unsent bRef bMut eRef eMut clientEstab = ok false := by
      unfold user.Conn.syn_unsent; rw [hE.state]; cases clientEstab.incarnation.isn <;> simp
    rw [hUnsentF, Std.bind_ok, ite_eq_right (by decide : ¬ false = true), Std.bind_ok,
      loopback_wait_kept hE.sendBufLen (hE.sendNext.trans hE.sendUna.symm) hE.coldTxClear
        (.inr (TcpEffect.finUnsent_none _ hE.sendFin)), Std.bind_ok, hPlan, Std.bind_ok]
    simp only [show ¬ ((0#u64 : U64) > 0#u64) by decide,
      show ¬ (p1.synTx.next64 < clientEstab.incarnation.send.max) by rw [hE.sendMax]; exact lt_irrefl _,
      ↓reduceIte]
    rw [hBuild, Std.bind_ok]
  have hRow1Ack : Tcp.offer vecTcpMemory host0 1#usize 0#u64 = ok (some 20#usize, hostPrep) := by
    rw [TcpEffect.Tcp.offer_eq]
    dsimp only [host0]
    rw [loopback_row_mut _ _ 1#usize, Std.bind_ok, Std.uncurry_apply_pair]
    have hGet1 : ((loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some clientEstab := rfl
    rw [hGet1]; dsimp only
    have hWakeOff : TcpLayerTier1.offerWakeActive clientEstab = false := by
      unfold TcpLayerTier1.offerWakeActive; rw [hE.timers, hE.twAtFar]; unfold conn.Timers.NONE; simp
    rw [hWakeOff]
    simp only [Bool.false_eq_true, ↓reduceIte, hHost0Clk, hHost0Key,
      show ¬ ((0#u64 : U64) > 0#u64) by decide, Std.bind_ok, Std.uncurry_apply_pair]
    rw [hE.owes, hE.reset]
    simp only [↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    have hEta : ({ clientEstab with owes := true, reset := conn.Reset.None } : LoopbackTcpRow) =
        clientEstab := by rw [← hE.owes, ← hE.reset]
    rw [hEta]
    apply thenOk3 hPlanRow
    have hNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
    have hLenBuilt : output.Built.length ackBuilt = ok 20#usize := by
      unfold output.Built.length
      simp only [ackBuilt, ackPlan, lift, Std.bind_ok, hCast0]
      exact StackDifftest.usize_add_eq 20#usize 0#usize 20#usize rfl
    apply thenOk3 (a := ackBuilt) (b := clientEstab) (c := 1#u8) (by rw [ite_eq_right (by intro h; exact hNotAgain h)])
    rw [ite_eq_right (by decide : ¬ ((1#u8 : U8) != 1#u8) = true)]
    apply thenOk hLenBuilt
    have hRestore1 : alloc.vec.Vec.mk
        ((loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.set_opt 1#usize (some clientEstab)) =
        loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab := rfl
    rw [hRestore1]; congr 1; simp [hostPrep, host0]; exact ⟨hHost0Key.symm, hHost0Clk.symm⟩
  let hostAfter : AppVecTcpHost :=
    { host0 with
      rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientQuiet
      turn := 0#usize
      prepared := .Nothing
      built := ackBuilt }
  have hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory host0 0#u64 =
      ok (some { len := 20#usize, requested := loopbackAckIpSend, least := 0#usize }, hostPrep) := by
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose := loopback_choose_len_two_turn1_pick1 host0 hostPrep
      p2.synAckTx.serverAfter clientEstab hHost0Owed hHost0Def rfl hHost0Turn 20#usize hRow1Ack
    apply thenOk2 hChoose
    dsimp only [hostPrep, host0]
    apply thenOk (loopback_row_at p2.synAckTx.serverAfter clientEstab 1#usize)
    have hGet1 : ((loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some clientEstab := rfl
    rw [hGet1]
    apply thenOk (a := (clientEstab.incarnation.cold_mask &&& conn.COLD_TX)) rfl
    rw [hE.coldTxClear]
    apply thenOk2 (a := ackBuilt) (b := (0#u8, none)) (by rw [ite_eq_right (by decide)])
    rw [hE.ends]
    exact thenOk loopback_send_of_with_ack rfl
  have hEmit : ∀ (out : Slice U8), out.length = 20 →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = 20 ∧
        TcpSegmentRfc.tb out'.val =
          TcpProtoSpec.WireRoundTrip.encode
            (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
            (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 srvAck32) := by
    intro out hOutLen
    obtain ⟨out', hWr, hOut'Len, hEncBytes⟩ := hWrite out hOutLen
    refine ⟨out', ?_, hOut'Len, hEncBytes⟩
    refine TcpTop.emit_fixed vecTcpStorageLaws (fun _ _ => rfl) ?_ (.inl rfl)
    rw [TcpEffect.Tcp.write_chosen_eq]
    apply thenOk2 (loopback_step_clock_zero hostPrep hHost0Clk)
    dsimp only [hostPrep, host0]
    apply thenOk2 (loopback_row_mut p2.synAckTx.serverAfter clientEstab 1#usize)
    have hGet1 : ((loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some clientEstab := rfl
    rw [hGet1]
    have hStep1 :
        (do
          let (ok_, out1) ← output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out
          if ok_ = true then
            let i ← if (0#u64 : U64) > clientEstab.now then ok 0#u64 else ok clientEstab.now
            let conn1 ← output.Conn.sent bRef bMut eRef eMut { clientEstab with now := i } ackBuilt 0#u64
            ok (({ slice := (loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.set_opt 1#usize (some conn1) } : alloc.vec.Vec LoopbackTcpRow), out1)
          else
            ok (({ slice := (loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab).slice.set_opt 1#usize (some clientEstab) } : alloc.vec.Vec LoopbackTcpRow), out1)) =
        ok (loopbackTwoTcpRows p2.synAckTx.serverAfter clientQuiet, out') := by
      apply thenOk2 hWr
      rw [ite_eq_left rfl]
      apply thenOk (a := clientEstab.now) (by rw [ite_eq_right (by rw [hE.now]; decide)])
      have hRowEta : ({ clientEstab with now := clientEstab.now } : LoopbackTcpRow) = clientEstab := rfl
      rw [hRowEta]
      apply thenOk hSent
      rfl
    apply thenOk2 hStep1
    apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    apply thenOk (loopback_row_count p2.synAckTx.serverAfter clientQuiet)
    rw [ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)]
  have hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    have hQ0 : Tcp.offer vecTcpMemory hostAfter 0#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet hostAfter p2.synAckTx.serverAfter clientQuiet 0#usize rfl hHost0Clk
        (Or.inl rfl) (by simp [p2.synAckTx.afterWake]) (by simp [p2.synAckTx.afterTwAtFar])
        (by simp [p2.synAckTx.afterOwes])
    have hQ1 : Tcp.offer vecTcpMemory hostAfter 1#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet hostAfter p2.synAckTx.serverAfter clientQuiet 1#usize rfl hHost0Clk
        (Or.inr rfl) (by simp [hQuietF.timers]; unfold conn.Timers.NONE seq.FAR; decide)
        (by simp [hQuietF.twAtFar]) (by simp [hQuietF.owes])
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose := loopback_choose_len_two hostAfter hostAfter
      p2.synAckTx.serverAfter clientQuiet hHost0Owed hHost0Def rfl rfl hQ0 none hQ1
    exact thenOk2 hChoose rfl
  exact ⟨{
    srvAck32, clientQuiet, hostPrep, hostAfter, ackBuilt,
    srvAckWire := hSrvAckWire, srvAckVal := hSrvAckVal,
    prepareAck := hPrep, hostPrepEq := rfl, emitAck := hEmit, hostAfterEq := rfl,
    clientMask, clientFields := hQuietF, prepareQuiet := hPrepQuiet }⟩

/-- Result bundle for the third poll: bare-IP loopback SYN-ACK delivery into
client `row 1` (`SynSent -> Established`) followed by exact 40-byte IPv4+TCP
bare ACK egress into `bareIpLoopbackDevice`. -/
structure BareIpLoopbackPoll3AckOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) where
  clientEstab : LoopbackTcpRow
  clientAckMask : clientEstab.incarnation.cold_mask.val &&& 18 = 0
  srvEdge64 : U64
  adv : Bool
  srvEdgeVal : srvEdge64.val = p2.synAckTx.srvNext64.val + 8192
  ackTx : BareIpLoopbackAckTxOutcome p2 clientEstab srvEdge64 adv
  iface3 : ifaceOn! lm im
  ackFrame : Slice U8
  ss3 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll3 :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p2.iface2 loopbackZeroInstant ⟨[p2.synAckFrame], none⟩ p2.ss2 =
      ok (.SocketStateChanged, iface3, ⟨[ackFrame], none⟩, ss3)
  quiet3 : BareIpLoopbackStackQuiet iface3.stack
  iface3Now : iface3.now = loopbackZeroInstant
  iface3Changed : iface3.changed = false
  /-- Nothing went inside the host in this poll. -/
  iface3Turns : iface3.local_turns = 0#u8
  iface3ConfigGen : iface3.stack.config_gen = p2.iface2.stack.config_gen
  ss3ConfigGen : ss3.config_gen = iface3.stack.config_gen
  ss3TcpHost : ss3.tcp.host = ackTx.hostAfter
  ss3TcpInput : ss3.tcp.input = false
  ss3TcpTouched : ss3.tcp.touched = false
  ss3TcpCalled : ss3.tcp.called = false
  ss3TcpReported : ss3.tcp.reported = false
  ss3TcpPending : ss3.tcp.pending = false
  ss3TcpRoomGiven : ss3.tcp.room_given = false
  ss3TcpCount : ss3.tcp.count = 2#usize
  ss3NoUdp : NoUdpSocket ss3.udp
  ss3UdpSendErr : ss3.udp.udp.send_error = none
  ss3UdpDeferredAt : ss3.udp.udp.deferred_at = core.num.U64.MAX
  ss3TcpSet : ss3.tcp.set = opened.ssConnect.tcp.set
  ss3TcpEntries : ss3.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : ackFrame.length = 40
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes ackFrame.val)
  ipIhl : ipDatagram.header.ihl.toNat = 5
  ipTotalLen : ipDatagram.header.totalLength.toNat = 40
  ipTos : ipDatagram.header.tos.toNat = 0
  ipId : ipDatagram.header.identification.toNat = 0
  ipDf : ipDatagram.header.df = true
  ipMf : ipDatagram.header.mf = false
  ipFragOff : ipDatagram.header.fragmentOffset.toNat = 0
  ipTtl : ipDatagram.header.ttl.toNat = 64
  ipProto : ipDatagram.header.protocol.toNat = 6
  ipSrc : ipDatagram.header.src.toNat = bareIpLoopbackCidr.address.val
  ipDst : ipDatagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  ipOptions : ipDatagram.header.options = []
  ipPayloadAck :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 ackTx.srvAck32)

/-- The actual third poll on the bare-IP loopback server/client pair carrying
the SYN-ACK frame emitted by the second poll: delivers the SYN-ACK to client
`row 1` (`SynSent -> Established`), empties the receive queue, and emits the
exact 40-byte IPv4+TCP bare ACK frame. -/
theorem bare_ip_loopback_tcp_poll3_ack
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1) :
    Nonempty (BareIpLoopbackPoll3AckOutcome p2) := by
  have hDropLen : (p2.synAckFrame.val.drop 20).length = 32 := by
    rw [List.length_drop]; have hFL : p2.synAckFrame.val.length = 52 := p2.frameLen; omega
  have hDropLe : (p2.synAckFrame.val.drop 20).length ≤ Usize.max := by
    rw [hDropLen]; scalar_tac
  let synAckSlice : Slice U8 := Slice.from (p2.synAckFrame.val.drop 20) hDropLe
  have hSliceVal : synAckSlice.val = p2.synAckFrame.val.drop 20 := Slice.from_val _ _
  have hSliceLen : synAckSlice.length = 32 := by
    change synAckSlice.val.length = 32; rw [hSliceVal]; exact hDropLen
  have hSliceEnc : TcpSegmentRfc.tb synAckSlice.val =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynAckSpec serverPort clientPort p2.synAckTx.srvIss32 p2.synAckTx.cliAck32) := by
    rw [hSliceVal, ipv4_encodes_drop20_eq_payload p2.synAckFrame p2.ipDatagram p2.ipv4Encodes p2.ipIhl,
      p2.ipPayloadSynAck]
  obtain ⟨clientEstab, srvEdge64, adv, hSrvEdgeVal, hTakeMtu, hEstabFields, receiveMask⟩ :=
    bare_ip_loopback_tcp_syn_ack_rx_and_mask hPortsNe p2 synAckSlice hSliceLen hSliceEnc
  have clientAckMask : clientEstab.incarnation.cold_mask.val &&& 18 = 0 := by
    rw [receiveMask, (loopback_syn_tx_row_after_fields_and_mask opened p1.synTx).2, f.closedMask, show (0#u8 : U8).val = 0 from rfl, Nat.zero_and]
  let hostRx : AppVecTcpHost :=
    { p2.synAckTx.hostAfter with
      rows := loopbackTwoTcpRows p2.synAckTx.serverAfter clientEstab
      advice_owed := adv }
  have fine : p2.ss2.tcp.host.micros = 0#u64 := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostMicros
  have hMtu1500 : p2.ss2.tcp.host.device_mtu = 1500#u32 := by
    rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostDeviceMtu
  have hTakeAll : ∀ segBytes : Slice U8,
      segBytes.val = p2.synAckFrame.val.drop 20 →
      Tcp.take vecTcpMemory p2.ss2.tcp.host
        (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) segBytes
        .Taken 0#u8 0#u64 p2.ss2.tcp.host.device_mtu = ok (.Row 1#usize, hostRx) := by
    intro segBytes hVal
    have hEq : segBytes = synAckSlice := by apply Slice.ext; rw [hVal, hSliceVal]
    rw [hEq, hMtu1500, p2.ss2TcpHost]
    exact hTakeMtu
  have hPrePull := bare_ip_loopback_pull_phase_quiet p2.iface2 (tableClocked p2.ss2 0#u64) p2.quiet2
    (by rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostReportsOwed)
    p2.ss2UdpSendErr p2.ss2NoUdp
  have hRecv := bare_ip_loopback_receive_one_tcp_frame p2.iface2 { tableClocked p2.ss2 0#u64 with udp_quiet := true } p2.synAckFrame p2.ipDatagram
    (.Row 1#usize) hostRx p2.quiet2
    (by rw [p2.ss2TcpCount]; decide)
    (by rw [p2.frameLen]; decide) (by rw [p2.frameLen]; decide)
    p2.ipv4Encodes p2.ipIhl (by rw [p2.ipTotalLen, p2.frameLen])
    p2.ipTos p2.ipMf p2.ipFragOff p2.ipProto p2.ipSrc p2.ipDst
    (ack_frame_answers_at_once p2.ipv4Encodes p2.ipIhl (encoded_ack p2.ipPayloadSynAck) (by
      change p2.ss2.tcp.host.cookie_sent_at = none
      rw [p2.ss2TcpHost, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]
      exact opened.hostCookieSentAt)) hTakeAll
  let ssRx : AppVecSockets :=
    { p2.ss2 with
      tcp := { p2.ss2.tcp with host := hostRx, now := 0#u64, due_at := 0#u64, input := true, touched := true },
      arrived_changed := true }
  have hHostRxRep : ssRx.tcp.host.reports_owed = false := by
    change p2.synAckTx.hostAfter.reports_owed = false
    rw [p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostReportsOwed
  have hPull := bare_ip_loopback_pull_phase_quiet p2.iface2 { ssRx with udp_quiet := true } p2.quiet2
    hHostRxRep p2.ss2UdpSendErr p2.ss2NoUdp
  obtain ⟨ackTx⟩ := bare_ip_loopback_tcp_ack_tx p2 clientEstab srvEdge64 adv hSrvEdgeVal hEstabFields
  have hEgress := bare_ip_loopback_egress_one_tcp_frame p2.iface2
    { ssRx with udp_quiet := true } _ ackTx.hostPrep ackTx.hostAfter loopbackAckIpSend 20#usize 40#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackAckSpec serverPort clientPort p2.synAckTx.cliAck32 ackTx.srvAck32)) true p2.quiet2
    rfl rfl rfl (by unfold loopbackAckIpSend loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 20#usize 40#usize rfl) (by decide)
    ackTx.prepareAck ackTx.emitAck
    (by rw [ackTx.hostAfterEq, p2.synAckTx.hostAfterEq, p1.synTx.hostAfterEq]; exact opened.hostDeferredMask)
    (by rw [ackTx.hostAfterEq]; exact hHostRxRep) ackTx.prepareQuiet
    fun _ => ⟨_, finish_egress_poll_no_pending _ rfl p2.ss2TcpRoomGiven p2.ss2TcpPending p2.ss2NoUdp.leaving⟩
  obtain ⟨due, ip3, ackFrame, d3, hFin, hQuiet3, hFLen, hEnc3, hIhl3, hTot3, hTos3, hId3, hDf3,
      hMf3, hOff3, hTtl3, hPr3, hSrc3, hDst3, hOpts3, hPay3⟩ := hEgress
  let iface3 : ifaceOn! lm im :=
    { p2.iface2 with local_turns := 0#u8, stack := { p2.iface2.stack with ip := ip3, turn := .Second } }
  let ss3 : AppVecSockets :=
    { ssRx with
      udp_quiet := true
      arrived_changed := false
      tcp := { ssRx.tcp with
        host := ackTx.hostAfter, now := 0#u64, due_at := due, input := false,
        touched := false, called := false, reported := false } }
  have hPoll3 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p2.iface2 loopbackZeroInstant ⟨[p2.synAckFrame], none⟩ p2.ss2 =
      ok (.SocketStateChanged, iface3, ⟨[ackFrame], none⟩, ss3) := by
    have hAdv : iface.InterfaceOf.advance_time lm.mem im.mem p2.iface2 loopbackZeroInstant =
        ok (loopbackZeroInstant, p2.iface2) := by
      unfold iface.InterfaceOf.advance_time
      rw [p2.iface2Now]
      apply thenOk (a := 0#u64) rfl
      apply thenOk (a := 0#u64) rfl
      rw [ite_eq_left rfl]
    rw [poll_dispatch, p2.quiet2.medium]
    dsimp only
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      p2.iface2 p2.iface2 p2.iface2 loopbackZeroInstant loopbackZeroInstant ⟨[p2.synAckFrame], none⟩ p2.ss2
      hAdv (by simp [p2.iface2Changed])]
    rw [p2.quiet2.lastNow, clock_micros_zero p2.iface2Now, clockedSockets_fine _ fine,
      p2.ss2ConfigGen, ite_eq_right (by simp)]
    apply thenOk3 hPrePull
    apply thenOk4 hRecv
    apply thenOk3 hPull
    exact hFin
  exact ⟨{
    clientEstab, clientAckMask, srvEdge64, adv, srvEdgeVal := hSrvEdgeVal,
    ackTx, iface3, ackFrame, ss3, ipDatagram := d3,
    poll3 := hPoll3, quiet3 := hQuiet3,
    iface3Now := p2.iface2Now, iface3Changed := p2.iface2Changed, iface3Turns := rfl,
    iface3ConfigGen := rfl, ss3ConfigGen := p2.ss2ConfigGen,
    ss3TcpHost := rfl,
    ss3TcpInput := rfl, ss3TcpTouched := rfl, ss3TcpCalled := rfl, ss3TcpReported := rfl,
    ss3TcpPending := p2.ss2TcpPending, ss3TcpRoomGiven := p2.ss2TcpRoomGiven,
    ss3TcpCount := p2.ss2TcpCount, ss3NoUdp := p2.ss2NoUdp,
    ss3UdpSendErr := p2.ss2UdpSendErr, ss3UdpDeferredAt := p2.ss2UdpDeferredAt,
    ss3TcpSet := p2.ss2TcpSet,
    ss3TcpEntries := p2.ss2TcpEntries,
    frameLen := hFLen, ipv4Encodes := hEnc3, ipIhl := hIhl3, ipTotalLen := hTot3,
    ipTos := hTos3, ipId := hId3, ipDf := hDf3, ipMf := hMf3, ipFragOff := hOff3,
    ipTtl := hTtl3, ipProto := hPr3, ipSrc := hSrc3, ipDst := hDst3, ipOptions := hOpts3,
    ipPayloadAck := hPay3 }⟩

#print axioms BareIpLoopbackAckTxOutcome
#print axioms bare_ip_loopback_tcp_ack_tx
#print axioms BareIpLoopbackPoll3AckOutcome
#print axioms bare_ip_loopback_tcp_poll3_ack

end StackGlue.Poll
