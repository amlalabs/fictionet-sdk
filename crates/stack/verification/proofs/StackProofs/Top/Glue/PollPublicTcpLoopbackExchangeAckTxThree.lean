import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckIngressThree
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeAckTx
import StackProofs.Top.Glue.PollPublicTcpLoopbackWaitKept
import TcpLayer.Top.Calls.EmitFixed

/-! # Native pure ACK emission in the three-slot bare-IP fixture -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll


private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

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

structure BareIpLoopbackThreeAckTxOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1)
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
        rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow
        advice_owed := adv }
      0#u64 =
      ok (some { len := 20#usize, requested := loopbackAckIpSend, least := 0#usize }, hostPrep)
  hostPrepEq : hostPrep =
    { p2.synAckTx.hostAfter with
      rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow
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
      rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientQuiet f.closedRow
      advice_owed := adv
      reply_last := false
      turn := 2#usize
      prepared := .Nothing
      built := ackBuilt }
  clientMask : clientQuiet.incarnation.cold_mask = clientEstab.incarnation.cold_mask
  clientFields : LoopbackClientQuietEstabFields clientQuiet serverPort clientPort
    p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64
  prepareQuiet :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)

/-- Prepare and emit the native pure ACK from the reached three-row client.
The native cursor advances to the closed spare and the full quiet scan keeps
the first two live rows and original spare. -/
theorem bare_ip_loopback_three_tcp_ack_tx
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    (p2 : BareIpLoopbackThreePoll2Outcome p1)
    (clientEstab : LoopbackTcpRow) (srvEdge64 : U64) (adv : Bool)
    (spareWake : f.closedRow.incarnation.timers.wake = seq.FAR)
    (hSrvEdgeVal : srvEdge64.val = p2.synAckTx.srvNext64.val + 8192)
    (hE : LoopbackClientEstabFields clientEstab serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64 p2.synAckTx.srvIss64 p2.synAckTx.srvNext64 srvEdge64) :
    Nonempty (BareIpLoopbackThreeAckTxOutcome p2 clientEstab srvEdge64 adv) := by
  let host0 : AppVecTcpHost :=
    { p2.synAckTx.hostAfter with
      rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow
      advice_owed := adv }
  have hHost0Clk : p2.synAckTx.hostAfter.clock = 0#u64 := by
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.clock = 0#u64
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostClock
  have hHost0Owed : host0.owed_len = 0#usize := by
    change p2.synAckTx.hostAfter.owed_len = 0#usize
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.owed_len = 0#usize
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostOwedLen
  have hHost0Def : host0.deferred_mask = 0#u8 := by
    change p2.synAckTx.hostAfter.deferred_mask = 0#u8
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.deferred_mask = 0#u8
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostDeferredMask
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
    rw [p2.synAckTx.hostAfterEq]
    change p1.ss1.tcp.host.key = tcpKey
    rw [p1.ss1TcpHost, p1.synTx.hostAfterEq]; exact opened.hostKey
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
    rw [loopback_vec_row_mut _ 1#usize, Std.bind_ok, Std.uncurry_apply_pair]
    have hGet1 : ((loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.val :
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
        ((loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.set_opt 1#usize (some clientEstab)) =
        loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow := rfl
    rw [hRestore1]; congr 1; simp [hostPrep, host0]; exact ⟨hHost0Key.symm, hHost0Clk.symm⟩
  let hostAfter : AppVecTcpHost :=
    { host0 with
      rows := loopbackThreeTcpRows p2.synAckTx.serverAfter clientQuiet f.closedRow
      reply_last := false
      turn := 2#usize
      prepared := .Nothing
      built := ackBuilt }
  have hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory host0 0#u64 =
      ok (some { len := 20#usize, requested := loopbackAckIpSend, least := 0#usize }, hostPrep) := by
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose := loopback_three_choose_client_from_one host0 hostPrep p2.synAckTx.serverAfter
      clientEstab f.closedRow rfl hHost0Owed hHost0Def hHost0Turn 20#usize hRow1Ack
    apply thenOk2 hChoose
    dsimp only [hostPrep, host0]
    apply thenOk (loopback_vec_row (loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow) 1#usize)
    have hGet1 : ((loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.val :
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
    apply thenOk2 (loopback_vec_row_mut (loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow) 1#usize)
    have hGet1 : ((loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some clientEstab := rfl
    rw [hGet1]
    have hStep1 :
        (do
          let (ok_, out1) ← output.Conn.write bRef bMut eRef eMut clientEstab ackBuilt out
          if ok_ = true then
            let i ← if (0#u64 : U64) > clientEstab.now then ok 0#u64 else ok clientEstab.now
            let conn1 ← output.Conn.sent bRef bMut eRef eMut { clientEstab with now := i } ackBuilt 0#u64
            ok (({ slice := (loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.set_opt 1#usize (some conn1) } : alloc.vec.Vec LoopbackTcpRow), out1)
          else
            ok (({ slice := (loopbackThreeTcpRows p2.synAckTx.serverAfter clientEstab f.closedRow).slice.set_opt 1#usize (some clientEstab) } : alloc.vec.Vec LoopbackTcpRow), out1)) =
        ok (loopbackThreeTcpRows p2.synAckTx.serverAfter clientQuiet f.closedRow, out') := by
      apply thenOk2 hWr
      rw [ite_eq_left rfl]
      apply thenOk (a := clientEstab.now) (by rw [ite_eq_right (by rw [hE.now]; decide)])
      have hRowEta : ({ clientEstab with now := clientEstab.now } : LoopbackTcpRow) = clientEstab := rfl
      rw [hRowEta]
      apply thenOk hSent
      rfl
    apply thenOk2 hStep1
    apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
    apply thenOk (loopback_syn_table_count p2.synAckTx.serverAfter clientQuiet (some f.closedRow))
    change (if (2#usize : Usize) < 3#usize then _ else _) = _
    rw [ite_eq_left (by decide : (2#usize : Usize) < 3#usize)]
  have hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter) := by
    have hQ0 : Tcp.offer vecTcpMemory hostAfter 0#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter p2.synAckTx.serverAfter 0#usize rfl rfl hHost0Clk
        (by rw [p2.synAckTx.afterWake]; decide) p2.synAckTx.afterOwes
    have hQ1 : Tcp.offer vecTcpMemory hostAfter 1#usize 0#u64 = ok (none, hostAfter) :=
      loopback_tcp_row_prepare_quiet_at hostAfter clientQuiet 1#usize rfl rfl hHost0Clk
        (by simp [hQuietF.timers]; unfold conn.Timers.NONE seq.FAR; decide) hQuietF.owes
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose := loopback_three_choose_quiet_from_spare hostAfter p2.synAckTx.serverAfter clientQuiet
      f.closedRow rfl hHost0Owed hHost0Def rfl f.closedState f.closedOwes spareWake hQ0 hQ1
    exact thenOk2 hChoose rfl
  exact ⟨{
    srvAck32, clientQuiet, hostPrep, hostAfter, ackBuilt,
    srvAckWire := hSrvAckWire, srvAckVal := hSrvAckVal,
    prepareAck := hPrep, hostPrepEq := rfl, emitAck := hEmit, hostAfterEq := rfl,
    clientMask, clientFields := hQuietF, prepareQuiet := hPrepQuiet }⟩

#print axioms bare_ip_loopback_three_tcp_ack_tx

end StackGlue.Poll
