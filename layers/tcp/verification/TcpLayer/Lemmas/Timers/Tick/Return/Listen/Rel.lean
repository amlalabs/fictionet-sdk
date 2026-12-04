import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Close
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
/-! # Phase 4 (`TcpLayerTopTimersTickReturnListenRel`): the arrival tick of an R2 return to LISTEN

RFC 9293 section 3.10.7.4 and section 3.8.3: the arrival tick (`Tcp.tick_row_for_take`) of a
passively opened SYN-RECEIVED row whose SYN,ACK went unacknowledged until R2
(`ReturnListen`). `Conn::tick` takes the R1 marks and puts the row back in LISTEN
(`TcpLayerTopTimersTickReturnRun.tick_return_listen_run`); `tick_row_for_take` writes it back
and calls `settle_listen`, which keeps it when no other LISTEN row on the port overlaps its
bound and closes it otherwise.

`tick_return_listen_rel`: `TcpTopRel` holds of the host `tick_row_for_take` returns, the log
grown by the return's events (the R1 negative advice, the R1 report when fresh, the expiry, the
deletion `toListenTimeout`), all at the host clock and all the host's own; the slot holds the
LISTEN row (`closed = false`) or the CLOSED row (`closed = true`).

The unanswered-probe premise is `hsyn_pa`; the public row-output wrapper derives it from
the row invariant. SYN transmission chronology is derived by the RFC threshold proof.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept idleKept_fields)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickRto (clearLimitedTransmit)
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq r1Hit_of_r2Hit)
open TcpLayerTopTimersTickReturnListenStep (listenOf retEvs return_listen_keep_step SynRetryMatches)
open TcpLayerTopTimersTickReturnListenClose (closedOf return_listen_close_step)
open TcpLayerTopHandshakeSynRecvEndNextListen (listenRow)
open TcpLayerTopHandshakeSynRecvSettle (ListenConflict)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnListenRel

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The LISTEN row is cold for sending only where the row it came from was (`listen_again`
keeps the fields `coldTx` reads, and LISTEN and an empty reassembly queue add nothing). -/
theorem coldTx_listen {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldTx row1 = true) (hst : row1.state = .Listen)
    (e1 : row1.tos = row.tos) (e2 : row1.hop_limit = row.hop_limit) (e3 : row1.ecn = row.ecn)
    (e4 : row1.agreed = row.agreed) (e5 : row1.send_cold = row.send_cold)
    (e6 : row1.congestion = row.congestion)
    (e7 : row1.early.len.val ≤ row.early.len.val) (e8 : row1.settings.algorithm = row.settings.algorithm) :
    coldTx row = true := by
  unfold coldTx at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e8, hst] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, false_and, or_false,
    decide_eq_true_eq] at h ⊢
  have : 0 < row1.early.len.val → 0 < row.early.len.val := fun h0 => by omega
  tauto

/-- **The arrival tick of an R2 return to LISTEN.** -/
theorem tick_return_listen_rel_with_timing {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1) ∧
        es = retEvs at_ row now (r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
          OnTime (tcpHostForm config.receive_bytes key) l es now.val now.val := by
  obtain ⟨⟨hst, hwake, hno, hrt, hmax, hr2⟩, hnotw, hop⟩ := hdue
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hS.row_now_le
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises hS hft
  -- the run of `Conn::tick`
  have hbump : (if now > row.now then now else row.now).val ≤ now.val := by split <;> omega
  obtain ⟨rowI, rowR1, hk, hmark, hla⟩ := tick_return_listen_run _ _ _ _
    { row with now := if now > row.now then now else row.now } row1 now hbump
    ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
    ⟨⟨hst, hwake, hno, hrt, hmax, hr2⟩, hnotw, hop⟩ hrun
  obtain ⟨kao, kaf, ka, ut, it, wt, rfl⟩ := idleKept_eq hk
  set rowI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    incarnation.keep_alive_owed := kao, incarnation.keep_alive_from := kaf,
    incarnation.timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with idle := it, wake := wt },
    incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } with hrowI_def
  have hr1hit : R1Hit rowI now := r1Hit_of_r2Hit (row := row) hr2
  have hR1 := hmark.1 hr1hit
  subst hR1
  obtain ⟨rs, hla', hrs1, hrs2⟩ := TcpLayerTopHandshakeSynRecvClassifyAck.listen_again_row_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
  rw [hla] at hla'
  obtain rfl := ok_inj hla'
  set opened := clearLimitedTransmit rowI
  set cm : U8 := if rowI.retrans.r1_advised then opened.cold_mask else opened.cold_mask ||| conn.COLD_RX
    with hcm_def
  -- the LISTEN row's cold mask
  have before : ColdMaskSound rowI := hS.cold_mask_sound
  have sound := TcpLayerTopTimersTickCloseR2Row.coldMaskSound_clearLimitedTransmit rowI before
  have hcold : ColdMaskSound (listenOf rowI rs cm) :=
    TcpLayerTopTimersTickCloseR2Row.coldMaskSound_r2_cleared (row := opened) sound
      (~~~conn.COLD_DEFERRED)
      (by unfold conn.COLD_DEFERRED conn.COLD_TX; decide)
      (by unfold conn.COLD_DEFERRED conn.COLD_RX; decide) rfl
      (fun ht => coldTx_listen (row := opened) ht rfl rfl rfl rfl rfl rfl rfl (Nat.zero_le _) rfl)
      (fun ha hr => TcpLayerTopTimersTickCloseRow.coldRx_close_row (row := opened) hr rfl rfl
        (Nat.le_refl _) hrs1 (by rw [ha]; rfl) rfl rfl rfl rfl)
  have hk' : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI
      now := hk
  -- `tick_row_for_take` writes the LISTEN row back and calls `settle_listen`
  have hTR : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now (listenOf rowI rs cm) := by
    unfold TickRun
    dsimp only
    have hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true) := Or.inl hwake
    simp only [hc, ↓reduceIte]
    exact hrun
  rw [tick_row_for_take_spec mem s at_ now row _ back hmut hTR] at htick
  have hbtl : backToListen row.state (listenOf rowI rs cm).state = true := by
    rw [hst]; rfl
  simp only [hbtl, ↓reduceIte] at htick
  have hup0 := slotUpdate_raise (laws := laws) (row1 := listenOf rowI rs cm) hmut
  have hslot1 : SlotSome mem { s with rows := back (some (listenOf rowI rs cm)) } at_
      (listenOf rowI rs cm) := (slot_cases hup0 hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩)
  have hfacts : (listenOf rowI rs cm).generation = row.generation ∧
      (listenOf rowI rs cm).ends = row.ends ∧ (listenOf rowI rs cm).state = .Listen :=
    ⟨rfl, rfl, rfl⟩
  by_cases hconf : ListenConflict mem { s with rows := back (some (listenOf rowI rs cm)) } at_
    (listenOf rowI rs cm).ends.local_port (listenOf rowI rs cm).bound
  · -- another LISTEN row overlaps: `settle_listen` closes the row
    obtain ⟨rs2, row2, _, hcl, hrow2, _, htw2, hftw2, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (listenOf rowI rs cm)
    subst hrow2
    obtain ⟨back2, hmut2, hsettle⟩ := TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec
      laws _ at_ _ _ hslot1 hconf hcl
    rw [hsettle] at htick
    simp only [bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hconf0 : ListenConflict mem s at_ row.ends.local_port row.bound := by
      obtain ⟨j, r, hj, hs1, hl, hp, hov⟩ := hconf
      refine ⟨j, r, hj, ?_, hl, hp, hov⟩
      rcases (slot_cases hup0 hslot j r).1 hs1 with ⟨hj', _⟩ | ⟨_, hs0⟩
      · exact absurd hj' hj
      · exact hs0
    obtain ⟨hrel, hat, hown, post⟩ := TcpLayerTopTimersTickReturnListenClose.return_listen_close_step_with_timing (rs2 := rs2) hRel hR hRows hnb hdueBefore hnow hslot hmut hst hop
      hnotw hmax retry hr2 hno hk' ⟨hftw2, htw2⟩ hcold hconf0 hmut2 hrt hsyn_pa
    refine ⟨_, hrel, hat, hown, hfacts.1, hfacts.2.1, hfacts.2.2, closedOf (listenOf rowI rs cm) rs2,
      ?_, ⟨fun _ => rfl, fun _ => rfl⟩, fun h0 => (by cases h0), rfl, post⟩
    obtain ⟨hcnt2, hread2⟩ := laws.rows.2.1 _ at_ _ back2 hmut2 (closedOf (listenOf rowI rs cm) rs2)
    obtain ⟨n, hn, hlt, _⟩ := hslot
    refine ⟨n, ?_, hlt, ?_⟩
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.count
        (back2 (some (closedOf (listenOf rowI rs cm) rs2))) = ok n
      rw [hcnt2]; exact hup0.count.trans hn
    · change mem.fictionet_corelayerRowsSelf_RowsConnInst.row
        (back2 (some (closedOf (listenOf rowI rs cm) rs2))) at_ = _
      rw [hread2 at_]; simp
  · -- no LISTEN row overlaps: `settle_listen` keeps the row
    rw [TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws _ at_ _ hslot1 hconf]
      at htick
    simp only [bind_ok] at htick
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
    have hlisten : ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
        r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
        bounds_overlap row.bound r2.bound = ok false ∧ bounds_overlap r2.bound row.bound = ok false :=
      fun j r2 hj hs2 =>
        TcpLayerTopHandshakeSynRecvSettle.no_conflict_both _ at_ (listenOf rowI rs cm) hconf j r2 hj
          ((slot_cases hup0 hslot j r2).2 (Or.inr ⟨hj, hs2⟩))
    obtain ⟨⟨hrel, hat, hown, post⟩, timing⟩ :=
      TcpLayerTopTimersTickReturnListenStep.return_listen_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hop hnotw hmax retry
      hr2 hno hk' ⟨hrs1, hrs2⟩ hcold hlisten hrt hsyn_pa
    obtain ⟨postCs, postReads, postRows, postNb, postDue, sameOther⟩ := post
    exact ⟨_, hrel, hat, hown, hfacts.1, hfacts.2.1, hfacts.2.2, listenOf rowI rs cm,
      (slot_cases hup0 hslot at_ _).2 (Or.inl ⟨rfl, rfl⟩), ⟨fun h0 => (by cases h0),
        fun h0 => (by cases h0)⟩, fun _ => rfl, rfl, postCs, postReads, postRows, postNb, postDue, sameOther, timing⟩


theorem tick_return_listen_rel_with_reads {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1) ∧
        es = retEvs at_ row now (r1Fresh row) ∧
        ∃ cs',
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs' ∧
          RowsInv mem laws config key s' cs' (l ++ es) ∧
          NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) ∧
          ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  obtain ⟨es, relation, atNow, own, generation, ends, state, finalRow, slot, closedState,
    kept, suffix, postCs, postReads, postRows, postNb, postDue, sameOther, _⟩ :=
    tick_return_listen_rel_with_timing hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue retry htick hsyn_pa
  exact ⟨es, relation, atNow, own, generation, ends, state, finalRow, slot, closedState,
    kept, suffix, postCs, postReads, postRows, postNb, postDue, sameOther⟩

#print axioms tick_return_listen_rel_with_timing


theorem tick_return_listen_rel {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (hRel : TcpTopRel mem laws config key s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } now = ok row1)
    (hdue : ReturnListen row now)
    (retry : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs → RowsInv mem laws config key s cs l → SynRetryMatches (cs := cs) at_ row)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s'))
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ es, TcpTopRel mem laws config key s' (l ++ es) h ∧
      (tcpHostForm config.receive_bytes key).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key).Own e) ∧
      row1.generation = row.generation ∧ row1.ends = row.ends ∧ row1.state = .Listen ∧
      ∃ row', SlotSome mem s' at_ row' ∧ (closed = true ↔ row'.state = .Closed) ∧
        (closed = false → row' = row1)  := by
  obtain ⟨cs, hR, hRows, hnb, hdueBefore⟩ := hRel.witness
  obtain ⟨es, relation, atNow, own, generation, ends, state, finalRow, slot, closedState, kept, _, _⟩ :=
    tick_return_listen_rel_with_reads hRel hR hRows hnb hdueBefore hnow hslot hmut hrun hdue (retry cs hR hRows) htick hsyn_pa
  exact ⟨es, relation, atNow, own, generation, ends, state, finalRow, slot, closedState, kept⟩

#print axioms tick_return_listen_rel_with_reads

end

end TcpLayerTopTimersTickReturnListenRel
