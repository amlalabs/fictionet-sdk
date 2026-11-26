import TcpLayerTopHandshakeSynRecvCloseStep
import TcpLayerTopHandshakeSynRecvCloseBlocked
import TcpLayerTopHandshakeSynRecvEndNextListen
import TcpLayerTopHandshakeSynRecvEndNextArrive
import TcpLayerTopCloseSpec

/-! # A passive SYN-RECEIVED row's `toListen` arrival when another row listens: the `TcpTopRel` step

RFC 9293 §3.10.7.4 (second and fourth checks): a passive SYN-RECEIVED row
that takes a reset or an in-window SYN returns to LISTEN
(`arrive.Conn.listen_again`, the row `listenRow`). `Tcp.settle_listen` then
finds another slot holding a LISTEN row on the same local port whose bound
overlaps (`ListenConflict`) and closes the returned row in place
(`arrive.Conn.close_row`, `settle_listen_close_spec`). No report, no reply.

The host reading (`RfcFormTcpHost`, v2.2): the record's log ends with the
arrival and its `nextStart` is `.listen`; `ToListenOk` with no next log needs
`blocked`, which the conflicting LISTEN row gives
(`TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict`).

`arrive_toListen_close_step_rel` concludes `TcpTopRel`, `At` and `OnTime`
after the arrival's host event, as `arrive_toListen_listen_step_rel` does for
the return to LISTEN. The ended log's facts are
`TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1`'s three conclusions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvCloseDefs
open TcpLayerTopHandshakeSynRecvEndNextListen

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvClose

private theorem cold_mask_clear_deferred_bits (cm : U8) :
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (cm.val &&& conn.COLD_RX.val) := by
  have hand_val : ∀ a b : U8, (a.val &&& b.val) = (a.bv &&& b.bv).toNat := fun a b => by
    change a.bv.toNat &&& b.bv.toNat = (a.bv &&& b.bv).toNat
    rw [BitVec.toNat_and]
  refine ⟨?_, ?_, ?_⟩
  · rw [hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_DEFERRED.bv).toNat = 0
    rw [BitVec.and_assoc]
    have h0 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv = 0#8 := by
      simp only [conn.COLD_DEFERRED]; decide
    rw [h0, BitVec.and_zero]; rfl
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv).toNat = (cm.bv &&& conn.COLD_TX.bv).toNat
    rw [BitVec.and_assoc]
    have h1 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_TX]; decide
    rw [h1]
  · rw [hand_val, hand_val]
    change ((cm.bv &&& ~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv).toNat = (cm.bv &&& conn.COLD_RX.bv).toNat
    rw [BitVec.and_assoc]
    have h2 : ~~~conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      simp only [conn.COLD_DEFERRED, conn.COLD_RX]; decide
    rw [h2]

private theorem cold_mask_clear_deferred_iw_bits (cm : U8) :
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0 ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) =
      (cm.val &&& conn.COLD_TX.val) ∧
    ((cm &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) =
      (cm.val &&& conn.COLD_RX.val) := by
  have hn : (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) : U8).val = 243 := by
    unfold conn.COLD_DEFERRED conn.COLD_IW; decide
  have hd : conn.COLD_DEFERRED.val = 4 := by unfold conn.COLD_DEFERRED; decide
  have ht : conn.COLD_TX.val = 1 := by unfold conn.COLD_TX; decide
  have hr : conn.COLD_RX.val = 2 := by unfold conn.COLD_RX; decide
  rw [UScalar.val_and, hn, hd, ht, hr, Nat.and_assoc, Nat.and_assoc, Nat.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (243 : Nat) &&& 4 = 0 by decide, Nat.and_zero]
  · rw [show (243 : Nat) &&& 1 = 1 by decide]
  · rw [show (243 : Nat) &&& 2 = 2 by decide]

private theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨h1, _, _, _⟩ := h
  refine ⟨h1, by simp, fun hc => by simpa using hc, fun _ => ⟨by simp, by simp⟩⟩

/-- The row `close_row` makes of `listenRow row rs` (`TcpLayerTopCloseSpec.close_row_spec`). -/
def closedRow {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState) : conn.Conn Bf Rn :=
  { listenRow row rs with
    state := conn.State.Closed,
    owes := TcpLayerTopCloseSpec.resetOwes (listenRow row rs).reset,
    ack_owed := false,
    changed := true,
    cold_mask := (listenRow row rs).cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
    timers := conn.Timers.NONE,
    send := { (listenRow row rs).send with fin := conn.Fin.None },
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    keep_alive_owed := conn.KeepAlive.No,
    reopen := TcpLayerTopCloseSpec.reopenStateNoneVal }

/-- The closed row keeps the cold-mask summary bits its fields need. -/
theorem closedRow_cold {Bf Rn : Type} (row : conn.Conn Bf Rn) (rs : conn.ReopenState)
    (h : ColdMaskSound row) : ColdMaskSound (closedRow row rs) := by
  obtain ⟨_, htx1, hrx1⟩ := cold_mask_clear_deferred_iw_bits (row.cold_mask &&& ~~~conn.COLD_DEFERRED)
  obtain ⟨_, htx0, hrx0⟩ := cold_mask_clear_deferred_bits row.cold_mask
  refine ⟨fun ht => ?_, fun hr => ?_⟩
  · show (((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&&
      conn.COLD_TX.val) ≠ 0
    rw [htx1, htx0]
    apply h.1
    simp only [coldTx, closedRow, listenRow, Bool.or_eq_true, Bool.and_eq_true] at ht ⊢
    simp only [lt_self_iff_false, decide_false, Bool.false_eq_true, false_and, or_false] at ht
    tauto
  · show (((row.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&&
      conn.COLD_RX.val) ≠ 0
    rw [hrx1, hrx0]
    apply h.2
    simp only [coldRx, closedRow, listenRow, TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_eq_true,
      Bool.false_eq_true, false_or, or_false] at hr ⊢
    tauto

/-- A passive SYN-RECEIVED row's `toListen` arrival, when another slot holds a
LISTEN row on the same port with an overlapping bound: the row returns to
LISTEN and is closed in place, and the record's log ends with the arrival. -/
theorem arrive_toListen_close_step_rel {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} (rs : conn.ReopenState)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hop : row.opened = conn.Opened.Passive)
    (htw : row.reopen.from_tw = false)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    (hclk' : s'.clock.val = max now.val s.clock.val)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed) (hdm : s'.deferred_mask = s.deferred_mask)
    (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row2))
    (n' : U64) (hn' : n'.val ≤ s'.clock.val)
    -- `settle_listen`'s close branch: another row listens on an overlapping bound of the
    -- port, and the LISTEN row `listen_again` made is closed in place.
    (hconflict : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (hclose : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (listenRow { row with now := n' } rs) = ok row2) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev := endEv (slotRecordId at_ row) inc.pair x m
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  obtain ⟨hinc1_ok, hinc1_closed, hinc1_syns⟩ :=
    TcpLayerTopHandshakeSynRecvEndNextArrive.endNext_inc1 hR hRows hrel.clock_inv hslot hst
      (Or.inl hop) hcs_nm hm hact hxt hfits hretRoute hrecv
  have hne_cl : row.state ≠ .Closed := by rw [hst]; intro h0; cases h0
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row hslot hne_cl
  have hrow2 : row2 = closedRow { row with now := n' } rs := by
    have h2 := TcpLayerTopCloseSpec.close_row_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (listenRow { row with now := n' } rs)
    rw [hclose] at h2
    exact TcpLayerArrive.ok_inj h2
  subst hrow2
  have hf := hm.syn_recv_listen_carried hst hop htw
  dsimp only at hf
  obtain ⟨_, _, _, _, haw, _, _⟩ := hf
  have hwf := hRows.slot_wf at_ row hslot
  have H : CloseStep mem laws config key s s' cs l now at_ row (closedRow { row with now := n' } rs) init inc x m :=
    { slot := hslot, syn_recv := hst, passive := hop, not_tw := htw, cs_nm := hcs_nm, match0 := hm,
      act := hact, xt := hxt, fits := hfits, dispatch := hdispatch,
      blocked := TcpLayerTopHandshakeSynRecvCloseBlocked.blocked_of_conflict hR hRows hconflict haw,
      inc1_ok := hinc1_ok, inc1_closed := hinc1_closed, inc1_syns_ws := hinc1_syns,
      clk := hclk', owed := howed, owed_start := hstart, owed_len := hlen, key_eq := hkey,
      turn := hturn, reports_owed := hrep, advice_owed := hadv, deferred_mask := hdm,
      deferred_at := hda, count := hcnt, other := hother, at_row := hat,
      closed := rfl, generation := rfl, reset := rfl,
      owes := by
        show TcpLayerTopCloseSpec.resetOwes row.reset =
          (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true)
        rw [hlive_rst]; rfl,
      reports := rfl, retrans := rfl, timers := rfl, user_timeout_at := rfl, keep_alive_at := rfl,
      keep_alive_owed := rfl, rtt_config := rfl, user_timeout_ms := rfl, keep_alive_ms := rfl,
      idle := rfl, ack_delay_ms := rfl, challenge := rfl, tw_at_far := rfl,
      recv_edge := rfl, recv_next := rfl,
      rx_wf := ringWf_clear _ _ hwf.1,
      tx_wf := ringWf_clear _ _ hwf.2.1,
      rx_storage := rfl, tx_storage := rfl, early_rows := rfl, early_len := rfl, sacked_rows := rfl,
      sack := hwf.2.2.2.2.2.2.1,
      deferred_zero := (cold_mask_clear_deferred_iw_bits _).1,
      cold := closedRow_cold _ rs (by exact hRows.cold_mask_sound at_ row hslot),
      now_le := hn' }
  exact TcpLayerTopHandshakeSynRecvCloseStep.close_step_rel H hrel hR hRows hNB hDue hb

#print axioms arrive_toListen_close_step_rel

end TcpLayerTopHandshakeSynRecvClose
