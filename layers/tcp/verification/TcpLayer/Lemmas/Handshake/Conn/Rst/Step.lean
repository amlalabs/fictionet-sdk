import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Host
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.ClockFrame
/-! # Phase 1 (`Handshake`): a bad ACK and its queued reset, as a `TcpTopRel` step

RFC 9293 §3.10.7.3 (SYN-SENT, first check) and §3.10.7.4 (SYN-RECEIVED, fifth
check): "If the segment acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it." `Tcp.take_general` answers such a segment
on the row in slot `at_` by queueing the reset on the host (`owe_with_ts`); the
row keeps every field but `owes`.

`connRst_step_rel`: for a SYN-SENT or SYN-RECEIVED row whose arrival `x` has
`x.d.action = .replyRst`, after `CallsEv.connRstOwe t nm inc.pair x m tx more`
with `tx = replyRstTx net x.seg t stamp hold` (`connRst_step_rel_rstTx`: either
form, `rstTx`), `TcpTopRel` holds, the event is
at the call's clock (`At`) and no deadline is missed (`OnTime`).

Taken from the caller: the facts of the Rust step (the host's owed ring after
`owe_with_ts`, the owed item matching the reset, the row `{ row with owes :=
ow }` in slot `at_`), the arrival's checks (`RecvOk`, the dispatch, the
reading of the `.below` record), the reset's send-side facts (`hold`, its
local address and IP fields), and the state-specific `RowMatchesInc` of the row
against the record's log with the arrival and the reset (`hmatch'`): SYN-SENT
and SYN-RECEIVED keep different row fields in step with the log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataRelOnTime TcpLayerTopDataGeneralProcEvs
open TcpLayerTopFrameHost TcpLayerTopHandshakeConnRstHost
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx rstTx)

set_option autoImplicit false
set_option linter.unusedVariables false

namespace TcpLayerTopHandshakeConnRstStep

/-- The record's last log after the bad ACK `x` and the reset `tx`. -/
def rstInc (inc : Inc Msg) (x : Rx) (m : RecvMore) (tx : Tx) (more : SendMore) : Inc Msg :=
  TcpLayerTopRecoverable.extendLast { inc with own := inc.own ++ [.entry (.received x m)] }
    (.entry (.sent tx more))

/-- The log with the unprocessed arrival and the reset meets the ACK deadlines
the log before it met. -/
theorem ackDeadlines_snoc_rst {l l' : List (CallsEv Msg)} {nm t : Nat} {a : Agreed}
    {P : List Event} {x : Rx} {tx : Tx}
    (hsub : ∀ e ∈ l, e ∈ l') (hne : x.d.action ≠ .process) (hxt : x.t ≤ t) (htx : tx.t ≤ t)
    (hd0 : AckDeadlinesOkCalls l nm a P)
    (hfr0 : ∀ idx r, P[idx]? = some (.received r) → needsAck a (P.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < P.length ∧ P[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (P.take idx) r tx = true) ∨
      AckDeferredBelow l nm r) :
    AckDeadlinesOkCalls l' nm a (P ++ [Event.received x, Event.sent tx]) ∧
    ∀ idx r, (P ++ [Event.received x, Event.sent tx])[idx]? = some (.received r) →
      needsAck a ((P ++ [Event.received x, Event.sent tx]).take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx', idx < k ∧ k < (P ++ [Event.received x, Event.sent tx]).length ∧
        (P ++ [Event.received x, Event.sent tx])[k]? = some (.sent tx') ∧
        tx'.t < r.t + ackDelayMs ∧ acksRx a ((P ++ [Event.received x, Event.sent tx]).take idx) r tx' = true) ∨
      AckDeferredBelow l' nm r := by
  -- A `received` entry of the longer log that needs an ACK is one of `P`.
  have hold : ∀ idx r, (P ++ [Event.received x, Event.sent tx])[idx]? = some (.received r) →
      needsAck a ((P ++ [Event.received x, Event.sent tx]).take idx) r = true →
      idx < P.length ∧ P[idx]? = some (.received r) ∧ needsAck a (P.take idx) r = true := by
    intro idx r hidx hneeds
    by_cases hlt : idx < P.length
    · rw [List.getElem?_append_left hlt] at hidx
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hneeds
      exact ⟨hlt, hidx, hneeds⟩
    · exfalso
      rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hidx
      have hlen : idx - P.length < 2 := by
        have := (List.getElem?_eq_some_iff.mp hidx).1; simpa using this
      have hk : idx - P.length = 0 ∨ idx - P.length = 1 := by omega
      rcases hk with hk | hk
      · rw [hk] at hidx
        simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
        subst hidx
        unfold needsAck at hneeds
        rw [TcpLayerTopDataArriveRfcCore.rx_taken_false_of_ne_process hne] at hneeds
        cases hneeds
      · rw [hk] at hidx; simp at hidx
  have hget : ∀ k, k < P.length → (P ++ [Event.received x, Event.sent tx])[k]? = P[k]? :=
    fun k hk => List.getElem?_append_left hk
  have htake : ∀ k, k ≤ P.length → (P ++ [Event.received x, Event.sent tx]).take k = P.take k :=
    fun k hk => List.take_append_of_le_length hk
  -- An entry of the longer log past `P` is at `t`.
  have hlate : ∀ j e, P.length ≤ j → (P ++ [Event.received x, Event.sent tx])[j]? = some e → e.time ≤ t := by
    intro j e hj he
    rw [List.getElem?_append_right hj] at he
    have hlen : j - P.length < 2 := by
      have := (List.getElem?_eq_some_iff.mp he).1; simpa using this
    have hk : j - P.length = 0 ∨ j - P.length = 1 := by omega
    rcases hk with hk | hk
    · rw [hk] at he; simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he; exact hxt
    · rw [hk] at he; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at he
      subst he; exact htx
  refine ⟨?_, ?_⟩
  · intro i j r hij hi hneeds ⟨e, he, hle⟩
    obtain ⟨hil, hi', hneeds'⟩ := hold i r hi hneeds
    by_cases hjl : j < P.length
    · rw [hget j hjl] at he
      rcases hd0 i j r hij hi' hneeds' ⟨e, he, hle⟩ with ⟨k, tx', hik, hkj, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx', hik, hkj, by rw [hget k (Nat.lt_trans hkj hjl)]; exact hk, htk,
          by rw [htake i (Nat.le_of_lt hil)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
    · have het := hlate j e (Nat.le_of_not_lt hjl) he
      rcases hfr0 i r hi' hneeds' (Nat.le_trans hle het) with ⟨k, tx', hik, hkl, hk, htk, hacks⟩ | hdb
      · left
        exact ⟨k, tx', hik, by omega, by rw [hget k hkl]; exact hk, htk,
          by rw [htake i (Nat.le_of_lt hil)]; exact hacks⟩
      · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)
  · intro idx r hidx hneeds hle_t
    obtain ⟨hil, hi', hneeds'⟩ := hold idx r hidx hneeds
    rcases hfr0 idx r hi' hneeds' hle_t with ⟨k, tx', hik, hkl, hk, htk, hacks⟩ | hdb
    · left
      exact ⟨k, tx', hik, by simp; omega, by rw [hget k hkl]; exact hk, htk,
        by rw [htake idx (Nat.le_of_lt hil)]; exact hacks⟩
    · exact Or.inr (TcpLayerTopDataKept.ackDeferredBelow_mono hsub hdb)


/-- A SYN-SENT or SYN-RECEIVED row's arrival answered by a queued reset
`rstTx` (either form of `RstFormOk`), as a `TcpTopRel` step. -/
theorem connRst_step_rel_rstTx_of_tcb {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent ∨ row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (tcb : phase inc.agreed inc.proto ≠ .start ∨ listens inc.log = false ∧ activeOpen inc.log = true)
    (hnet : network inc.pair = some net)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (htsStart : phase inc.agreed inc.proto = .start → x.seg.isInitialSyn = true →
      x.d.timestampOffer = tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = (tcpLocalConfigOf config.receive_bytes key).tsValue net x.seg.header.dstPort
        x.seg.header.srcPort ((tcpHostForm config.receive_bytes key).clock l now) ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0 (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval)) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (how : row.owes = true → ow = true)
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval))
        more])
      (slotRecordId at_ row) { row with now := n' }
      (rstInc inc x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold (tsval := tsval)) more)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t tx ev
  set nm := slotRecordId at_ row with hnm_def
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have hft : HasFourTuple row.state := by rcases hst with h0 | h0 <;> rw [h0] <;> trivial
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hxt' : x.t = t := hxt
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hs'_clk_t : s'.clock.val = t := by rw [hs'_clk, ht_val]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  -- The log facts `connRst_hostReads` reads.
  have hss := hmatch0.state_sync hft
  have hntw : timeWait inc.agreed inc.proto = false := by
    rw [hss.1]; rcases hst with h0 | h0 <;> rw [h0]
  have hnla : lastAck inc.agreed inc.proto = false := by
    rw [hss.2.2.1]; rcases hst with h0 | h0 <;> rw [h0]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := (span_of_room hwf0.send_room)
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto
        (hmatch0.unsent_syn_no_syns hft heq_im).1
      rw [hnone] at hiss_some; cases hiss_some
  have htime_L : ∀ e ∈ toHostLog l, ∀ te, e.time = some te → te ≤ t :=
    fun e he te hte => Nat.le_trans (hclk.host_time_le e he te hte) hnow_le_t
  obtain ⟨hR'0, -, -, hproto2⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx_of_tcb
    (stamp := stamp) (hold := hold) (more := more)
    hR hmatch0.in_names hcs_nm hnet htime_L hxt' hmatch0.not_ended hmatch0.not_awaiting_rst
    hmatch0.not_pending_abort hnla hntw hmatch0.no_abort_call hmatch0.no_pending_obl tcb hflt
    hmatch0.path_room
    (by cases net <;> simp [Network.version, LocalConfig.pathVersion, tcpLocalConfigOf, fixedHeaderLen]) rfl
    hchallenge hrecv hact htsStart hstamp htsval htsClock hnc hfits hretRoute hdispatch hhold hmore_loc hipf
  set inc2 := rstInc inc x m tx more with hinc2_def
  have hproto2' : inc2.proto = (inc.proto ++ [.received x]) ++ [.sent tx] := hproto2
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append, toHostLog_connRst]; exact hR'0
  -- The record's log after the step, read against the log before it.
  have hquiet_tx := TcpLayerTopHandshakeSynRecvRstObs.quietRst_rstTx net x.seg t stamp hold (tsval := tsval)
  obtain ⟨howed2, -, -, -, hsnd2⟩ := TcpLayerTopHandshakeSynRecvRstTrace.connRst_after_rstTx net inc.agreed
    inc.proto x t stamp hold _ rfl hmatch0.no_owed_rst hact hmatch0.not_ended (tsval := tsval)
  have hsnd1 := TcpLayerTopHandshakeSynSentDropSpec.sndState_snoc_np hne inc.agreed inc.proto
  have hsyns : crossingSyns inc2.proto = false →
      (∀ s1 ∈ ourSyns inc2.proto, ∀ s2 ∈ ourSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ peerSyns inc2.proto, ∀ s2 ∈ peerSyns inc2.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    rw [hproto2', TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet _ _ hquiet_tx,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent,
      TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne,
      TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
    exact hRows.all_syns_ws nm hmatch0.in_names inc hinc_mem
  have hlive : row.state ≠ .Closed := by
    rcases hst with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hmatch'' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm
      { row with now := n', owes := ow } inc2 :=
    rowMatchesInc_owes ow hmatch'
  have H : SlotStep mem laws s s' cs cs' l [ev] x.t at_ row { row with now := n', owes := ow }
      init inc inc2 :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other,
      generation_eq := rfl, cs_nm := hcs_nm, cs'_nm := ite_eq_left rfl,
      cs'_other := fun n hn => ite_eq_right hn,
      start_eq := rfl, pair_eq := rfl, carried_eq := rfl, agreed_eq := rfl,
      match0 := hmatch0, quiet := quietOf_connRst (show tx.t = x.t from hxt'.symm),
      clk_le := by rw [hs'_clk]; omega,
      reports_owed := fun h0 => by rw [hs'_rep]; exact h0 }
  -- `ClockInv`.
  have hev_time : ev.time = some t := rfl
  have hlat' : r.latest (l ++ [ev]) = t := latest_snoc_at hle_l hev_time
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key)
        now he0 hte)
      (fun te hte => by simp only [hev_time, Option.some.injEq] at hte; exact hte.symm)
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine hclk.frame [.log, .clock, .owed, .owedLen, .rows] ?_ ?_
    · clock_same
      case clockLe => rw [hs'_clk]; omega
    · clock_rest
      case clock_lt_far => rw [hs'_clk_t, ht_val]; exact hclk.call_max_lt_far now
      case owed_cap_pos => rw [hs'_cap]; exact hclk.owed_cap_pos
      case owed_cap_ok => rw [hs'_cap]; exact hclk.owed_cap_ok
      case owed_start_lt => rw [hs'_cap, hs'_start]; exact hclk.owed_start_lt
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs'_clk_t, hlat']
      case host_time_le =>
        intro e0 he0 ta hta
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · rw [time_of_quiet H.quiet e0 he0 ta hta, hxt', hs'_clk_t]
      case owed_len_le => rw [hs'_cap, hs'_len]; omega
      case row_now_le =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hn'
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      case row_ecn_hold_clock =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0
          exact (hclk.row_ecn_hold_clock at_ row hslot).of_frame rfl id rfl (by rw [hs'_clk]; omega)
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      case row_fresh_isn =>
        intro i r0 hs0
        rcases slot_after H i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0
          exact (hclk.row_fresh_isn at_ row hslot).of_frame id rfl rfl rfl rfl rfl (by rw [hs'_clk]; omega)
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega)
  -- `HostQueueInv`.
  obtain ⟨ost, host, host_len, host_get, host_nd, host_ab1, host_ab2⟩ := hq_inv.owed_match
  have howed' := owedState_snoc_connRst host t nm inc.pair x m tx more
  have hprs_l' := pendingReports_snoc_connRst l t nm inc.pair x m tx more
  have hq' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    refine ⟨⟨_, howed', by simp [host_len, hs'_len], ?_, host_nd, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · intro k hk
      rw [hs'_cap, hs'_start]
      by_cases hlt : k < s.owed_len.val
      · obtain ⟨it, ent, h1, h2, h3⟩ := host_get k hlt
        refine ⟨it, ent, ?_, ?_, h3⟩
        · rw [hs'_old k hlt]; exact h1
        · rw [List.getElem?_append_left (by omega)]; exact h2
      · have hkeq : k = s.owed_len.val := by omega
        subst hkeq
        refine ⟨item, _, hs'_new, ?_, hitem⟩
        rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi, hrid, hrst, hom⟩ := host_ab1 nm0 entry hmem
      rcases slot_before H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0; exact ⟨at_, _, ends0, seq0, tos0, hop0, p0, v0, e0, slot_at H, hrid, hrst, hom⟩
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi hrst
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact host_ab2 at_ row ends0 seq0 tos0 hop0 p0 v0 e0 hslot hrst
      · exact host_ab2 i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, hne0, hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot hne0 hdef0)
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact hq_inv.deferred_tw_live at_ row hslot hne0 hdef0
      · exact hq_inv.deferred_tw_live i r0 hsi0 hne0 hdef0
    · intro _; rw [hs'_len]; omega
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) at_ row hslot
      · exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) i r0 hsi0
    · intro hao i r0 hsi
      rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) at_ row hslot
      · exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) i r0 hsi0
    · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases slot_before H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0; exact ⟨at_, _, slot_at H, hrid, hrp⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases slot_after H i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0; exact ⟨at_, row, hslot, hrid, hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
  -- The row invariants.
  have hRows' := TcpLayerTopFrameHostRows.rowsInv_after H hR hRows hR' hclk'
    (TcpLayerTopFrameHostRows.changedRows_now_owes H hRows hlive hn hmatch'' hsyns)
    (changedPairs_of_same H hRows rfl rfl rfl)
  have hNB' := TcpLayerTopFrameHostDue.notBefore_after H hRows hNB
    (TcpLayerTopFrameHostDue.changedNotBefore_now H hNB hn
      (fun htw => by rcases hst with h0 | h0 <;> rw [h0] at htw <;> cases htw))
  have hDue' := TcpLayerTopFrameHostDue.due_after H hRows hDue
    (TcpLayerTopFrameHostDue.changedDue_now_owes H hDue how
      (by rw [hproto2']; exact howed2) (by rw [hproto2']; exact hsnd2.trans hsnd1)
      (TcpLayerTopFrameHostDue.noNewAck_snoc_unprocessed (x := x) (tx := tx) rfl
        (by rw [hproto2']; simp) hne))
  -- `Allowed` and `Kept`.
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro e member ti prot equal
    rw [List.mem_singleton] at member
    subst e
    change CallsEv.connRstOwe _ _ _ _ _ _ _ = CallsEv.unmatchedIcmp ti prot at equal
    cases equal
  have hall_exact : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost', host', -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost', host'⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_snoc_connRst hrel.kept b t nm inc.pair x m tx more hb hall_exact
  -- `At` and `OnTime`.
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, ev, Option.some.injEq] at hte
    exact hte.symm
  have hsub_old : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub_old hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      rcases active_after H hRows i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨hne_i, hact0⟩
      · subst i; subst r0; subst inc0
        right
        have hproto_le : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem
            ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := TcpLayerTopDataAlign.ackDeadlines_and_fresh_of_recoverable hrec hR
          hmatch0.in_names hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
          (hRows.listen_start_clean nm hmatch0.in_names) hproto_le
        have hp2 : inc2.proto = inc.proto ++ [Event.received x, Event.sent tx] := by rw [hproto2']; simp
        show AckDeadlinesOkCalls (l ++ [ev]) nm inc2.agreed inc2.proto ∧ _
        rw [hp2]
        exact ackDeadlines_snoc_rst (tx := tx) hsub_old hne (le_of_eq hxt') (le_refl t) hd0 hfr0
      · left
        exact ⟨H.cs'_other _ (other_id_ne i r0 hne_i), hact0.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (names_after H nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [H.cs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, { row with now := n', owes := ow }, slot_at H, hlive, rfl, hmatch''⟩ hno
        · rw [H.cs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.call (by intro _ _ _ equal; simp [ev] at equal)
  have noWireClose_nrc : NoRttClearLog (toHostLog [ev]) :=
    NoRttClearLog.call (by intro _ _ _ equal; simp [ev] at equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) :=
    NoActiveOpen.call (by intro _ _ _ _ _ _ equal; simp [ev] at equal)
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose, hrel.no_rtt_cleared.appendCalls noWireClose_nrc,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩

/-- The queued reset step after the connection leaves the start phase. -/
theorem connRst_step_rel_rstTx {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed} {tsval : UInt32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent ∨ row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hnet : network inc.pair = some net)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (hstamp : x.seg.header.flags.ack = false → ∀ e, stamp = some e → e ∈ x.seg.tsValues.map (·.1))
    (htsval : stamp.isSome = true →
      tsval = (tcpLocalConfigOf config.receive_bytes key).tsValue net x.seg.header.dstPort
        x.seg.header.srcPort ((tcpHostForm config.receive_bytes key).clock l now) ∨
        (tsval = 0 ∧ tsOkNow inc.agreed inc.proto = false))
    (htsClock : stamp.isSome = true → tsval ≠ 0 →
      TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0 (bytesSent inc.proto) mslMs)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval)) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (how : row.owes = true → ow = true)
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold (tsval := tsval))
        more])
      (slotRecordId at_ row) { row with now := n' }
      (rstInc inc x m (rstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold (tsval := tsval)) more)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := rstTx net x.seg t stamp hold (tsval := tsval)
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  connRst_step_rel_rstTx_of_tcb (s' := s') (now := now) (b := b) (ow := ow)
    (net := net) (x := x) (m := m) (stamp := stamp) (hold := hold) (more := more)
    (item := item) (tsval := tsval) hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 (Or.inl hph)
    hnet hact (fun hp _ => absurd hp hph) hstamp htsval htsClock hnc hxt hb hfits hretRoute hdispatch hchallenge hrecv hhold
    hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt hs'_old hs'_new hitem hs'_key hs'_turn
    hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at how hmatch'

#print axioms connRst_step_rel_rstTx_of_tcb

/-- A SYN-SENT or SYN-RECEIVED row's bad ACK and its queued reset, as a
`TcpTopRel` step. -/
theorem connRst_step_rel_of_tcb {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent ∨ row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (tcb : phase inc.agreed inc.proto ≠ .start ∨ listens inc.log = false ∧ activeOpen inc.log = true)
    (hnet : network inc.pair = some net)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hoff : stamp.isSome = true → tsOkNow inc.agreed inc.proto = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (how : row.owes = true → ow = true)
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold)
        more])
      (slotRecordId at_ row) { row with now := n' }
      (rstInc inc x m (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold) more)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := replyRstTx net x.seg t stamp hold
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  rw [← TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg
    ((tcpHostForm config.receive_bytes key).clock l now) stamp hold hack] at hitem hmatch'
  have step := connRst_step_rel_rstTx_of_tcb hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 tcb hnet hact
    (fun _ hs => by simp [Segment.isInitialSyn, hack] at hs)
    (fun h => by rw [hack] at h; cases h)
    (fun present => .inr ⟨rfl, hoff present⟩) (fun _ h => (h rfl).elim) hnc hxt hb hfits hretRoute hdispatch hchallenge hrecv hhold hmore_loc hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at how hmatch'
  simpa only [TcpLayerTopHandshakeSynRecvRstRfc.rstTx_of_ack net x.seg (hack := hack)] using step

/-- The queued reset step for a bad ACK after the connection leaves start. -/
theorem connRst_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {ow : Bool}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network}
    {x : Rx} {m : RecvMore} {stamp : Option UInt32} {hold : UInt32 → Bool} {more : SendMore}
    {item : Owed}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynSent ∨ row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (hnet : network inc.pair = some net)
    -- The arrival:
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hoff : stamp.isSome = true → tsOkNow inc.agreed inc.proto = false)
    (hnc : crossingSynAck inc.proto x = false)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- The reset:
    (hhold : ∀ y, hold y = true → ∃ q, receiveState inc.agreed (inc.proto ++ [.received x]) = some q ∧
      y ∈ q.queued ∧ q.fin ≠ some y)
    (hmore_loc : more.localAddress = inc.pair.localSocket.address)
    (hipf : more.ttl = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) ∧
      match userRoute (entries inc.log ++ [.received x m]) with
      | some r => more.sourceRoute = some r
      | none =>
        openedPassively (entries inc.log ++ [.received x m]) = true →
          returnRoutes (entries inc.log ++ [.received x m]) ≠ [] →
          ∃ r ∈ returnRoutes (entries inc.log ++ [.received x m]), more.sourceRoute = some r)
    -- The host after `owe_with_ts`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_cap : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (hs'_len : s'.owed_len.val = s.owed_len.val + 1)
    (hs'_lt : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (hs'_old : ∀ k, k < s.owed_len.val →
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % ((owedLaw laws).view s.owed).length]?)
    (hs'_new : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (hitem : OwedItemMatches item (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold) more))
    (hs'_key : s'.key = s.key) (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed) (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask) (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (n' : U64) (hn : row.now.val ≤ n'.val) (hn' : n'.val ≤ s'.clock.val)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := n', owes := ow }))
    (how : row.owes = true → ow = true)
    -- The state-specific match of the row against its log after the arrival and the reset:
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ [.connRstOwe ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
        inc.pair x m (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now) stamp hold)
        more])
      (slotRecordId at_ row) { row with now := n' }
      (rstInc inc x m (replyRstTx net x.seg ((tcpHostForm config.receive_bytes key).clock l now)
        stamp hold) more)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let tx := replyRstTx net x.seg t stamp hold
    let ev : CallsEv Msg := .connRstOwe t (slotRecordId at_ row) inc.pair x m tx more
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t :=
  connRst_step_rel_of_tcb (s' := s') (now := now) (b := b) (ow := ow)
    (net := net) (x := x) (m := m) (stamp := stamp) (hold := hold) (more := more)
    (item := item) hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 (Or.inl hph)
    hnet hact hack hoff hnc hxt hb hfits hretRoute hdispatch hchallenge hrecv hhold hmore_loc
    hipf hs'_clk hs'_start hs'_cap hs'_len hs'_lt hs'_old hs'_new hitem hs'_key hs'_turn hs'_rep
    hs'_adv hs'_dm hs'_da hs'_cnt hs'_other n' hn hn' hs'_at how hmatch'

#print axioms connRst_step_rel_of_tcb
#print axioms connRst_step_rel

end TcpLayerTopHandshakeConnRstStep
