import RfcFormTcpCalls.LastRules
import FictionetLayerTcp
import RfcFormTcpUniq
import StorageLaws
import TcpLayer.Effect.Congestion.New
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.IncarnationEmpty
import TcpLayer.Effect.Conn.ResetClosedInPlace
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Memory.Layout
import TcpLayer.Effect.Ring.Clear
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Tcp.Settle
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushReset
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Settle.Swap
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Top.Join.ResolutionHost.HostOpen

/-! # `Tcp::settle` keeps the TCP invariant and resolution waiters

`settle_step` and `settle_keeps`: settling a CLOSED row in place under
`RowsLawful` keeps `TcpTopInvPlus`, keeps
`self.clock` unchanged, preserves `OnTime` at every time `t ≥ s.clock.val`,
and records at most one `CallsEv.flushAbort` event when an owed abort reset
moves onto the host's ring. `settle_waiter_kept` and `settle_waiters_accounted`
show that `Tcp::settle` preserves IPv6 resolution waiters.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopStart

set_option autoImplicit false

namespace TcpLayerSettle

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : TcpLayerNoHangs.Scope}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `Conn::reset_closed_in_place` always succeeds on any row. -/
theorem reset_closed_in_place_total (row : conn.Conn Bf Rn) :
    ∃ row',
      conn.Conn.reset_closed_in_place
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row' := by
  have hiw : congestion.initial_window conn.DEFAULT_MSS_V4 = ok 2144#u64 := by
    rw [conn.DEFAULT_MSS_V4_eq]
    unfold congestion.initial_window
    rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
    rfl
  have hcg := TcpEffect.Congestion.new_of_iw hiw
  let rtoVal : U128 := UScalar.cast .U128 fictionet_core.rtt.TcpConfig.DEFAULT.initial_rto
  have hrtt : fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT =
      ok { estimate := none, rto := rtoVal, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new
    simp [lift, rtoVal]
  simp only [conn.Conn.reset_closed_in_place_eq, conn.Incarnation.EMPTY_eq, hcg, hrtt, bind_ok,
    TcpEffect.ring_clear_eq, TcpEffect.runs_clear_eq, TcpEffect.flight_clear_eq]
  exact ⟨_, rfl⟩

private theorem reset_closed_in_place_wait_v6 {row row' : conn.Conn Bf Rn}
    (hres : conn.Conn.reset_closed_in_place
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row') :
    row'.incarnation.wait_v6 = 0#u128 := by
  rw [conn.Conn.reset_closed_in_place_eq] at hres
  obtain ⟨inc, hinc, hres⟩ := bind_ok_inv hres
  obtain ⟨_, -, hres⟩ := bind_ok_inv hres
  obtain ⟨_, -, hres⟩ := bind_ok_inv hres
  obtain ⟨_, -, hres⟩ := bind_ok_inv hres
  obtain ⟨_, -, hres⟩ := bind_ok_inv hres
  obtain ⟨_, -, hres⟩ := bind_ok_inv hres
  obtain rfl := ok_inj hres
  rw [conn.Incarnation.EMPTY_eq] at hinc
  obtain ⟨_, -, hinc⟩ := bind_ok_inv hinc
  obtain ⟨_, -, hinc⟩ := bind_ok_inv hinc
  obtain rfl := ok_inj hinc
  rfl

/-- Resetting a clean CLOSED row in place via `row_mut` + `reset_closed_in_place`
keeps `TcpTopInvPlus` under `RowsLawful`. -/
theorem reset_in_place_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row row2 : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (p : Prepared)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hslot : SlotSome mem s at_ row)
    (clean : ClosedClean row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (hres : conn.Conn.reset_closed_in_place
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row2) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with rows := back (some row2), prepared := p } l h := by
  obtain ⟨_, -, ⟨hRows, -⟩, -, -⟩ := H.witness
  have hwf := hRows.slot_wf at_ row hslot
  have hrxShift := hRows.rx_shift_eq at_ row hslot
  have hlay : memory.layout config = ok (TcpEffect.layoutOf config) := TcpEffect.layout_eq config
  have hfits :
      ((bufLaw laws).view row.recv_buffer.storage).length = (TcpEffect.layoutOf config).receive_bytes.val ∧
      ((bufLaw laws).view row.recv_buffer.storage).length ≤ Usize.max / 2 ∧
      ((bufLaw laws).view row.send_buffer.storage).length = (TcpEffect.layoutOf config).send_bytes.val ∧
      ((bufLaw laws).view row.send_buffer.storage).length ≤ Usize.max / 2 ∧
      (TcpEffect.layoutOf config).early.val ≤ ((runsLaw laws).view row.early.rows).length ∧
      (TcpEffect.layoutOf config).runs.val ≤ ((runsLaw laws).view row.sacked.rows).length ∧
      tcpShiftFor ((bufLaw laws).view row.recv_buffer.storage).length =
        tcpShiftFor (TcpEffect.layoutOf config).receive_bytes.val :=
    ⟨hwf.recv_storage, hwf.recv_ring.1, hwf.send_storage, hwf.send_ring.1,
      hwf.early_rows, hwf.sacked_rows, hrxShift⟩
  have fresh : InitialRowFacts laws config row2 :=
    initialRowFacts_of_reset laws hlay hfits hres
  obtain ⟨count, rows⟩ := laws.rows.2.1 s.rows at_ row back hmut row2
  exact swap_keeps (back (some row2)) p H count
    (fun j x hx => by
      rw [rows j] at hx
      by_cases hj : j = at_
      · simp only [hj, ↓reduceIte] at hx
        obtain rfl := Option.some.inj (ok_inj hx)
        exact Or.inr fresh
      · simp only [hj, ↓reduceIte] at hx
        exact Or.inl hx)
    (fun j x hx => by
      by_cases hj : j = at_
      · subst hj
        obtain ⟨-, -, -, hrowAt⟩ := hslot
        rw [hrowAt] at hx
        obtain rfl := Option.some.inj (ok_inj hx)
        exact Or.inr clean
      · exact Or.inl (by rw [rows j]; simp only [hj, ↓reduceIte]; exact hx))

/-- Pure helper computing the `prepared` field cleared by `Tcp::settle`. -/
private def clearedPrepared (prep : Prepared) (at_ : Usize) : Prepared :=
  match prep with
  | .Row p => if p = at_ then .Nothing else prep
  | p => p

/-- What a settlement of the place `at_` of the host `s` that answered `did` puts in the log of calls,
whose latest time is `latest`: the reset its row still owed, if any. -/
inductive SettleAdds (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (latest : Nat) :
    Bool → List (CallsEv Msg) → Prop
  | stays : SettleAdds mem s at_ latest false []
  | clean {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (free : row.reset = .None) : SettleAdds mem s at_ latest true []
  | flush {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (owes : row.reset ≠ .None) :
      SettleAdds mem s at_ latest true [.flushAbort latest (slotRecordId at_ row)]

/-- Totality, `TcpTopInvPlus` preservation, exact clock frame, and arbitrary-`t`
`OnTime` preservation for `Tcp::settle` under `RowsLawful` alone. -/
theorem settle_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ settled s' es,
      Tcp.settle mem s at_ = ok (settled, s') ∧
      s'.clock = s.clock ∧
      (settled = false → s' = s) ∧
      SettleAdds mem s at_
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) settled es ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (∀ t, s.clock.val ≤ t →
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t) := by
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have unchanged :
      ∃ es,
        SettleAdds mem s at_ (r.latest l) false es ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu s (l ++ es) h ∧
        (∀ t, s.clock.val ≤ t → OnTime r l es t t) :=
    ⟨[], .stays, by rw [List.append_nil]; exact H,
      fun _ _ hrec => by rw [List.append_nil]; exact hrec⟩
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s.rows at_
  cases o0 with
  | none =>
    obtain ⟨es, hes, hH, hOT⟩ := unchanged
    refine ⟨false, s, es, ?_, rfl, fun _ => rfl, hes, hH, hOT⟩
    rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
  | some row =>
    have hslot : SlotSome mem s at_ row := by
      obtain ⟨_, -, ⟨hRows, -⟩, -, -⟩ := H.witness
      obtain ⟨n, hn, -⟩ := hRows.count_ok
      refine ⟨n, hn, ?_, hrow0⟩
      by_contra hge
      have hnone := laws.rows.2.2.1 s.rows n at_ hn (by omega)
      rw [hrow0] at hnone
      cases ok_inj hnone
    cases hst : row.incarnation.state with
    | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      obtain ⟨es, hes, hH, hOT⟩ := unchanged
      refine ⟨false, s, es, ?_, rfl, fun _ => rfl, hes, hH, hOT⟩
      rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
      dsimp only
      rw [hst]
      simp
    | Closed =>
      cases hpend : row.reports.pending with
      | true =>
        obtain ⟨es, hes, hH, hOT⟩ := unchanged
        refine ⟨false, s, es, ?_, rfl, fun _ => rfl, hes, hH, hOT⟩
        rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
        dsimp only
        rw [hst, hpend]
        simp
      | false =>
        cases hrst : row.reset with
        | None =>
          obtain ⟨row2, hres⟩ := reset_closed_in_place_total (mem := mem) row
          let p1 := clearedPrepared s.prepared at_
          let s' : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row2), prepared := p1 }
          have hrun : Tcp.settle mem s at_ = ok (true, s') := by
            rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
            dsimp only
            rw [hst, hpend, hrst]
            simp only [bind_ok, not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            cases hsPrep : s.prepared with
            | Nothing =>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                hmut0, hres, s', p1, clearedPrepared, hsPrep]
            | Reset =>
              simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                hmut0, hres, s', p1, clearedPrepared, hsPrep]
            | Row pr =>
              by_cases hpr : pr = at_
              · simp only [hpr, ↓reduceIte, bind_ok, uncurry_apply_pair,
                  hmut0, hres, s', p1, clearedPrepared, hsPrep]
              · simp only [hpr, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
                  hmut0, hres, s', p1, clearedPrepared, hsPrep]
          have hH' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h :=
            reset_in_place_keeps p1 H hslot ⟨hst, hrst, hpend⟩ hmut0 hres
          exact ⟨true, s', [], hrun, rfl, (fun hc => by cases hc), .clean hrow0 hrst,
            (by rw [List.append_nil]; exact hH'),
            (fun _ _ hrec => by rw [List.append_nil]; exact hrec)⟩
        | Owed ends sq tos hop tp tv te =>
          have hos := (owedLaw laws).as_ref s.owed
          by_cases hfull : s.owed_len >= Slice.len ((owedLaw laws).view s.owed)
          · obtain ⟨es, hes, hH, hOT⟩ := unchanged
            refine ⟨false, s, es, ?_, rfl, fun _ => rfl, hes, hH, hOT⟩
            rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
            dsimp only
            rw [hst, hpend, hrst]
            simp only [bind_ok, not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              hos, ite_eq_left hfull]
          · have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
              have : ¬ ((Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val) := hfull
              rw [Slice.len_val] at this
              omega
            have heff : s.clock.val = max s.clock.val (callTime 0#u64) := by
              simp [callTime]
            have hclock0 : r.clock l 0#u64 = r.latest l := by
              simp [Rfc.clock, callTime]
            obtain ⟨s_fl, hfl, hfl_clk, -, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
              TcpLayerTopRowsInvPlusHost.step_flush_row_reset_owed_plus 0#u64 s.clock at_ row
                ends sq tos hop tp tv te H heff hslot hst hrst hcap
            let row_fl : conn.Conn Bf Rn :=
              { row with incarnation.state := .Closed, owes := false, reset := .None }
            let ev_fl : CallsEv Msg := .flushAbort (r.latest l) (slotRecordId at_ row)
            have hRel_fl' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s_fl (l ++ [ev_fl]) h := by
              simpa only [ev_fl, ← hclock0] using hRel_fl
            have hOT_fl' : OnTime r l [ev_fl] (r.latest l) (r.latest l) := by
              simpa only [ev_fl, ← hclock0] using hOT_fl
            obtain ⟨o1, back1, hrow1, hmut1⟩ := laws.rows.1 s_fl.rows at_
            have ho1 : o1 = some row_fl := by
              have hEq := hrow1.symm.trans (hrow_fl at_)
              simp only [↓reduceIte] at hEq
              exact ok_inj hEq
            subst ho1
            obtain ⟨row2, hres⟩ := reset_closed_in_place_total (mem := mem) row_fl
            let p1 := clearedPrepared s_fl.prepared at_
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back1 (some row2), prepared := p1 }
            have hrun : Tcp.settle mem s at_ = ok (true, s') := by
              rw [TcpEffect.Tcp.settle_eq, hrow0, bind_ok]
              dsimp only
              rw [hst, hpend, hrst]
              simp only [bind_ok, not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                hos, ite_eq_right hfull]
              have hfl' : Tcp.flush_row_reset mem s at_ = ok s_fl := hfl
              rw [hfl', bind_ok]
              cases hsPrep : s_fl.prepared with
              | Nothing =>
                simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                  hmut1, hres, s', p1, clearedPrepared, hsPrep]
              | Reset =>
                simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                  hmut1, hres, s', p1, clearedPrepared, hsPrep]
              | Row pr =>
                by_cases hpr : pr = at_
                · simp only [hpr, ↓reduceIte, bind_ok, uncurry_apply_pair,
                    hmut1, hres, s', p1, clearedPrepared, hsPrep]
                · simp only [hpr, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
                    hmut1, hres, s', p1, clearedPrepared, hsPrep]
            have hH' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [ev_fl]) h :=
              reset_in_place_keeps p1 hRel_fl' hslot_fl ⟨rfl, rfl, hpend⟩ hmut1 hres
            have hclk' : s'.clock = s.clock := hfl_clk
            have hOT : ∀ t, s.clock.val ≤ t → OnTime r l [ev_fl] t t := by
              intro t ht hrec
              obtain ⟨cs', hR', ⟨hRows', -⟩, -, -⟩ := hH'.witness
              have hthl : toHostLog (l ++ [ev_fl]) = toHostLog l := by
                rw [toHostLog_append]; simp [toHostLog, ev_fl]
              have hRl : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0
                  tcpEndpointConfig (toHostLog l) cs' (tcpCookieTags cookieKey) := by
                rwa [hthl] at hR'
              have ht_h : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t :=
                fun e he ta hta => Nat.le_trans (H.clock_inv.host_time_le e he ta hta) ht
              have hrec_lat0 : r.Recoverable l (r.latest l) := by
                obtain ⟨suf, hown, htime, hfin⟩ := hrec
                exact ⟨suf, hown, fun e he te hte =>
                  Nat.le_trans (by rw [← H.clock_inv.clock_eq]; exact ht) (htime e he te hte), hfin⟩
              have hrec_lat : r.Recoverable (l ++ [ev_fl]) (r.latest (l ++ [ev_fl])) := by
                have hlat_eq : r.latest (l ++ [ev_fl]) = r.latest l := by
                  rw [← hH'.clock_inv.clock_eq, hclk', H.clock_inv.clock_eq]
                rw [hlat_eq]
                exact hOT_fl' hrec_lat0
              have hack_all : ∀ nm ∈ names (toHostLog (l ++ [ev_fl])), ∀ c ∈ cs' nm,
                  AckDeadlinesOkCalls (l ++ [ev_fl]) nm c.agreed c.proto := by
                intro nm hnm c hc
                have hnm' : nm ∈ names (toHostLog l) := by rwa [hthl] at hnm
                exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
                  (Uniq.ackDeadlinesOkCalls_of_recoverable hRl ht_h hrec hnm'
                    (hRows'.reopen_no_syn_data nm hnm)
                    (hRows'.listen_start_clean nm hnm)
                    hc
                    (hRows'.all_syns_ws nm hnm c hc))
              have hfin_closed : ∀ nm ∈ names (toHostLog (l ++ [ev_fl])), ∀ c ∈ cs' nm,
                  ¬ ActiveRowOwns deviceMtu mem laws s' (l ++ [ev_fl]) nm c →
                  FinishedAckOkCalls (l ++ [ev_fl]) nm c.agreed c.proto :=
                fun nm hnm c hc hna => ((hRows'.closed_inc_ended nm hnm c hc hna).2.2 hrec_lat).2
              have hno_missed : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs' (l ++ [ev_fl]) i row inc →
                  ∀ idx rx, inc.proto[idx]? = some (.received rx) →
                    needsAck inc.agreed (inc.proto.take idx) rx = true →
                    (∃ k tx, idx < k ∧ inc.proto[k]? = some (.sent tx) ∧
                      (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ [ev_fl]) (slotRecordId i row) rx) ∧
                      acksRx inc.agreed (inc.proto.take idx) rx tx = true) ∨
                    t < rx.t + ackDelayMs ∨ AckDeferredBelow (l ++ [ev_fl]) (slotRecordId i row) rx := by
                intro i row0 inc hact idx rx hi hna
                have hnm : slotRecordId i row0 ∈ names (toHostLog (l ++ [ev_fl])) := hact.2.2.2.in_names
                have hnm' : slotRecordId i row0 ∈ names (toHostLog l) := by rwa [hthl] at hnm
                have h0 := Uniq.unacked_needsAck_deadline_of_recoverable
                  hRl ht_h hrec hnm'
                  (hRows'.reopen_no_syn_data _ hnm)
                  (hRows'.listen_start_clean _ hnm)
                  hact.2.2.1 hact.2.2.2.not_ended
                  (hRows'.all_syns_ws _ hnm inc (List.mem_of_getLast? hact.2.2.1))
                  idx rx hi hna
                rcases h0 with ⟨k, tx, hik, hk, htime, hacks⟩ | hlt | hdb
                · exact Or.inl ⟨k, tx, hik, hk,
                    htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
                · exact Or.inr (Or.inl hlt)
                · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdb))
              exact TcpLayerTopRecoverable.recoverable_of_rel_at
                hH'.clock_inv hH'.host_queue hR' hRows' (by rw [hclk']; exact ht)
                hack_all hfin_closed hno_missed hH'.kept.allowed.2.2.2.2.1
                (lastRulesOk_append
                  (TcpLayerTopRecoverable.lastRulesOk_of_recoverable hrec)
                  (fun x hx => by
                    simp only [List.mem_singleton] at hx
                    subst hx
                    simp [ev_fl, CallsEv.sizeQuiet]))
            exact ⟨true, s', [ev_fl], hrun, hclk', (fun hc => by cases hc),
              .flush hrow0 (by rw [hrst]; exact nofun), hH', hOT⟩

/-- `Tcp::settle` preserves `TcpTopInvPlus`, `clock`, and arbitrary-`t` `OnTime`
for any succeeding call. -/
theorem settle_keeps {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {settled : Bool}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : Tcp.settle mem s at_ = ok (settled, s')) :
    s'.clock = s.clock ∧
    (settled = false → s' = s) ∧
    (∃ es,
      SettleAdds mem s at_
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) settled es ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
      (∀ t, s.clock.val ≤ t →
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es t t)) := by
  obtain ⟨b0, s0, es, hrun, hclk, hfalse, hes, hH, hOT⟩ := settle_step at_ H
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hrun.symm.trans run))
  exact ⟨hclk, hfalse, es, hes, hH, hOT⟩

/-- `Tcp::settle` preserves IPv6 resolution waiters: any row reset in place has
`wait_v6 = 0`. -/
theorem settle_waiter_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {settled : Bool}
    (run : Tcp.settle mem s at_ = ok (settled, s')) :
    TcpLayerTopJoin.WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o0, -, run⟩ := bind_ok_inv run
  cases o0 with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact .refl s
  | some row =>
    obtain ⟨b, -, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
      exact .refl s
    · obtain ⟨b1, -, run⟩ := bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
        obtain ⟨_, -, run⟩ := bind_ok_inv run
        obtain ⟨⟨o1, back⟩, hmut, run⟩ := bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact .of_vacant laws hmut rfl
        | some row1 =>
          obtain ⟨row2, hres, run⟩ := bind_ok_inv run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact .of_write laws hmut rfl (Or.inr (reset_closed_in_place_wait_v6 (mem := mem) hres))
      · obtain ⟨_, -, run⟩ := bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact .refl s
        · obtain ⟨s1, hfl, run⟩ := bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨_, -, run⟩ := bind_ok_inv run
          obtain ⟨⟨o1, back⟩, hmut, run⟩ := bind_ok_inv run
          have hfirst := TcpLayerTopJoin.waiter_flush_row_reset laws hfl
          cases o1 with
          | none =>
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
            exact hfirst.trans (.of_vacant laws hmut rfl)
          | some row1 =>
            obtain ⟨row2, hres, run⟩ := bind_ok_inv run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
            exact hfirst.trans
              (.of_write laws hmut rfl (Or.inr (reset_closed_in_place_wait_v6 (mem := mem) hres)))

private theorem reset_closed_in_place_kept {row row' : conn.Conn Bf Rn}
    (reset : conn.Conn.reset_closed_in_place mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row') {seat : TcpRowKept.Seat} :
    TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst seat row' row := by
  obtain ⟨_, _, mask, _, _, _, _, _, _, _, _, _, storage, _, _, _, _, runs, _⟩ := reset_closed_in_place_spec _ _ _ _ row row' reset
  have unmarked : ¬ TcpRowKept.Marked row' := fun marked => marked (by
    change row'.cold_mask.val &&& _ = 0; rw [mask]; exact Nat.zero_and _)
  rw [conn.Conn.reset_closed_in_place_eq] at reset
  obtain ⟨_, empty, reset⟩ := bind_ok_inv reset
  iterate 5 obtain ⟨_, -, reset⟩ := bind_ok_inv reset
  obtain rfl := ok_inj reset
  rw [conn.Incarnation.EMPTY_eq] at empty
  iterate 2 obtain ⟨_, -, empty⟩ := bind_ok_inv empty
  obtain rfl := ok_inj empty
  exact ⟨storage, fun marked => (unmarked marked).elim,
    fun _ => by constructor <;> simp [conn.EcnState.OFF, conn.Settings.DEFAULT, TcpRowKept.PlainReset], congrArg _ runs,
    .peerless (by simp [conn.NO_ENDS]) (by rintro (h | h) <;> cases h) (nomatch ·.1) nofun⟩

/-- `Tcp::settle` keeps the host: the row it resets is closed, and not put off. -/
theorem settle_kept (laws : TcpStorageLaws mem) {s₁ s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {settled : Bool} (run : Tcp.settle mem s at_ = ok (settled, s'))
    (kept : TcpLayerNoHangs.HostKept mem scope s₁ s) : TcpLayerNoHangs.HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.settle_eq] at run
  obtain ⟨o0, -, run⟩ := bind_ok_inv run
  cases o0 with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact kept
  | some row =>
    obtain ⟨b, -, run⟩ := bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
      exact kept
    · obtain ⟨b1, -, run⟩ := bind_ok_inv run
      split at run
      · obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
        obtain ⟨_, -, run⟩ := bind_ok_inv run
        obtain ⟨⟨o1, back⟩, write, run⟩ := bind_ok_inv run
        cases o1 with
        | none =>
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact kept.of_frame (.none laws write)
        | some row1 =>
          obtain ⟨row2, reset, run⟩ := bind_ok_inv run
          obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact kept.of_frame (.some laws write (reset_closed_in_place_kept reset))
      · obtain ⟨_, -, run⟩ := bind_ok_inv run
        dsimp only at run
        split at run
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
          exact kept
        · obtain ⟨s2, flush, run⟩ := bind_ok_inv run
          obtain ⟨⟨_, _⟩, -, run⟩ := bind_ok_inv run
          obtain ⟨_, -, run⟩ := bind_ok_inv run
          obtain ⟨⟨o1, back⟩, write, run⟩ := bind_ok_inv run
          have kept := TcpLayerNoHangs.flush_row_reset_kept laws flush kept
          cases o1 with
          | none =>
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
            exact kept.of_frame (.none laws write)
          | some row1 =>
            obtain ⟨row2, reset, run⟩ := bind_ok_inv run
            obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
            exact kept.of_frame (.some laws write (reset_closed_in_place_kept reset))

/-- `Tcp::settle` preserves `WaitersAccounted`. -/
theorem settle_waiters_accounted (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {settled : Bool} {waits : Nat → Option Nat}
    (accounted : TcpLayerTopJoin.WaitersAccounted (mem := mem) s waits)
    (run : Tcp.settle mem s at_ = ok (settled, s')) :
    TcpLayerTopJoin.WaitersAccounted (mem := mem) s' waits :=
  accounted.of_waiterKept (settle_waiter_kept laws run)

#print axioms reset_closed_in_place_total
#print axioms reset_in_place_keeps
#print axioms settle_step
#print axioms settle_keeps
#print axioms settle_waiter_kept
#print axioms settle_waiters_accounted

end TcpLayerSettle
