import TcpLayer.Lemmas.Close.Abort.Steps
import RfcFormTcpCalls.PathAndReceive
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Timers.Tick.Reads.QuietTags
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.EndpointSnocClosedAfterAbort
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseAbort: call_abort when the abort sends nothing -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem call_abort_no_sends
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (r r1 : conn.Conn Bf Rn) (now1 : U64) (t_rows : Rw) (b : Bool)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r))
    (owned : TcpEffect.ownsName r nm.generation)
    (hne_cl : r.state ≠ conn.State.Closed)
    (hnow1 : now1.val = max s.clock.val (callTime now))
    (htw_due : ¬ TcpLayerTopCloseSpec.isTimeWaitDue r now1 = true)
    (hset : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t_rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t_rows j =
        if j = nm.row then ok (some r1) else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hb : b = (r1.reports.pending || s.reports_owed))
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data) =
      ok ((.Taken, []), { s with clock := now1, rows := t_rows, reports_owed := b }))
    (hgen1 : r1.generation = r.generation)
    (hst1 : r1.state = .Closed)
    (htim1 : r1.timers = conn.Timers.NONE)
    (hrep_eq : r1.reports = r.reports)
    (hr1_rst : r1.reset = conn.Reset.None)
    (hr1_now : r1.now.val ≤ now1.val)
    (hr1_retrans : r1.retrans = { r.retrans with first_handoff := .None })
    (hr1_next_rtt : r1.next_rtt_config = r.next_rtt_config)
    (hr1_rx_shift : r1.recv_buffer.storage = r.recv_buffer.storage)
    (hr1_recv_edge : r1.recv.edge = r.recv.edge ∧ r1.recv.next = r.recv.next)
    (hr1_fin : r1.send.fin = conn.Fin.None) (hr1_iss : r1.send.iss = r.send.iss)
    (hr1_reopen_tw : r1.tw_at_far = false)
    (hr1_ut : r1.user_timeout_at = seq.FAR)
    (hr1_ka : r1.keep_alive_at = seq.FAR)
    (hr1_idle : r1.keep_alive_owed = conn.KeepAlive.No)
    (hr1_rtt : r1.rtt_config = r.rtt_config)
    (hcm_r1 : ColdMaskSound r1)
    (hwf_r1 : ∀ cs' l', SlotWf laws config deviceMtu cs' l' nm.row r1)
    (hr1_end : r1.recv_buffer.len = 0#usize ∧ r1.recv.fin = false ∧
      r1.incarnation.ended = r.incarnation.ended)
    (habS : ¬ TcpLayerTopCloseSpec.AbortSends r.state) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Abort nm, data)
      (TcpLayerTopRowsInvPlus.abortSteps mem s nm data) := by
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by unfold slotRecordId; rw [owned.1]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  have hinc_ex : ∃ inc, (cs nmId).getLast? = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nmId r inc := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      obtain ⟨_, inc, hlast, hrmi, _⟩ := hwfI.listener hst
      exact ⟨inc, hlast, hrmi⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
      obtain ⟨inc, hlast, hrmi, _⟩ := (hwfI.connected hft).matched
      exact ⟨inc, hlast, hrmi⟩
  obtain ⟨inc, hlast, hm⟩ := hinc_ex
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  have hle : s.clock.val ≤ now1.val := by omega
  have hb_eq : b = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have ht_eq : t = now1.val := by
    show max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    have hname := tcpNameId_inj hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
  set e1 : Ev Msg := .entry (.user t .abort)
  set e2 : Ev Msg := .entry (.wire (.closed t .abort))
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2)]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened (hm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hm.live_sync (by simp [HasFourTuple, hst])).1
  -- Step 1: `.user t .abort`
  obtain ⟨htr1, hno1⟩ := endpoint_snoc_abort_user (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
    htr_inc hm.no_pending_obl htr_le hlive_inc
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .abort] :=
    entries_extendLast_entry inc (.user t .abort)
  have hinc1_proto : inc1.proto = inc.proto := by
    show proj (entries inc1.log) = proj (entries inc.log)
    rw [hinc1_ent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact_flag htr1⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) (tcpCookieTags cookieKey) :=
    TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.user t .abort) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun h => by rw [show inc1.toConn.proto = inc.proto from hinc1_proto, hm.not_ended] at h; cases h)
      (stateOf_same_proto_tcbs pre inc e1 _ hinc1_proto hm.not_ended
        (fun _ _ _ _ h => by dsimp [e1] at h; cases h) (fun _ _ h => by dsimp [e1] at h; cases h))
      hrows.handOffs_complete (fun u same => by cases same)
      (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc1_proto]; rfl))
      (TcpLayerTopRecoverable.incOk_snoc_no_receive hreads hm.in_names hcs_eq x1
        (by intro rr more; simp [x1, e1, entries]) hrows.handOffs_complete hinc1_ok) hre1
  -- Step 2: `.wire (.closed t .abort)`
  have hnla_ok : ¬ (lastAck inc.agreed inc.proto = true ∧ ourFinAcked inc.agreed inc.proto = true) := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      have hof := ourFinSeq_none_of_listen hm htr_inc hst
      rintro ⟨_, hofa⟩; unfold ourFinAcked at hofa; simp [hof] at hofa
    | LastAck =>
      obtain ⟨_, _, _, hofa⟩ := hm.state_sync (by simp [HasFourTuple, hst])
      simp [hst] at hofa
      rintro ⟨_, h2⟩; rw [hofa] at h2; cases h2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | TimeWait =>
      obtain ⟨_, _, hla, _⟩ := hm.state_sync (by simp [HasFourTuple, hst])
      simp [hst] at hla
      rintro ⟨h1, _⟩; rw [hla] at h1; cases h1
  have hntw_ok : ¬ (timeWait inc.agreed inc.proto = true ∧ twAnchor inc.agreed inc.proto + 2 * mslMs ≤ t) := by
    rintro ⟨htw_t, hle_tw⟩
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      have hof := ourFinSeq_none_of_listen hm htr_inc hst
      unfold timeWait ourFinAcked at htw_t; simp [hof] at htw_t
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      have h0 := (hm.state_sync (by simp [HasFourTuple, hst])).1
      simp [hst] at h0; rw [h0] at htw_t; cases htw_t
    | TimeWait =>
      obtain ⟨htw_min, htw_far⟩ := hnb.time_wait_exact nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩ hst
      have hnot_due : ¬ (r.state = conn.State.TimeWait ∧
          ((r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val) ∨
           (now1 = seq.FAR ∧ r.tw_at_far = true))) := by
        intro hcond
        exact htw_due ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff r now1).mpr hcond)
      have hnow_le_far : now1.val ≤ seq.FAR.val := by
        have hb := now1.hBounds
        have hf : seq.FAR.val = 18446744073709551615 := by simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
        change now1.val < 2 ^ 64 at hb; omega
      by_cases hlt_far : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
      · have h1 : r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val := by
          generalize seq.FAR.val = F at htw_min hnow_le_far hlt_far ⊢; omega
        exact hnot_due ⟨hst, Or.inl h1⟩
      · have heq_far : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val := by
          generalize seq.FAR.val = F at hnow_le_far hlt_far ⊢; omega
        have hnow_far : now1 = seq.FAR := UScalar.eq_of_val_eq (by
          generalize seq.FAR.val = F at hnow_le_far heq_far ⊢; omega)
        have htw_f : r.tw_at_far = true := by rw [htw_far, heq_far]; exact decide_eq_true rfl
        exact hnot_due ⟨hst, Or.inr ⟨hnow_far, htw_f⟩⟩
  have hno_rst_ab := abortMayRst_false_of_not_abortSends hm hne_cl habS
  have htr1_le : ∀ x ∈ entries inc.log ++ [Entry.user t .abort], x.time ≤ t := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h0 | rfl
    · exact htr_le x h0
    · exact Nat.le_refl _
  have hvalid2 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      (proj (entries inc.log ++ [Entry.user t .abort]) ++ [.closed t .abort]) := by
    rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
    apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      inc.proto t .abort htr_inc.2.2.2.2.1
      (fun e he => by
        obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
        have := htr_le en hen
        cases en with
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | _ => simp [Entry.event?] at hpr)
      hm.not_ended hm.not_awaiting_rst
      (fun _ => rfl)
      (fun hl ho => absurd ⟨hl, ho⟩ hnla_ok)
      (fun htw hle_tw => absurd ⟨htw, hle_tw⟩ hntw_ok)
      (fun hmay => by rw [hno_rst_ab] at hmay; cases hmay)
  have htr1ctx : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.user t .abort]) inc.start.isReopened
      (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId inc1)
      (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId inc1)
      (inc1.own.any Ev.isRebuilt) := by
    have reading := hR1.1 nmId (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
    obtain ⟨net1, hn1, _, trace⟩ := reading.incOk inc1 (by simp [TcpLayerTopRecoverable.csSnoc, inc1])
    have eq := Option.some.inj (hnet.symm.trans hn1)
    subst net1
    rw [hinc1_ent] at trace
    exact trace
  obtain ⟨htr2, hno2⟩ := endpoint_snoc_closed_after_abort (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
    tcpEndpointConfig inc.agreed (entries inc.log ++ [Entry.user t .abort]) inc.start.isReopened t
    (entries inc.log).length htr1ctx (by exact_flag hno1) htr1_le hvalid2
    (by simp) (by simp)
    (fun i ti ie hi hat => by
      have hilt : i < (entries inc.log ++ [Entry.user t .abort]).length :=
        (List.getElem?_eq_some_iff.mp hat).1
      simp only [List.length_append, List.length_singleton] at hilt; omega)
  set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
  set cs' := TcpLayerTopRecoverable.csSnoc
    (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
  have hinc2_ent : entries inc2.log = (entries inc.log ++ [.user t .abort]) ++ [.wire (.closed t .abort)] := by
    rw [entries_extendLast_entry, hinc1_ent]
  have hinc2_proto : inc2.proto = inc.proto ++ [.closed t .abort] := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ [.closed t .abort]
    rw [hinc2_ent, proj_snoc_closed, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
  have hend2 : ended inc2.proto = true := by rw [hinc2_proto]; exact ended_snoc_closed _ t .abort
  have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hinc2_eq : TcpLayerTopTimersTickReads.extendMany inc [e1, e2] = inc2 := by
    show ({ inc with own := inc.own ++ [e1, e2] } : Inc Msg) =
      { inc with own := (inc.own ++ [e1]) ++ [e2] }
    rw [List.append_assoc]
    rfl
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId inc1)
      (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId inc1) :=
    ⟨net, hnet, hev2, by rw [hinc2_ent]; exact_flag htr2⟩
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) hhost_le1 rfl
      (fun _ _ h => by dsimp [e2] at h; cases h)
      (fun _ h => by dsimp [e2] at h; cases h)
      (by rw [hinc2_proto, hinc1_proto, sndState_snoc_closed]) hinc2_ok
  have complete1 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
    (nm := nmId) (x := x1) hrows.handOffs_complete (fun u same => by cases same)
  have named1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
    rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
  have records1 : TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1] := by
    simp [TcpLayerTopRecoverable.csSnoc, inc1]
  have hR2_raw := TcpLayerTopRecoverable.hostReads_snoc hR1
    (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
    (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) x2 hhost_le1 rfl
    (tagOk_none inc1.pair (.wire (.closed t .abort)) rfl rfl rfl)
    rfl rfl (fun _ _ => trivial)
    (fun _ => nextStart_of_closed inc1 t .abort (by decide))
    (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
    complete1 (fun u same => by cases same)
    (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc2_proto, hinc1_proto, sndState_snoc_closed]; rfl))
    (TcpLayerTopRecoverable.incOk_snoc_no_receive hR1 named1 records1 x2
      (by intro rr more; simp [x2, e2, entries]) complete1 hinc2_ok) hre2
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
    rwa [hhost_eq, show toHostLog l ++ [x1, x2].map (HostEv.conn nmId) =
      (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] by simp]
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hnd_es : NonDecreasing (l ++ es) := by
    have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
      have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
        (by simpa using hc.non_decreasing) rfl
        (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
        (fun _ h => by cases h)
      simpa using this
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) := by
      have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .host (.conn nmId x2)) (t := t) (by simpa using h1) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
          · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    simpa [es, List.append_assoc] using h2
  have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es)
      (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) := by
    obtain ⟨⟨-, -, -, -, hicmp_k, -, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR2⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp_k (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) =
          ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId .taken] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
      rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
    · have hdowns : downs (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, x2]
      rw [hdowns, hmade]; exact hd
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = t := by
    have hlat_es : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest es = t := by
      change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest ([.host (.conn nmId x1)] ++ [.host (.conn nmId x2)]) = t
      rw [TcpLayerTopCloseLog.latest_append, latest_single, latest_single]
      change max t t = t; omega
    rw [TcpLayerTopCloseLog.latest_append, hlat_es]; exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
    rw [← ht_eq, hhost_eq]
    intro e he ta hta; rw [List.mem_append] at he
    rcases he with h0 | h1
    · exact hhost_le e h0 ta hta
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
      · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns inc2.proto = ourSyns inc.proto := by rw [hinc2_proto, ourSyns_snoc_closed]
        have hrxs2 : rxs inc2.proto = rxs inc.proto := by
          rw [hinc2_proto]; simp [rxs, List.filterMap_append, Event.rx?]
        have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
          unfold crossingSyns; rw [hos, hrxs2]
        rw [hcr] at hnc; rw [hos]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hst1 hst'
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hc.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
      case count => rw [show s'.rows = t_rows from rfl, hset.1]
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [← ht_eq]; exact hc.call_lt_far now
      case non_decreasing => exact hnd_es
      case clock_eq => rw [hlat', ht_eq]
      case host_time_le => exact hhost_le'
      case row_now_le =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · exact hr1_now
        · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
      case row_ecn_hold_clock =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hst1
        · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle
      case row_fresh_isn =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hst1
        · exact (hc.row_fresh_isn j r' previous).clock_mono hle
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_rst] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_tw_live := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · deferred_tw (hq.deferred_tw_live j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 j r' hsl => by
      rw [show s'.reports_owed = b from rfl, hb_eq] at hb0
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hq.reports_owed_sound hb0 nm.row r hslI
      · exact hq.reports_owed_sound hb0 j r' hsl0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_retrans]; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs, hprs', hpnd,
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · unfold rowPendingReports; rw [hrep_eq]; exact hp1 nm.row r hslI
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [hp2]
        constructor
        · rintro ⟨j, rj, hslj, hidj, hrj⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
              by unfold rowPendingReports; rw [hrep_eq]; exact hrj⟩
          · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid',
              by unfold rowPendingReports at hr'; rw [hrep_eq] at hr'; exact hr'⟩
          · exact ⟨j, r', hsl0, hid', hr'⟩⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc2.toConn = .fresh := by
          have hp : inc2.toConn.proto = inc.proto ++ [.closed t .abort] := hinc2_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog es →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro n x u member
    change HostEv.conn n x ∈ [HostEv.conn nmId x1, HostEv.conn nmId x2] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq <;> obtain rfl := (HostEv.conn.inj eq).2 <;>
      simp [x1, x2, e1, e2]
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases selected : n = nmId
    · subst n
      rw [hcs'_nm, hcs_eq, ← hinc2_eq]
      apply TcpLayerTopTimersTickReads.current_key_extendMany
      have length := congrArg List.length (hreads.1 nmId hm.in_names).ownEvents
      rw [hcs_eq] at length
      have size : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using length
      rw [← size]
      exact TcpLayerTopRecoverable.subLog_take_length_le nmId (toHostLog l) i
    · rw [hcs'_ne n selected]
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog (l ++ es)) :=
    (toHostLog_append l es).symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete ordinary
  have recipient : ∀ j rr c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j rr c →
      rr.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId j rr) c = true := by
    intro j rr c active reopen
    obtain ⟨different, old⟩ := hactBack j rr c active
    have same := hcs'_ne (slotRecordId j rr) (hne_nmId j rr different)
    rw [toHostLog_append, hostHandedOff_append_same same
      (fun i donor close t _ got closes _ =>
        TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete ordinary i donor close t got closes)
      (fun i n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n))
      (fun i _ n _ => congrArg (·.listening)
        (TcpLayerTopRecoverable.stateOf_congr (awaitsAt n ((toHostLog l).take i)) (currentFrame i n)))
      c (same.symm ▸ List.mem_of_getLast? old.2.2.1)]
    exact hrows.handoff_recipient j rr c old reopen
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ es) := by
    apply TcpLayerTopRecoverable.handoffIsnFloor_append hrows.handoff_isn_floor
      hrows.handOffs_complete (toHostLog_append l es) ordinary currentFrame
    intro j rr c active k _ chosen
    obtain ⟨different, old⟩ := hactBack j rr c active
    rw [hcs'_ne _ (hne_nmId j rr different)] at chosen
    exact ⟨j, rr, c, old, rfl, rfl, id, chosen⟩
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := (hrows.keep (complete := complete) (recipient := recipient) (floor := floor)
      (paws := hrows.paws_used.last (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm
        (fun n ne _ => hcs'_ne n ne) rfl)
      (sends := hrows.sends_covered.quiet (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm
        (fun n ne _ => hcs'_ne n ne) rfl hinc2_proto)
      (firsts := hrows.first_values.sends (names_back_of_conns hhost_eq hm.in_names) hcs_eq hcs'_nm
        (fun n ne _ => hcs'_ne n ne) rfl hinc2_proto) (names_back_of_conns hhost_eq hm.in_names)
                                                                {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
    rows := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact
          { cold_mask_sound := by
                exact hcm_r1
            live_no_reset := fun hst => by
                exact absurd hst1 hst
            live_no_close_report := fun hst => by
                exact absurd hst1 hst
            est_fin_none := fun established => by
                rw [hst1] at established; cases established
            est_recv_fin := fun established => by
                rw [hst1] at established; cases established
            closed_fin_none := fun _ => hr1_fin
            iss_lt := by rw [hr1_iss]; exact hrows.iss_lt nm.row r hslI
            rx_shift_eq := by
                rw [hr1_rx_shift]; exact hrows.rx_shift_eq nm.row r hslI
            retrans_limits_wf := by
                rw [hr1_retrans]; exact hrows.retrans_limits_wf nm.row r hslI
            next_rtt_default := by
                rw [hr1_next_rtt]; exact hrows.next_rtt_default nm.row r hslI
            syn_una_iss_sync := fun hft' => by
                rw [hst1] at hft'; exact False.elim hft'
            ts_offset_sync := fun hft' => by
                rw [hst1] at hft'; exact False.elim hft'
            receive_shift_sync := fun hft' => by
                rw [hst1] at hft'; exact False.elim hft'
            pre_sync_clean := by
                refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                rw [hr1_recv_edge.1, hr1_recv_edge.2]
                cases hst_r : r.state with
                | Closed => exact absurd hst_r hne_cl
                | Listen => exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst_r).2.2.2
                | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  exact (hwfI.connected (by simp [HasFourTuple, hst_r])).window_limit
            send_max_le_buf := fun hft => by
                rw [hst1] at hft; exact False.elim hft }
      · exact hrows.rows j r' hsl0
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1 cs' (l ++ es)
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      by_cases hself : n = nmId ∧ c = inc2
      · obtain ⟨rfl, rfl⟩ := hself
        refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend2 hnet
          (by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .abort)
          (by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .abort)
          (by rw [hinc2_ent]; exact (by exact_flag hno2)) (fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (hreop' nmId hn) (hls' nmId hn)
            (hall_syns' nmId hn inc2 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend2)
      · have hc0 : c ∈ cs n := by
          by_cases hnn : n = nmId
          · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · rw [hcs_eq]; exact List.mem_append_left _ hpre
            · exact absurd ⟨rfl, rfl⟩ hself
          · rwa [hcs'_ne n hnn] at hc'
        have hnot0 : ¬ ActiveRowOwns deviceMtu mem laws s l n c := by
          rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
              rw [hrmij.not_ended] at he; cases he
            · exact hself ⟨rfl, rfl⟩
          · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
              rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
        obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
        exact ⟨hend0, hpack, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (hreop' n hn) (hls' n hn)
            (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hf1; cases hf1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hf2; cases hf2
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    reopen_saved_sync := fun j r' c hact hftw => by
      obtain ⟨hji, ha0⟩ := hactBack j r' c hact
      exact hrows.reopen_saved_sync j r' c ha0 hftw })
  have hnbdue : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], hr1_reopen_tw⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_ut] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact closed_idle_deadlines_exact hst1 htim1 hr1_ka hr1_ut hr1_idle
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_rtt]; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1]; exact timers_none_wake_eq
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho =>
          owedHeld_mono (hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho) hle
        active_open_syn_due := fun j r' c hact hst hni =>
          (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
        text_kept := fun j r' c hact =>
          hdue.text_kept j r' c (hactBack j r' c hact).2
        resend_kept := fun j r' c hact =>
          (hdue.resend_kept j r' c (hactBack j r' c hact).2).mono hle
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with h | ⟨a, b0, hd⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
          · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
          refine ⟨h1, ?_⟩
          rcases hdisj with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (h.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h0 | h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
          · exact Or.inr (Or.inr h0)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with h0 | h0 | hrt_zwp | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (h0.clock_mono (by show s.clock.val ≤ now1.val; omega))))
          · rcases h2 h with h0 | h0 | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        window_waits := fun j r' c hact =>
          hdue.window_waits j r' c (hactBack j r' c hact).2
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_rst] at hrst'; exact absurd rfl hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
          exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR2, hrows', hnbdue.1, hnbdue.2⟩
        only_logged := by
          rw [hhost_eq]
          apply hrel.only_logged.append
          apply OnlyLogged.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal; rfl)
        opened := by
          rw [hhost_eq]
          apply hrel.opened.append
          refine NoOpenOrTimer.taggedList ?_
          intro tag member _ _ _ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
    intro hrec
    obtain ⟨hcnt1, hrowsI⟩ := hset
    exact TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hcnt1
      (fun j hj => (hrowsI j).trans (ite_eq_right hj)) hslI
      ((hrowsI nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
      (fun _ => by
        rw [show slotRecordId nm.row r1 = nmId from
          TcpLayerTopCloseRowEnd.recordId_same hgen1, hcs'_nm]
        exact RowEnd.of_dropped (by unfold gaveUp; rw [hinc2_ent]; simp [Entry.discards]) hr1_end.1 hr1_end.2.1
          (hr1_end.2.2.trans hm.release_orphaned.2)
          (TcpLayerTopTimersTickCloseEnd.nextStart_closed hinc2_proto (by decide) (by decide))
          ((begun_of_match hm hne_cl).append (hinc2_ent.trans (List.append_assoc _ _ _))))
  refine ⟨(.Taken, []), s', es, by
    rw [TcpLayerTopRowsInvPlus.abortSteps_silent hrow owned hne_cl habS]
    simp only [TcpLayerTopRowsInvPlus.onRecord, hnm_eq]
    rfl, hcall, hrel', ?_, ?_, cs', hR2, hrows', hnbdue.1, hnbdue.2, hrecs⟩
  · intro e he t0 ht0
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (cases ht0; rfl)
  · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR2 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
      (Or.inr ⟨[.closed t .abort], hinc2_proto,
        (fun e he rx h => by rw [List.mem_singleton] at he; subst he; cases h),
        (fun e he => by rw [List.mem_singleton] at he; subst he; rfl),
        List.cons_ne_nil _ _, hend2⟩)
        (by simp [es])
        (sized_of_quiet (by simp [es, CallsEv.sizeQuiet]))

end main

end TcpLayerTopCloseAbort
