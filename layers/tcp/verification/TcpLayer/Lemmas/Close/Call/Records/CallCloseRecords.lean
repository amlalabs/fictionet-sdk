import TcpProtoSpec.Progress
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Call.Lists
import TcpLayer.Lemmas.Close.Call.Observers
import TcpLayer.Lemmas.Close.Call.Sync.CallCloseSync
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Close.User.Rfc2.EndpointCloseEarlySteps
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Close.Call.Records.CallCloseRecords.Subcase2a
import TcpLayer.Lemmas.Close.Call.Records.CallCloseRecords.Subcase2b

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopCloseCall: call_close with the records, in every state -/

/-- **Phase 3, Field 2 (`call_close`)**: complete `HostQ.Close` proof in every
state (stale, `Closed`, refusals, `Listen`, `SynSent` empty/non-empty,
`SynReceived`, `Established` with `arm_idle`, `CloseWait`), over all valid
configs, arenas, memory, and keys. -/
theorem call_close_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Close nm, data)
      (TcpLayerTopRowsInvPlus.closeSteps mem s nm data) := by
  by_cases hlive : ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) ∧
      TcpEffect.namesLiveRow nm r
  · obtain ⟨r, hrow, hne_cl, howner⟩ := hlive
    have hgen := howner.1
    -- Unpack `TcpTopRel`
    have hc := hrel.clock_inv
    have hq := hrel.host_queue
    have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
    have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by
      unfold slotRecordId; rw [hgen]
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
    -- Run `step_clock` + `host_close` + `Conn::close`
    obtain ⟨now1, hsc, hnow1, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
    have hle : s.clock.val ≤ now1.val := by omega
    obtain ⟨ans, t_rows, b, hcl_host, o, hrow', -, -, hmat⟩ :=
      TcpLayerTopCloseSpec.host_close_spec mem laws.rows { s with clock := now1 } now1 nm
    have hcall := api_close s now nm data hsc hcl_host
    rw [hrow] at hrow'
    obtain rfl : o = some r := Result.ok_injective hrow'.symm
    obtain ⟨res, r1, hc_cl, hset, hb, hok_ans, herr_ans⟩ := hmat r rfl howner
    obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
    rw [← hXdef] at hc_cl
    obtain ⟨res', r1', hc_cl', hfin_ne, -, hcl_st, hlisten_sp, hsynsent_sp, hsr_cw_sp, hest_sp⟩ :=
      TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
    rw [hc_cl] at hc_cl'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_cl')
    have hX := now_bump r now1
    rw [← hXdef] at hX
    have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
    -- **Branch 1: Refusals (`r.send.fin ≠ .None` OR `ClosingState r.state`)**
    by_cases href : r.send.fin ≠ conn.Fin.None ∨ TcpLayerTopCloseSpec.ClosingState r.state
    · have hres_r1 : res = .Err user.CallError.ConnectionClosing ∧ r1 = { r with now := X } := by
        rcases href with hf | hcs
        · exact hfin_ne hf
        · by_cases hf : r.send.fin = conn.Fin.None
          · exact hcl_st hf hcs
          · exact hfin_ne hf
      obtain ⟨hres_err, hr1_eq⟩ := hres_r1
      have hb' : b = s.reports_owed := by
        rw [hb, show r1.reports = r.reports by rw [hr1_eq]]; exact reports_owed_keep hrel hrow
      have hstep := step_rowset hrel hle hrow hset hr1_eq hX.1 hXle hb'
      obtain ⟨te, hte, hans⟩ := herr_ans _ hres_err
      simp only [TcpEffect.tcp_error_of_eq, Result.ok.injEq] at hte
      subst hte hans
      exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .close
        .connectionClosing (fun _ => rfl) (Or.inr ⟨_, .connectionClosing, trivial, rfl⟩)
    · -- Non-refusal: `r.send.fin = .None` and `r.state ∈ {Listen, SynSent, SynReceived, Established, CloseWait}`
      push Not at href
      obtain ⟨hfin_none, hnot_cl⟩ := href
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
        exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
      -- Helper: `entries inc.log` has no `closeCall` yet
      have hnoclose : (entries inc.log).any Entry.closeCall = false := by
        cases hst : r.state with
        | Closed => exact absurd hst hne_cl
        | Listen =>
          -- In `Listen`, `listening = true`; any `closeCall` would have caused `.closed .userClose`
          -- via `CloseCallOk` + `NoPendingEndpointObligations`, contradicting `hm.not_ended`!
          by_contra hcl_any
          have hcl_t : (entries inc.log).any Entry.closeCall = true := by
            cases h0 : (entries inc.log).any Entry.closeCall <;> simp [h0] at hcl_any ⊢
          obtain ⟨e, he_mem, he_cl⟩ := List.any_eq_true.mp hcl_t
          cases e with
          | user t0 u0 =>
            cases u0 with
            | close =>
              obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp he_mem
              have hpre_i : ((entries inc.log).take i, Entry.user t0 .close) ∈ prefixes (entries inc.log) :=
                mem_prefixes_of_getElem? hi_at
              have hucs := userCallsStateOk_of_endpoint htr_inc
              have hlive_i : connectionLive inc.agreed ((entries inc.log).take i) inc.start.isReopened = true :=
                (hucs _ hpre_i).1
              have hph_i : phase inc.agreed (proj ((entries inc.log).take i)) = .start := by
                have hls := (hm.listen_sync hst).2.1
                simp only [listening, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
                have hproj_sub : ∃ suf, inc.proto = proj ((entries inc.log).take i) ++ suf := by
                  have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
                    (List.take_append_drop i (entries inc.log)).symm
                  exact ⟨proj ((entries inc.log).drop i), by
                    change proj (entries inc.log) = proj ((entries inc.log).take i) ++ proj ((entries inc.log).drop i)
                    conv_lhs => rw [hsp]
                    unfold proj
                    exact List.filterMap_append ..⟩
                obtain ⟨suf, hsuf⟩ := hproj_sub
                have hps : (peerSyn (proj ((entries inc.log).take i))).isSome = false := by
                  cases h1 : peerSyn (proj ((entries inc.log).take i)) with
                  | none => rfl
                  | some ps =>
                    have hmem : ps ∈ rxs (proj ((entries inc.log).take i)) := List.mem_of_find?_eq_some h1
                    have hpr := List.find?_some h1
                    have hmem' : ps ∈ rxs inc.proto := by
                      rw [hsuf]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hmem
                    have hne_n : (peerSyn inc.proto).isNone = false := by
                      unfold peerSyn
                      cases hf : (rxs inc.proto).find? _ with
                      | some _ => rfl
                      | none => exact absurd hpr (by have := List.find?_eq_none.mp hf ps hmem'; simp [this])
                    have := hls.1.2
                    rw [show proj (entries inc.log) = inc.proto from rfl, hne_n] at this; cases this
                have hos : (ourSyns (proj ((entries inc.log).take i))).isEmpty = true := by
                  cases h1 : ourSyns (proj ((entries inc.log).take i)) with
                  | nil => rfl
                  | cons s0 _ =>
                    have hmem' : s0 ∈ ourSyns inc.proto := by
                      rw [hsuf]; unfold ourSyns txs
                      simp only [List.filterMap_append, List.map_append, List.filter_append]
                      exact List.mem_append_left _ (by
                        change s0 ∈ ourSyns (proj ((entries inc.log).take i))
                        rw [h1]; exact List.mem_cons_self ..)
                    have hne_e : (ourSyns inc.proto).isEmpty = false := by
                      cases h2 : ourSyns inc.proto with
                      | nil => rw [h2] at hmem'; cases hmem'
                      | cons _ _ => rfl
                    have := hls.2
                    rw [show proj (entries inc.log) = inc.proto from rfl, hne_e] at this; cases this
                unfold phase established; simp [hps, hos]
              have hlen_lt : i + 1 < (entries inc.log).length :=
                (hm.no_pending_obl.2.2.2.2.1 i t0 hi_at hlive_i (Or.inl hph_i)).1
              have hcco : CloseCallOk inc.agreed (entries inc.log) inc.start.isReopened :=
                htr_inc.close_call
              obtain ⟨k, t', _, hk_at⟩ := (hcco.2 i t0 hi_at hlive_i (Or.inl hph_i)).1 hlen_lt
              have hmem_cl : Event.closed t' .userClose ∈ inc.proto :=
                List.mem_filterMap.mpr ⟨.wire (.closed t' .userClose), List.mem_of_getElem? hk_at, rfl⟩
              have hend_tr : ended inc.proto = true := by
                obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem_cl
                unfold ended
                exact List.any_eq_true.mpr ⟨(inc.proto.take idx, .closed t' .userClose),
                  mem_withPrefix_of_getElem? hidx, rfl⟩
              rw [hm.not_ended] at hend_tr; cases hend_tr
            | _ => simp [Entry.closeCall] at he_cl
          | _ => simp [Entry.closeCall] at he_cl
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
          cases h0 : (entries inc.log).any Entry.closeCall with
          | false => rfl
          | true => exact absurd hfin_none ((hm.fin_called_iff hft).mpr h0)
      -- Split on early CLOSE (`Listen` / `SynSent`) vs synchronized CLOSE (`SynReceived` / `Established` / `CloseWait`)
      by_cases hearly : r.state = conn.State.Listen ∨ r.state = conn.State.SynSent
      · -- **Branch 2: Early CLOSE (`Listen` or `SynSent`) → row becomes `Closed`!**
        have hph_early : phase inc.agreed inc.proto = .start ∨ phase inc.agreed inc.proto = .synSent := by
          rw [hm.phase_eq]
          unfold rowPhase
          rcases hearly with hst | hst
          · rw [hst]; exact Or.inl rfl
          · rw [hst]; dsimp only; split <;> [exact Or.inr rfl; exact Or.inl rfl]
        have hnl_early : lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false := by
          rcases hearly with hst | hst
          · -- Prove `ourFinSeq inc.proto = none` directly from `FinAfterCloseOk` + `hnoclose`!
            have hof : ourFinSeq inc.proto = none := by
              unfold ourFinSeq
              cases hf : (txs inc.proto).find? (fun tx => tx.seg.header.flags.fin && !tx.seg.header.flags.rst) with
              | none => rfl
              | some tx =>
                have hmem := List.mem_of_find?_eq_some hf
                have hpr := List.find?_some hf
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpr
                have htx_ev : Event.sent tx ∈ inc.proto := by
                  obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem
                  cases ev with
                  | sent t0 => cases heq; exact hev
                  | _ => cases heq
                obtain ⟨en, hen_mem, hen_ev⟩ := List.mem_filterMap.mp htx_ev
                cases en with
                | sent tx0 m0 =>
                  simp [Entry.event?] at hen_ev; subst hen_ev
                  obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp hen_mem
                  have hfac : FinAfterCloseOk inc.agreed (entries inc.log) :=
                    htr_inc.fin_after_close
                  have hcl_pre := (hfac _ (mem_prefixes_of_getElem? hi_at) hpr.1 hpr.2).1
                  have hcl_all : (entries inc.log).any Entry.closeCall = true := by
                    have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
                      (List.take_append_drop i (entries inc.log)).symm
                    rw [hsp, List.any_append, hcl_pre]; rfl
                  rw [hnoclose] at hcl_all; cases hcl_all
                | wire w =>
                  simp [Entry.event?] at hen_ev; subst hen_ev
                  exact absurd hen_mem (fun hm0 => htr_inc.1 (.wire (.sent tx)) hm0)
                | user t0 uc => cases uc <;> simp [Entry.event?] at hen_ev
                | _ => simp [Entry.event?] at hen_ev
            exact ⟨by unfold lastAck; simp [hof], by unfold timeWait ourFinAcked; simp [hof]⟩
          · have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
            obtain ⟨htw, -, hla, -⟩ := hm.state_sync hft
            simp [hst] at htw hla; exact ⟨hla, htw⟩
        have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
          rcases hearly with hst | hst
          · exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened (hm.listen_sync hst).2.1
          · exact (hm.live_sync (by simp [HasFourTuple, hst])).1
        obtain ⟨htr1, htr2, hno2_zero, h3_pos⟩ :=
          endpoint_close_early_steps (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
            tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
            htr_inc hm.no_pending_obl htr_le hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
            hph_early hnl_early.1 hnl_early.2 hlive_inc hnoclose hm.no_abort_call
        set e1 : Ev Msg := .entry (.user t .close)
        set e2 : Ev Msg := .entry (.wire (.closed t .userClose))
        set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
        set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
        set inc1 := TcpLayerTopRecoverable.extendLast inc e1
        set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
        have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .close] :=
          entries_extendLast_entry inc (.user t .close)
        have hinc1_proto : inc1.proto = inc.proto ++ [.closeRequested t] := by
          show proj (entries inc1.log) = proj (entries inc.log) ++ [.closeRequested t]
          rw [hinc1_ent, proj_snoc_close_user]
        have hinc2_ent : entries inc2.log = (entries inc.log ++ [.user t .close]) ++ [.wire (.closed t .userClose)] := by
          rw [entries_extendLast_entry, hinc1_ent]
        have hinc2_proto : inc2.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
          show proj (entries inc2.log) = (proj (entries inc.log) ++ [.closeRequested t]) ++ [.closed t .userClose]
          rw [hinc2_ent, proj_snoc_closed, proj_snoc_close_user]
        have hend2 : ended inc2.proto = true := by
          rw [hinc2_proto]; exact ended_snoc_closed _ t .userClose
        have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
        have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
        have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
          ⟨net, hnet, hev1, by rw [hinc1_ent]; exact_flag htr1⟩
        have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
          ⟨net, hnet, hev2, by rw [hinc2_ent]; exact_flag htr2⟩
        have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc1]) :=
          incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
            (fun _ _ h => by dsimp [e1] at h; cases h)
            (fun _ h => by dsimp [e1] at h; cases h)
            (by rw [hinc1_proto, sndState_snoc_closeRequested]) hinc1_ok
        have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) (tcpCookieTags cookieKey) :=
          TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
            (tagOk_none inc.pair (.user t .close) rfl rfl rfl)
            rfl rfl (fun _ _ => trivial)
            (fun h => by rw [show inc1.toConn.proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
              ended_snoc_closeRequested, hm.not_ended] at h; cases h)
            (stateOf_same_phase_tcbs pre inc e1 _
              (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
                phase_snoc_closeRequested])
              (by rw [show (TcpLayerTopRecoverable.extendLast inc e1).proto = inc.proto ++ [.closeRequested t] from hinc1_proto,
                ended_snoc_closeRequested]; exact hm.not_ended)
              hm.not_ended
              (fun _ _ _ _ h => by dsimp [e1] at h; cases h)
              (fun _ _ h => by dsimp [e1] at h; cases h))
            hrows.handOffs_complete (fun _ same => by cases same)
            (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc1_proto, sndState_snoc_closeRequested]; rfl))
            (TcpLayerTopRecoverable.incOk_snoc_no_receive hreads hm.in_names hcs_eq x1
              (by intro rr more; simp [x1, e1, entries]) hrows.handOffs_complete hinc1_ok) hre1
        have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
          intro e he ta hta
          rw [List.mem_append, List.mem_singleton] at he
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
        have context2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1, HostEv.conn nmId x2]) (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) nmId inc2)
            (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1, HostEv.conn nmId x2]) (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) nmId inc2) := by
          refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := [e1, e2]) hcs_eq (by simp [TcpLayerTopRecoverable.csSnoc, inc2])
            (hreads.1 nmId hm.in_names) rfl rfl rfl rfl
            (by simp [inc1, inc2, TcpLayerTopRecoverable.extendLast, List.append_assoc])
            (by intro rr more; simp [e1, e2, entries])
            hrows.handOffs_complete ?_ ?_ hinc2_ok
          · intro j donor xx u yy outside atIndex closes next
            rw [List.getElem?_append_right outside] at atIndex
            have member := List.mem_of_getElem? atIndex
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with eq | eq <;> obtain rfl := (HostEv.conn.inj eq).2 <;>
              simp [x1, x2, e1, e2] at closes
          · intro j n
            by_cases selected : n = nmId
            · subst n
              have length := congrArg List.length (hreads.1 nmId hm.in_names).ownEvents
              rw [hcs_eq] at length
              have size : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
                simpa [TcpLayerTopRecoverable.total] using length
              have frame := TcpLayerTopTimersTickReads.current_key_extendMany inc [e1, e2] pre
                (subLog nmId ((toHostLog l).take j)).length
                (by rw [← size]; exact TcpLayerTopRecoverable.subLog_take_length_le nmId (toHostLog l) j)
              simpa [TcpLayerTopRecoverable.csSnoc, hcs_eq, TcpLayerTopTimersTickReads.extendMany,
                inc1, inc2, TcpLayerTopRecoverable.extendLast, List.append_assoc] using frame
            · simp [TcpLayerTopRecoverable.csSnoc, selected]
        have complete1 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
          (nm := nmId) (x := x1) hrows.handOffs_complete (fun _ same => by cases same)
        have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2])
            (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) (tcpCookieTags cookieKey) :=
          TcpLayerTopRecoverable.hostReads_snoc hR1
            (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
            (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) x2 hhost_le1 rfl
            (tagOk_none inc1.pair (.wire (.closed t .userClose)) rfl rfl rfl)
            rfl rfl (fun _ _ => trivial)
            (fun _ => nextStart_of_closed inc1 t .userClose (by decide))
            (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
            complete1 (fun _ same => by cases same)
            (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc2_proto, hinc1_proto, sndState_snoc_closed]; rfl))
            (by simpa [List.append_assoc] using context2) hre2
        -- Now split on whether a `.closing` report is queued (`SynSent` with `0 < r.send_buffer.len.val`)
        by_cases hrep_cl : r.state = conn.State.SynSent ∧ 0 < r.send_buffer.len.val
        · exact call_close_early_subcase2a now nm data hrel hreads hrows hnb hdue r r1 now1 X t_rows b ans res pre inc
            hrow howner hne_cl hlast hm hcs_eq hnow1 hcall hc_cl hXdef hset hb hok_ans hfin_none hrep_cl hR2 hnet h3_pos
        · exact call_close_early_subcase2b now nm data hrel hreads hrows hnb hdue r r1 now1 X t_rows b ans res pre inc
            hrow howner hne_cl hlast hm hcs_eq hnow1 hcall hc_cl hXdef hset hb hok_ans hfin_none hearly hrep_cl hR2 hno2_zero
      · -- **Branch 3: Synchronized CLOSE (`SynReceived`, `Established`, `CloseWait`) → stays LIVE!**
        have hsync_st : r.state = conn.State.SynReceived ∨ r.state = conn.State.Established ∨
            r.state = conn.State.CloseWait := by
          cases hst : r.state with
          | Closed => exact absurd hst hne_cl
          | Listen => exact absurd (Or.inl hst) hearly
          | SynSent => exact absurd (Or.inr hst) hearly
          | SynReceived => exact Or.inl rfl
          | Established => exact Or.inr (Or.inl rfl)
          | CloseWait => exact Or.inr (Or.inr rfl)
          | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
            exact absurd (by simp [TcpLayerTopCloseSpec.ClosingState, hst]) hnot_cl
        exact call_close_sync now nm data hrel hreads hrows hnb hdue r hrow howner hfin_none hsync_st
  · -- Stale name or `Closed` row
    exact call_close_stale_records now nm data hrel hreads hrows hnb hdue (fun r hrow howner => by
      by_contra hne; exact hlive ⟨r, hrow, hne, howner⟩)

end main

end TcpLayerTopCloseCall

#print axioms TcpLayerTopCloseCall.call_close_records
