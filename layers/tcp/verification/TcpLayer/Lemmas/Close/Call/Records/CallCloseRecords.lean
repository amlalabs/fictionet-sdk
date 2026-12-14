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
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Close nm, data) := by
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
        · -- **Subcase 2a: `SynSent` with `0 < r.send_buffer.len.val` (3-step + `queueReport .closing`)**
          obtain ⟨hst_ss, hlen_pos⟩ := hrep_cl
          obtain ⟨hres_ok, hr1_eq⟩ := hsynsent_sp hfin_none hst_ss
          have hans_taken : ans = .Taken := hok_ans hres_ok
          subst hans_taken
          have hft_ss : HasFourTuple r.state := by simp [HasFourTuple, hst_ss]
          have hq_pos : 0 < queued inc.agreed (entries inc.log) := by
            have hw := hm.written_eq hft_ss
            have hsm := ((hrows.pre_sync_clean nm.row r hslI).2.2 hst_ss).2.2.1
            have hts : r.send.iss.val + 1 ≤ textStart r := Nat.le_max_right _ _
            have hmax_eq : max r.send.max.val (textStart r) = textStart r :=
              Nat.max_eq_right (Nat.le_trans hsm hts)
            unfold queued; rw [hw, hmax_eq]; omega
          obtain ⟨htr3, hno3⟩ := h3_pos hq_pos
          set e3 : Ev Msg := .entry (.report t .closing)
          set x3 : Tagged Msg := { pair := none, opens := none, ev := e3 }
          set inc3 := TcpLayerTopRecoverable.extendLast inc2 e3
          set cs' := TcpLayerTopRecoverable.csSnoc
            (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2)
            nmId pre inc2 e3
          set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2), .queueReport nmId t .closing]
          have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) := by
            rw [toHostLog_append]; rfl
          have hinc3_ent : entries inc3.log =
              ((entries inc.log ++ [.user t .close]) ++ [.wire (.closed t .userClose)]) ++ [.report t .closing] := by
            rw [entries_extendLast_entry, hinc2_ent]
          have hinc3_proto : inc3.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := by
            show proj (entries inc3.log) = (proj (entries inc.log) ++ [.closeRequested t]) ++ [.closed t .userClose]
            rw [hinc3_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, proj_snoc_closed,
              proj_snoc_close_user]
          have hend3 : ended inc3.proto = true := by
            rw [hinc3_proto]; exact ended_snoc_closed _ t .userClose
          have hev3 : ∀ x ∈ inc3.own, x.Ok net := hev_snoc hev2 trivial
          have hinc3_ok : inc3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
            ⟨net, hnet, hev3, by rw [hinc3_ent]; exact_flag htr3⟩
          have hhost_le2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2],
              ∀ ta, e.time = some ta → ta ≤ t := by
            intro e he ta hta
            rw [List.mem_append, List.mem_singleton] at he
            rcases he with h0 | rfl
            · exact hhost_le1 e h0 ta hta
            · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
          have hre3 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc3]) :=
            incReopens_extendLast_closeAbort hR2
              (by rw [TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]
                  exact List.mem_append_left _ (List.mem_append_left _ hm.in_names))
              (by simp [TcpLayerTopRecoverable.csSnoc, inc2]) hhost_le2 rfl
              (fun _ _ h => by dsimp [e3] at h; cases h)
              (fun _ h => by dsimp [e3] at h; cases h)
              (by rw [hinc3_proto, hinc2_proto]) hinc3_ok
          have context3 : inc3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
              (hostStaleOffer (toHostLog l ++ [HostEv.conn nmId x1, HostEv.conn nmId x2, HostEv.conn nmId x3]) (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) nmId pre inc2 e3) nmId inc3)
              (hostHandedOff (toHostLog l ++ [HostEv.conn nmId x1, HostEv.conn nmId x2, HostEv.conn nmId x3]) (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) nmId pre inc2 e3) nmId inc3) := by
            refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := [e1, e2, e3]) hcs_eq (by simp [TcpLayerTopRecoverable.csSnoc, inc3])
              (hreads.1 nmId hm.in_names) rfl rfl rfl rfl
              (by simp [inc1, inc2, inc3, TcpLayerTopRecoverable.extendLast, List.append_assoc])
              (by intro rr more; simp [e1, e2, e3, entries])
              hrows.handOffs_complete ?_ ?_ hinc3_ok
            · intro j donor xx u yy outside atIndex closes next
              rw [List.getElem?_append_right outside] at atIndex
              have member := List.mem_of_getElem? atIndex
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with eq | eq | eq <;> obtain rfl := (HostEv.conn.inj eq).2 <;>
                simp [x1, x2, x3, e1, e2, e3] at closes
            · intro j n
              by_cases selected : n = nmId
              · subst n
                have length := congrArg List.length (hreads.1 nmId hm.in_names).ownEvents
                rw [hcs_eq] at length
                have size : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
                  simpa [TcpLayerTopRecoverable.total] using length
                have frame := TcpLayerTopTimersTickReads.current_key_extendMany inc [e1, e2, e3] pre
                  (subLog nmId ((toHostLog l).take j)).length
                  (by rw [← size]; exact TcpLayerTopRecoverable.subLog_take_length_le nmId (toHostLog l) j)
                simpa [TcpLayerTopRecoverable.csSnoc, hcs_eq, TcpLayerTopTimersTickReads.extendMany,
                  inc1, inc2, inc3, TcpLayerTopRecoverable.extendLast, List.append_assoc] using frame
              · simp [TcpLayerTopRecoverable.csSnoc, selected]
          have complete2 := TcpLayerTopFrameToListen.handOffsComplete_snoc_conn_ne
            (nm := nmId) (x := x2) complete1 (fun _ same => by cases same)
          have hR3_raw : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
              (((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3]) cs' (tcpCookieTags cookieKey) :=
            TcpLayerTopRecoverable.hostReads_snoc hR2
              (by rw [TcpLayerTopRecoverable.names_append, TcpLayerTopRecoverable.names_append]
                  exact List.mem_append_left _ (List.mem_append_left _ hm.in_names))
              (by simp [TcpLayerTopRecoverable.csSnoc, inc2]) x3 hhost_le2 rfl
              (tagOk_none inc2.pair (.report t .closing) rfl rfl rfl)
              rfl rfl (fun _ _ => trivial)
              (fun _ => by
                unfold nextStart
                rw [show inc3.toConn.proto = inc3.proto from rfl, hinc3_proto,
                  List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
              (fun p hp => by rw [stateOf_end_tcbs_empty pre inc2 e3 _ hend3] at hp; cases hp)
              complete2 (fun _ same => by cases same)
              (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc3_proto, hinc2_proto]; rfl))
              (by simpa [List.append_assoc] using context3) hre3
          have hR3 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
              (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
            rwa [hhost_eq, show toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) =
              ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3] by simp]
          -- `r1` field facts
          have hr1_eq' : r1 = { r with
              now := X,
              owes := false,
              changed := true,
              reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
              flight := TcpEffect.flightCleared r.flight,
              reports := { r.reports with close := conn.CloseReport.Closing, pending := true },
              send_buffer := { r.send_buffer with start := 0#usize, len := 0#usize },
              incarnation := { r.incarnation with
                state := conn.State.Closed,
                ack_owed := false,
                cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
                timers := conn.Timers.NONE,
                send := { r.send with fin := conn.Fin.None },
                retrans := { r.retrans with first_handoff := .None },
                keep_alive_at := seq.FAR,
                user_timeout_at := seq.FAR,
                keep_alive_owed := conn.KeepAlive.No,
                tw_at_far := false } } := by
            simpa [hlen_pos, hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq
          have hb_true : b = true := by rw [hb, hr1_eq']; rfl
          have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
          have hst1 : r1.state = .Closed := by rw [hr1_eq']
          have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq']
          have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq']
          -- `owedState`, `pendingReports`, `NonDecreasing`, `Kept`
          obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
          obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
          have host' : owedState (l ++ es) = some ost := by
            unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
          have hprs' : pendingReports (l ++ es) = some (prs ++ [(nmId, .closing)]) := by
            unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]
            simp [es, pendingReportsFrom, reportsStep, upsertReport_closing]
          have hcl_none : r.reports.close = conn.CloseReport.None := hrows.live_no_close_report nm.row r hslI hne_cl
          have hrpr1 : rowPendingReports r1 = .closing :: rowPendingReports r := by
            unfold rowPendingReports; rw [hr1_eq']; simp [hcl_none]
          have hnot_mem_r : Report.closing ∉ rowPendingReports r := by
            unfold rowPendingReports; simp [hcl_none]
          have hnot_mem_prs : (nmId, Report.closing) ∉ prs := by
            intro hmem
            obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closing).mp hmem
            by_cases hji : j = nm.row
            · subst hji
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact hnot_mem_r hrj
            · exact hne_nmId j rj hji hidj
          have hpnd' : (prs ++ [(nmId, Report.closing)]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hpnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
            rw [List.mem_singleton] at hy; subst hy; subst hxy
            exact hnot_mem_prs hx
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
            have h3 : NonDecreasing (((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) ++
                [.queueReport nmId t .closing]) := by
              have := nonDecreasing_insert (l := (l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) (m := [])
                (e := .queueReport nmId t .closing) (t := t) (by simpa using h2) rfl
                (fun x hx tx' htx' => by
                  rw [List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · rw [List.mem_append, List.mem_singleton] at hx
                    rcases hx with hx | rfl
                    · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
                    · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega
                  · simp [x2, e2, CallsEv.time, HostEv.time, Ev.time, Entry.time, Event.time] at htx'; omega)
                (fun _ h => by cases h)
              simpa using this
            simpa [es, List.append_assoc] using h3
          have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es)
              (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
            obtain ⟨⟨_, _, _, _, hicmp, _, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
            refine ⟨⟨⟨cs', hR3⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
              unmatchedIcmpOk_append hicmp (by simp [es]),
              TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
            · rw [List.flatMap_append, hbe, tookBelow_append]
              simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
            · rw [List.flatMap_append, hab_k, tookAbove_append]
              simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
            · have hups : ups (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) =
                  ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
              have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
                  (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId .taken] := by
                unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
              rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
            · have hdowns : downs (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) = downs h := by
                simp only [downs, List.filterMap_append]; simp [Ev.asDown]
              have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) =
                  (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
                unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, x2]
              rw [hdowns, hmade]; exact hd
          have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = t := by
            have hlat_es : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest es = t := by
              change (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
                (([.host (.conn nmId x1)] ++ [.host (.conn nmId x2)]) ++ [.queueReport nmId t .closing]) = t
              rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_append,
                latest_single, latest_single, latest_single]
              change max (max t t) t = t; omega
            rw [TcpLayerTopCloseLog.latest_append, hlat_es]; exact Nat.max_eq_right hlt
          have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
            rw [← ht_eq, hhost_eq]
            intro e he ta hta
            rw [List.mem_append] at he
            rcases he with h0 | h1
            · exact hhost_le e h0 ta hta
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl | rfl
              · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
              · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
              · simp [x3, e3, HostEv.time, Ev.time, Entry.time] at hta; omega
          have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
            simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
          have hcs'_nm : cs' nmId = pre ++ [inc3] := by
            simp [cs', TcpLayerTopRecoverable.csSnoc, inc3]
          have hcm_r1 : ColdMaskSound r1 := by
            have h0 := hrows.cold_mask_sound nm.row r hslI
            have hcd := coldMask_clear_deferred_iw r.cold_mask
            have htx_eq : coldTx r1 = coldTx r := by unfold coldTx; rw [hr1_eq']; simp [hst_ss]
            have hrx_imp : coldRx r1 = true → coldRx r = true := by
              intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq'] at hrx
              simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
              rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (by rwa [htx_eq] at htx))),
              (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
          have hwf_r1 : SlotWf laws config deviceMtu cs' (l ++ es) nm.row r1 := by
            refine { recv_ring := ?_, send_ring := ?_, recv_storage := ?_, send_storage := ?_, early_rows := ?_, sacked_rows := ?_, sack_board := ?_, early_runs := ?_, ack_delay_le := ?_, challenge_le := ?_, keep_alive_ms_ok := ?_, user_timeout_ms_ok := ?_, keep_alive_intvl_ms_ok := ?_, keep_alive_probes_ok := ?_, idle_off_iff := ?_, closed := ?_, listener := ?_, connected := ?_, flight := (by rw [hr1_eq']; exact FlightSlotWf.of_cleared _ _ _ _ _ _) }
            · rw [hr1_eq']; exact hwfI.recv_ring
            · rw [hr1_eq']; exact ringWf_clear hwfI.send_ring
            · rw [hr1_eq']; exact hwfI.recv_storage
            · rw [hr1_eq']; exact hwfI.send_storage
            · rw [hr1_eq']; exact hwfI.early_rows
            · rw [hr1_eq']; exact hwfI.sacked_rows
            · rw [hr1_eq']; exact hwfI.sack_board
            · rw [hr1_eq']; exact hwfI.early_runs
            · rw [hr1_eq']; exact hwfI.ack_delay_le
            · rw [hr1_eq']; exact hwfI.challenge_le
            · rw [hr1_eq']; exact hwfI.keep_alive_ms_ok
            · rw [hr1_eq']; exact hwfI.user_timeout_ms_ok
            · rw [hr1_eq']; exact hwfI.keep_alive_intvl_ms_ok
            · rw [hr1_eq']; exact hwfI.keep_alive_probes_ok
            · rw [hr1_eq']; exact hwfI.idle_off_iff
            · intro _; refine ⟨by rw [hr1_eq']; simp [hlive_nr], by rw [htim1]; simp [conn.Timers.NONE_eq],
                by rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩
            · intro hlis; rw [hst1] at hlis; cases hlis
            · intro hft; rw [hst1] at hft; exact False.elim hft
          have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              TcpProtoSpec.crossingSyns c.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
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
              · have hos : ourSyns inc3.proto = ourSyns inc.proto := by
                  rw [hinc3_proto, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
                have hps : peerSyns inc3.proto = peerSyns inc.proto := by
                  rw [hinc3_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h), peerSyns_snoc_closeRequested]
                have hrxs3 : rxs inc3.proto = rxs inc.proto := by
                  rw [hinc3_proto]; simp [rxs, List.filterMap_append, Event.rx?]
                have hcr : crossingSyns inc3.proto = crossingSyns inc.proto := by
                  unfold crossingSyns; rw [hos, hrxs3]
                rw [hcr] at hnc; rw [hos, hps]
                exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
            · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
          have hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
              j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
            rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
            · exact absurd hst1 hst'
            · have hnid := hne_nmId j r' hji
              rw [hcs'_ne _ hnid] at hlast'
              exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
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
                · rw [hr1_eq']; exact hXle
                · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
              case row_ecn_hold_clock =>
                intro j r' hsl
                rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
                · subst j; subst r'
                  exact EcnHoldClock.of_closed hst1
                · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle
              case row_fresh_isn =>
                intro j r' hsl
                rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
                · subst j; subst r'
                  exact FreshIsnClock.of_closed hst1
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
                · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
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
            reports_owed_sound := fun hb0 => by rw [show s'.reports_owed = b from rfl, hb_true] at hb0; cases hb0
            advice_owed_sound := fun hao j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
              · exact hq.advice_owed_sound hao j r' hsl0
            pending_reports_match := ⟨prs ++ [(nmId, .closing)], hprs', hpnd',
              fun j r' hsl => by
                rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                · rw [hrpr1, hr1_eq']; simp
                · exact hp1 j r' hsl0,
              fun n rep => by
                rw [List.mem_append, List.mem_singleton]
                constructor
                · rintro (h0 | h1)
                  · obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 n rep).mp h0
                    by_cases hji : j = nm.row
                    · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                      rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                      exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
                        by rw [hrpr1]; exact List.mem_cons_of_mem _ hrj⟩
                    · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
                  · cases h1
                    exact ⟨nm.row, r1, hslotI', by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1],
                      by rw [hrpr1]; exact List.mem_cons_self ..⟩
                · rintro ⟨j, r', hsl', hid', hr'⟩
                  rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hrpr1, List.mem_cons] at hr'
                    have hid0 : nmId = n := by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid'
                    rcases hr' with rfl | hr0
                    · exact Or.inr (Prod.ext hid0.symm rfl)
                    · exact Or.inl ((hp2 n rep).mpr ⟨nm.row, r, hslI, hid0, hr0⟩)
                  · exact Or.inl ((hp2 n rep).mpr ⟨j, r', hsl0, hid', hr'⟩)⟩ }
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
                have hfr : nextStart inc3.toConn = .fresh := by
                  have hp : inc3.toConn.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := hinc3_proto
                  unfold nextStart
                  rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                  rfl
                rw [hfr] at hns; cases hns
            · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
          have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog es →
              x.ev ≠ .entry (.wire (.closed u .handOff)) := by
            intro n x u member
            change HostEv.conn n x ∈ [HostEv.conn nmId x1, HostEv.conn nmId x2, HostEv.conn nmId x3] at member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with eq | eq | eq <;> obtain rfl := (HostEv.conn.inj eq).2 <;>
              simp [x1, x2, x3, e1, e2, e3]
          have currentFrame (i n : Nat) :
              (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
              (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
            by_cases selected : n = nmId
            · subst n
              have extended : TcpLayerTopTimersTickReads.extendMany inc [e1, e2, e3] = inc3 := by
                simp [TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast, inc1, inc2, inc3, List.append_assoc]
              rw [hcs'_nm, hcs_eq, ← extended]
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
          have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := (hrows.keep (complete := complete) (recipient := recipient) (floor := floor) (fun j g hnm' => by
              have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
                rcases List.mem_append.mp hnm' with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              exact hnm0)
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
                    rx_shift_eq := by
                        rw [hr1_eq']; exact hrows.rx_shift_eq nm.row r hslI
                    retrans_limits_wf := by
                        rw [hr1_eq']; exact hrows.retrans_limits_wf nm.row r hslI
                    next_rtt_default := by
                        rw [hr1_eq']; exact hrows.next_rtt_default nm.row r hslI
                    syn_una_iss_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    ts_offset_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    receive_shift_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    pre_sync_clean := by
                        refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                        rw [hr1_eq']
                        rcases hearly with hst | hst
                        · exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst).2.2.2
                        · exact (hwfI.connected (by simp [HasFourTuple, hst])).window_limit
                    send_max_le_buf := fun hft => by
                        rw [hst1] at hft; exact False.elim hft }
              · exact hrows.rows j r' hsl0
            reopen_no_syn_data := hreop'
            all_syns_ws := hall_syns'
            listen_start_clean := hls'
            slot_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
              · exact hwf_r1
              · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
                  (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
            closed_inc_ended := fun n hn c hc' hnot => by
              have hn0 : n ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              by_cases hself : n = nmId ∧ c = inc3
              · obtain ⟨rfl, rfl⟩ := hself
                refine ⟨hend3, ⟨net, hnet,
                  by rw [hinc3_proto]; exact owedReplies_snoc_closed _ _ t .userClose,
                  by rw [hinc3_proto]; exact pendingAbort_snoc_closed _ _ t .userClose,
                  fun _ => hend3, by rw [hinc3_ent]; exact (by exact_flag hno3),
                  fun _ => Or.inr hend3, fun _ => hend3,
                  fun _ _ _ _ _ => Or.inr (Or.inr hend3),
                  fun _ _ _ _ _ _ _ => Or.inr hend3⟩, fun hrec' =>
                  closed_inc_ack_of_recoverable hR3 (hreop' nmId hn) (hls' nmId hn)
                    (hall_syns' nmId hn inc3 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend3⟩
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
                  closed_inc_ack_of_recoverable hR3 (hreop' n hn) (hls' n hn)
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
                  · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], by rw [hr1_eq']⟩
                  · exact hnb.time_wait_only j r' hsl0 hntw
                user_timeout_valid := fun j r' hsl hut_ne => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq'] at hut_ne; exact absurd rfl hut_ne
                  · exact hnb.user_timeout_valid j r' hsl0 hut_ne
                idle_positive_and_eligible := fun j r' hsl hne0 => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
                  · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
                idle_deadlines_exact := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                  · exact hnb.idle_deadlines_exact j r' hsl0
                rtt_min_floor := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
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
                  · exact Or.inr (Or.inr (h.clock_mono hle))
                unacked_retransmit_armed := fun j r' c hact hlt => by
                  rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (h.clock_mono hle))
                  · exact Or.inr (Or.inr h)
                zwp_armed := fun j r' c b0 hact hpw hlen0 => by
                  obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rcases h1 h with h0 | h0 | hrt_zwp | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                    · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
                  · rcases h2 h with h0 | h0 | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (h0.clock_mono hle))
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
                  · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
                  · exact hdue.pending_reset_tracked j r' hsl0 hrst'
                pending_report_pullable := fun j r' c hact hnp => by
                  obtain ⟨h1, _⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
                  exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_true]⟩ }
          have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
              (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
            refine
              { kept := hkept'
                clock_inv := hclk'
                host_queue := hq'
                witness := ⟨cs', hR3, hrows', hnbdue.1, hnbdue.2⟩
                no_wire_close := by
                  rw [hhost_eq]
                  apply hrel.no_wire_close.append
                  apply NoWireClose.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl
                  all_goals (intro equal; cases equal)
                no_rtt_cleared := by
                  rw [hhost_eq]
                  apply hrel.no_rtt_cleared.append
                  apply NoRttClearLog.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl
                  all_goals (intro equal; cases equal)
                open_first := by
                  rw [hhost_eq]
                  apply hrel.open_first.append
                  apply NoActiveOpen.taggedList
                  intro tag member _ _ _ _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl | rfl
                  all_goals (intro equal; cases equal) }
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := fun hrec =>
            TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hset.1
              (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hslI
              ((hset.2 nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
          refine ⟨(.Taken, []), s', es, hcall, hrel', ?_, ?_, cs', hR3, hrows', hnbdue.1, hnbdue.2, hrecs⟩
          · intro e he t0 ht0
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl <;> (cases ht0; rfl)
          · apply onTime_of_close_abort_step (sized := sized_of_quiet (by simp [es, CallsEv.sizeQuiet])) hc hreads hrows hclk' hq' hR3 hrows'
              (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
              (by change s'.clock.val ≤ t; rw [ht_eq])
              ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
              (fun n hn => by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names)
              rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
              (Or.inr ⟨[.closeRequested t, .closed t .userClose],
                by rw [hinc3_proto, List.append_assoc]; rfl,
                (fun e he rx h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases h),
                (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl),
                List.cons_ne_nil _ _, hend3⟩)
            simp [es]
        · -- **Subcase 2b: `Listen` OR `SynSent` with `r.send_buffer.len.val = 0` (2-step, no report)**
          have hq_zero : queued inc.agreed (entries inc.log) = 0 := by
            rcases hearly with hst | hst
            · exact queued_zero_of_listen inc.agreed (entries inc.log) inc.start.isReopened
                (userCallsStateOk_of_endpoint htr_inc) (hm.listen_sync hst).2.1
            · have hlen0 : r.send_buffer.len.val = 0 := by
                by_contra hpos; exact hrep_cl ⟨hst, Nat.pos_of_ne_zero hpos⟩
              have hw := hm.written_eq (by simp [HasFourTuple, hst])
              unfold queued; rw [hw, hlen0]; omega
          have hno2 : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
              (entries inc2.log) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
            rw [hinc2_ent]; exact hno2_zero hq_zero
          have hres_r1 : res = .Ok () ∧
              r1 = { r with
                now := X,
                owes := false,
                changed := true,
                reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
                flight := TcpEffect.flightCleared r.flight,
                send_buffer := match r.state with
                  | conn.State.SynSent => { r.send_buffer with start := 0#usize, len := 0#usize }
                  | _ => r.send_buffer,
                incarnation := { r.incarnation with
                  state := conn.State.Closed,
                  ack_owed := false,
                  cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
                  timers := conn.Timers.NONE,
                  send := { r.send with fin := conn.Fin.None },
                  retrans := { r.retrans with first_handoff := .None },
                  keep_alive_at := seq.FAR,
                  user_timeout_at := seq.FAR,
                  keep_alive_owed := conn.KeepAlive.No,
                  tw_at_far := false } } := by
            rcases hearly with hst | hst
            · obtain ⟨hres_ok, hr1_eq⟩ := hlisten_sp hfin_none hst
              exact ⟨hres_ok, by rw [hst]; simpa [hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq⟩
            · have hlen0 : ¬ (r.send_buffer.len.val > 0) := fun h => hrep_cl ⟨hst, h⟩
              obtain ⟨hres_ok, hr1_eq⟩ := hsynsent_sp hfin_none hst
              exact ⟨hres_ok, by rw [hst]; simpa [hlen0, hlive_nr, TcpLayerTopCloseSpec.resetOwes, TcpLayerTopCloseSpec.closedRow, conn.Conn.cold_mask] using hr1_eq⟩
          obtain ⟨hres_ok, hr1_eq'⟩ := hres_r1
          have hans_taken : ans = .Taken := hok_ans hres_ok
          subst hans_taken
          have hrep_eq : r1.reports = r.reports := by rw [hr1_eq']
          have hb_eq : b = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
          have hgen1 : r1.generation = r.generation := by rw [hr1_eq']
          have hst1 : r1.state = .Closed := by rw [hr1_eq']
          have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq']
          have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq']
          set cs' := TcpLayerTopRecoverable.csSnoc
            (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
          set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2)]
          have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
            rw [toHostLog_append]; rfl
          have hR2' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
              (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
            obtain ⟨⟨_, _, _, _, hicmp, _, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
            refine ⟨⟨⟨cs', hR2'⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
              unmatchedIcmpOk_append hicmp (by simp [es]),
              TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
            · rw [List.flatMap_append, hbe, tookBelow_append]
              simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
            · rw [List.flatMap_append, hab_k, tookAbove_append]
              simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
            · have hups : ups (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) =
                  ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
              have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
                  (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId .taken] := by
                unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
                simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
              rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
            · have hdowns : downs (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) = downs h := by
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
            intro e he ta hta
            rw [List.mem_append] at he
            rcases he with h0 | h1
            · exact hhost_le e h0 ta hta
            · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
              rcases h1 with rfl | rfl
              · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
              · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
          have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
            simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
          have hcs'_nm : cs' nmId = pre ++ [inc2] := by
            simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
          have hcm_r1 : ColdMaskSound r1 := by
            have h0 := hrows.cold_mask_sound nm.row r hslI
            have hcd := coldMask_clear_deferred_iw r.cold_mask
            have htx_eq : coldTx r1 = coldTx r := by
              unfold coldTx; rw [hr1_eq']; rcases hearly with hst | hst <;> simp [hst]
            have hrx_imp : coldRx r1 = true → coldRx r = true := by
              intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq'] at hrx
              simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
              rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
            exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (by rwa [htx_eq] at htx))),
              (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
          have hwf_r1 : SlotWf laws config deviceMtu cs' (l ++ es) nm.row r1 := by
            refine { recv_ring := ?_, send_ring := ?_, recv_storage := ?_, send_storage := ?_, early_rows := ?_, sacked_rows := ?_, sack_board := ?_, early_runs := ?_, ack_delay_le := ?_, challenge_le := ?_, keep_alive_ms_ok := ?_, user_timeout_ms_ok := ?_, keep_alive_intvl_ms_ok := ?_, keep_alive_probes_ok := ?_, idle_off_iff := ?_, closed := ?_, listener := ?_, connected := ?_, flight := (by rw [hr1_eq']; exact FlightSlotWf.of_cleared _ _ _ _ _ _) }
            · rw [hr1_eq']; exact hwfI.recv_ring
            · rw [hr1_eq']; rcases hearly with hst | hst
              · rw [hst]; exact hwfI.send_ring
              · rw [hst]; exact ringWf_clear hwfI.send_ring
            · rw [hr1_eq']; exact hwfI.recv_storage
            · rw [hr1_eq']; rcases hearly with hst | hst <;> (rw [hst]; exact hwfI.send_storage)
            · rw [hr1_eq']; exact hwfI.early_rows
            · rw [hr1_eq']; exact hwfI.sacked_rows
            · rw [hr1_eq']; exact hwfI.sack_board
            · rw [hr1_eq']; exact hwfI.early_runs
            · rw [hr1_eq']; exact hwfI.ack_delay_le
            · rw [hr1_eq']; exact hwfI.challenge_le
            · rw [hr1_eq']; exact hwfI.keep_alive_ms_ok
            · rw [hr1_eq']; exact hwfI.user_timeout_ms_ok
            · rw [hr1_eq']; exact hwfI.keep_alive_intvl_ms_ok
            · rw [hr1_eq']; exact hwfI.keep_alive_probes_ok
            · rw [hr1_eq']; exact hwfI.idle_off_iff
            · intro _; refine ⟨by rw [hr1_eq']; simp [hlive_nr], by rw [htim1]; simp [conn.Timers.NONE_eq],
                by rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩
            · intro hlis; rw [hst1] at hlis; cases hlis
            · intro hft; rw [hst1] at hft; exact False.elim hft
          have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
              TcpProtoSpec.crossingSyns c.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
                s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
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
              · have hos : ourSyns inc2.proto = ourSyns inc.proto := by
                  rw [hinc2_proto, ourSyns_snoc_closed, ourSyns_snoc_closeRequested]
                have hps : peerSyns inc2.proto = peerSyns inc.proto := by
                  rw [hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h), peerSyns_snoc_closeRequested]
                have hrxs2 : rxs inc2.proto = rxs inc.proto := by
                  rw [hinc2_proto]; simp [rxs, List.filterMap_append, Event.rx?]
                have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
                  unfold crossingSyns; rw [hos, hrxs2]
                rw [hcr] at hnc; rw [hos, hps]
                exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
            · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
          have hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
              j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
            rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
            · exact absurd hst1 hst'
            · have hnid := hne_nmId j r' hji
              rw [hcs'_ne _ hnid] at hlast'
              exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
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
                · rw [hr1_eq']; exact hXle
                · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
              case row_ecn_hold_clock =>
                intro j r' hsl
                rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
                · subst j; subst r'
                  exact EcnHoldClock.of_closed hst1
                · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle
              case row_fresh_isn =>
                intro j r' hsl
                rcases hslotBack j r' hsl with ⟨hindex, hrow⟩ | ⟨_, previous⟩
                · subst j; subst r'
                  exact FreshIsnClock.of_closed hst1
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
                · rw [hr1_eq', hlive_nr] at hrst'; cases hrst'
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
              · rw [hr1_eq']; exact hq.advice_owed_sound hao nm.row r hslI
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
                  have hp : inc2.toConn.proto = (inc.proto ++ [.closeRequested t]) ++ [.closed t .userClose] := hinc2_proto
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
              have extended : TcpLayerTopTimersTickReads.extendMany inc [e1, e2] = inc2 := by
                simp [TcpLayerTopTimersTickReads.extendMany, TcpLayerTopRecoverable.extendLast, inc1, inc2, List.append_assoc]
              rw [hcs'_nm, hcs_eq, ← extended]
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
          have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := (hrows.keep (complete := complete) (recipient := recipient) (floor := floor) (fun j g hnm' => by
              have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
                rcases List.mem_append.mp hnm' with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names
              exact hnm0)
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
                    rx_shift_eq := by
                        rw [hr1_eq']; exact hrows.rx_shift_eq nm.row r hslI
                    retrans_limits_wf := by
                        rw [hr1_eq']; exact hrows.retrans_limits_wf nm.row r hslI
                    next_rtt_default := by
                        rw [hr1_eq']; exact hrows.next_rtt_default nm.row r hslI
                    syn_una_iss_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    ts_offset_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    receive_shift_sync := fun hft => by
                        rw [hst1] at hft; exact False.elim hft
                    pre_sync_clean := by
                        refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                        rw [hr1_eq']
                        rcases hearly with hst | hst
                        · exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst).2.2.2
                        · exact (hwfI.connected (by simp [HasFourTuple, hst])).window_limit
                    send_max_le_buf := fun hft => by
                        rw [hst1] at hft; exact False.elim hft }
              · exact hrows.rows j r' hsl0
            reopen_no_syn_data := hreop'
            all_syns_ws := hall_syns'
            listen_start_clean := hls'
            slot_wf := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
              · exact hwf_r1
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
                refine ⟨hend2, ⟨net, hnet,
                  by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .userClose,
                  by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .userClose,
                  fun _ => hend2, (by exact_flag hno2),
                  fun _ => Or.inr hend2, fun _ => hend2,
                  fun _ _ _ _ _ => Or.inr (Or.inr hend2),
                  fun _ _ _ _ _ _ _ => Or.inr hend2⟩, fun hrec' =>
                  closed_inc_ack_of_recoverable hR2' (hreop' nmId hn) (hls' nmId hn)
                    (hall_syns' nmId hn inc2 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend2⟩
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
                  closed_inc_ack_of_recoverable hR2' (hreop' n hn) (hls' n hn)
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
                  · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], by rw [hr1_eq']⟩
                  · exact hnb.time_wait_only j r' hsl0 hntw
                user_timeout_valid := fun j r' hsl hut_ne => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq'] at hut_ne; exact absurd rfl hut_ne
                  · exact hnb.user_timeout_valid j r' hsl0 hut_ne
                idle_positive_and_eligible := fun j r' hsl hne0 => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
                  · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
                idle_deadlines_exact := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq']) (by rw [hr1_eq']) (by rw [hr1_eq'])
                  · exact hnb.idle_deadlines_exact j r' hsl0
                rtt_min_floor := fun j r' hsl => by
                  rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
                  · rw [hr1_eq']; exact hnb.rtt_min_floor nm.row r hslI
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
                  · exact Or.inr (Or.inr (h.clock_mono hle))
                unacked_retransmit_armed := fun j r' c hact hlt => by
                  rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (h.clock_mono hle))
                  · exact Or.inr (Or.inr h)
                zwp_armed := fun j r' c b0 hact hpw hlen0 => by
                  obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
                  refine ⟨fun h => ?_, fun h => ?_⟩
                  · rcases h1 h with h0 | h0 | hrt_zwp | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (Or.inl hrt_zwp))
                    · exact Or.inr (Or.inr (Or.inr (h0.clock_mono hle)))
                  · rcases h2 h with h0 | h0 | h0
                    · exact Or.inl h0
                    · exact Or.inr (Or.inl h0)
                    · exact Or.inr (Or.inr (h0.clock_mono hle))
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
                  · rw [hr1_eq', hlive_nr] at hrst'; exact absurd rfl hrst'
                  · exact hdue.pending_reset_tracked j r' hsl0 hrst'
                pending_report_pullable := fun j r' c hact hnp => by
                  obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
                  exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
          have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
              (h ++ [.above (.call (.Close nm, data)), .up (.answer (.Taken, []))]) := by
            refine
              { kept := hkept'
                clock_inv := hclk'
                host_queue := hq'
                witness := ⟨cs', hR2', hrows', hnbdue.1, hnbdue.2⟩
                no_wire_close := by
                  rw [hhost_eq]
                  apply hrel.no_wire_close.append
                  apply NoWireClose.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl
                  all_goals (intro equal; cases equal)
                no_rtt_cleared := by
                  rw [hhost_eq]
                  apply hrel.no_rtt_cleared.append
                  apply NoRttClearLog.taggedList
                  intro tag member _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl
                  all_goals (intro equal; cases equal)
                open_first := by
                  rw [hhost_eq]
                  apply hrel.open_first.append
                  apply NoActiveOpen.taggedList
                  intro tag member _ _ _ _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                  rcases member with rfl | rfl
                  all_goals (intro equal; cases equal) }
          have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
              TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := fun hrec =>
            TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hset.1
              (fun j hj => (hset.2 j).trans (ite_eq_right hj)) hslI
              ((hset.2 nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
          refine ⟨(.Taken, []), s', es, hcall, hrel', ?_, ?_, cs', hR2', hrows', hnbdue.1, hnbdue.2, hrecs⟩
          · intro e he t0 ht0
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl <;> (cases ht0; rfl)
          · apply onTime_of_close_abort_step (sized := sized_of_quiet (by simp [es, CallsEv.sizeQuiet])) hc hreads hrows hclk' hq' hR2' hrows'
              (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
              (by change s'.clock.val ≤ t; rw [ht_eq])
              ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
              (fun n hn => by
                rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
                rcases List.mem_append.mp hn with h0 | h0
                · exact h0
                · simp [names] at h0; rw [h0]; exact hm.in_names)
              rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
              (Or.inr ⟨[.closeRequested t, .closed t .userClose],
                by rw [hinc2_proto, List.append_assoc]; rfl,
                (fun e he rx h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> cases h),
                (fun e he => by simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> rfl),
                List.cons_ne_nil _ _, hend2⟩)
            simp [es]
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
