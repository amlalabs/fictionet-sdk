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
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.Close.Abort.NoSends
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Lemmas.Close.Abort.Records.StampedSentFits
import TcpLayer.Lemmas.Close.Abort.TwExpired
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
import TcpLayer.Lemmas.Close.User.Rfc2.EndpointSnocAbortSent
import TcpLayer.Lemmas.Close.User.Rfc2.RangeFilterSnoc
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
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
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.DeviceMssSync
import TcpLayer.Lemmas.Handshake.DeviceMms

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

namespace TcpLayerTopCloseAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Phase 3, Field 3 (`call_abort`)**: complete `HostQ.Abort` proof in every
state (stale, `Closed`, `Listen`, `SynSent`, `SynReceived`, `Established`,
`FinWait1`, `FinWait2`, `Closing`, `LastAck`, `TimeWait` active & expired),
over all valid configs, arenas, memory, and keys. -/
theorem call_abort_records
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key cookieKey deviceMtu s cs l h now (.Abort nm, data) := by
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
    -- Extract the active incarnation `inc` and `RowMatchesInc` for slot `nm.row`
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
    -- Run `step_clock` + `host_abort`
    obtain ⟨now1, hsc, hnow1, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
    have hle : s.clock.val ≤ now1.val := by omega
    obtain ⟨ans, t_rows, b, hab_host, o, hrow', -, -, hmat⟩ :=
      TcpLayerTopCloseSpec.host_abort_spec mem laws.rows { s with clock := now1 } now1 nm
    have hcall := api_abort s now nm data hsc hab_host
    rw [hrow] at hrow'
    obtain rfl : o = some r := Result.ok_injective hrow'.symm
    obtain ⟨htw_true, htw_false⟩ := hmat r rfl howner
    -- Split on whether `time_wait_due` fires on an expired `TIME-WAIT` row!
    by_cases htw_due : TcpLayerTopCloseSpec.isTimeWaitDue r now1 = true
    · obtain ⟨hans_ref, hset_tw, hb_tw⟩ := htw_true htw_due
      subst hans_ref hb_tw
      obtain ⟨htw_st, htw_cond⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff r now1).mp htw_due
      exact call_abort_tw_expired now nm data hrel hreads hrows hnb hdue r hrow hgen hnow1 hcall htw_st htw_cond hset_tw
    have htw_dec : TcpLayerTopCloseSpec.isTimeWaitDue r now1 = false := by
      cases h0 : TcpLayerTopCloseSpec.isTimeWaitDue r now1 <;> simp [h0] at htw_due ⊢
    obtain ⟨res, r1, hc_ab, hset, hb, hok_ans, -⟩ := htw_false htw_dec
    obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
    rw [← hXdef] at hc_ab
    obtain ⟨res', r1', hc_ab', -, hne_ab⟩ :=
      TcpLayerTopCloseSpec.abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
    rw [hc_ab] at hc_ab'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_ab')
    obtain ⟨hres_ok, hr1_eq, hab_sends, hab_nosends⟩ := hne_ab hne_cl
    have hans_taken : ans = .Taken := hok_ans hres_ok
    subst hans_taken
    have hX := now_bump r now1
    rw [← hXdef] at hX
    have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
    have hrep_eq : r1.reports = r.reports := by rw [hr1_eq]
    have hb_eq : b = s.reports_owed := by
      rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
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
    -- Extract `net` and `EndpointTraceUntimed` for `inc`
    obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
        (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
        ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
      intro c0 e0 h0 he0 x hx
      simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h0 x hx
      · exact he0
    -- Common `SlotSome` facts for `s'`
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
    have hgen1 : r1.generation = r.generation := by rw [hr1_eq]
    have hst1 : r1.state = .Closed := by rw [hr1_eq]
    have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
    have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq]
    have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
    have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
      intro j r0 hji hid
      have hname := tcpNameId_inj hid
      exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
    -- Common `ColdMaskSound` and `SlotWf` on `r1` (independent of `r1.reset`!)
    have hcm_r1 : ColdMaskSound r1 := by
      have h0 := hrows.cold_mask_sound nm.row r hslI
      have hcd := coldMask_clear_deferred_iw r.cold_mask
      have htx_imp : coldTx r1 = true → coldTx r = true := by
        intro htx
        unfold coldTx at htx ⊢
        rw [hr1_eq] at htx
        simp only [Bool.false_and, Bool.or_false, Bool.or_eq_true] at htx ⊢
        rcases htx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · simp at h
        · exact Or.inr h
      have hrx_imp : coldRx r1 = true → coldRx r = true := by
        intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq] at hrx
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
      exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (htx_imp htx))),
        (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
    have hwf_r1 : ∀ cs' l', SlotWf laws config deviceMtu cs' l' nm.row r1 := by
      intro cs' l'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr1_eq]; exact ringWf_clear hwfI.recv_ring
      · rw [hr1_eq]; exact ringWf_clear hwfI.send_ring
      · rw [hr1_eq]; exact hwfI.recv_storage
      · rw [hr1_eq]; exact hwfI.send_storage
      · rw [hr1_eq]; exact hwfI.early_rows
      · rw [hr1_eq]; exact hwfI.sacked_rows
      · rw [hr1_eq]; exact hwfI.sack_board
      · rw [hr1_eq]
        exact TcpLayerSackInv.runs_clear_inv (runsLaw laws) r.early _ _ _ rfl
      · rw [hr1_eq]; exact hwfI.ack_delay_le
      · rw [hr1_eq]; exact hwfI.challenge_le
      · rw [hr1_eq]; exact hwfI.keep_alive_ms_ok
      · rw [hr1_eq]; exact hwfI.user_timeout_ms_ok
      · rw [hr1_eq]; exact hwfI.keep_alive_intvl_ms_ok
      · rw [hr1_eq]; exact hwfI.keep_alive_probes_ok
      · rw [hr1_eq]; exact hwfI.idle_off_iff
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · have : r1.owes = TcpLayerTopCloseSpec.resetOwes r1.reset := by rw [hr1_eq]
          rw [this]; cases r1.reset <;> rfl
        · rw [htim1]; simp [conn.Timers.NONE_eq]
        · rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1
      · intro h; rw [hst1] at h; cases h
      · intro h; rw [hst1] at h; cases h
      · rw [hr1_eq]; exact FlightSlotWf.of_cleared _ _ _ _ _ _
    -- Split on `AbortSends r.state`!
    by_cases habS : TcpLayerTopCloseSpec.AbortSends r.state
    · -- **Case B: `AbortSends r.state`** (`SynReceived`, `Established`, `FinWait1`, `FinWait2`, `CloseWait`)
      obtain ⟨w, tv, hwv, htvv, hr1_rst⟩ := hab_sends habS
      set ts_p : Bool := match r.agreed.stamps with | .On => true | .Off => false
      set ts_v : U32 := match r.agreed.stamps with | .On => tv | .Off => 0#u32
      set ts_e : U32 := 0#u32
      have hft := hasFourTuple_of_abortSends habS
      have hpair := hm.pair_eq hft
      have hnet_info := network_of_endsToPair hpair
      have hnet_eq : net = (match r.ends.network with
          | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
          | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
        rw [hnet_info.network_eq] at hnet; exact Option.some.inj hnet.symm
      set tos' : U8 := r.tos &&& 252#u8
      -- Show `UInt32.ofNat w.val = (sndState inc.agreed inc.proto).nxt`!
      have hw_eq_nxt : UInt32.ofNat w.val = (sndState inc.agreed inc.proto).nxt := by
        by_cases hgt : r.send.iss.val < r.send.max.val
        · simp only [hgt, ↓reduceIte] at hwv
          have hsnd := hm.snd_sync hft hgt
          rw [hwv, hsnd.2.2.1]
          apply UInt32.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          change (r.send.max.val % 4294967296) % 4294967296 = r.send.max.val % 4294967296
          exact Nat.mod_mod _ _
        · simp only [hgt, ↓reduceIte] at hwv
          have hwf4 := hwfI.connected hft
          have his_le : r.send.iss.val ≤ r.send.max.val := by
            have h1 := hwf4.iss_le_una; have h2 := hwf4.una_le_next; have h3 := hwf4.next_le_max; omega
          have heq_im : r.send.max.val = r.send.iss.val := by omega
          have hnosyn := (hm.unsent_syn_no_syns hft heq_im).1
          rw [hwv, sndState_init_of_ourSyns_nil inc.agreed inc.proto hnosyn]
          rfl
      -- Construct `tx` (with RFC 7323 Timestamps when negotiated) and `more` for `CallsEv.abortOwe`
      set tr1 := entries inc.log ++ [Entry.user t .abort]
      set ts_opt : Option (UInt32 × UInt32) :=
        match r.agreed.stamps with
        | .On => some (UInt32.ofNat tv.val, UInt32.ofNat ts_e.val)
        | .Off => none
      set tx := abortRstTx net inc.pair.localSocket.port inc.pair.remoteSocket.port
        (sndState inc.agreed inc.proto).nxt t ts_opt
      set more := abortRstMore net tcpEndpointConfig tr1
      have hX_eq_t : X.val = t := by
        have h1 := hc.row_now_le _ r hslI
        rw [hXdef]; split_ifs <;> omega
      have hts_val : ∀ tv0 te0, ts_opt = some (tv0, te0) →
          tv0 = (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net
            inc.pair.localSocket.port inc.pair.remoteSocket.port t := by
        intro tv0 te0 hts_eq
        cases hstmp : r.agreed.stamps with
        | Off => simp [ts_opt, hstmp] at hts_eq
        | On =>
          simp only [ts_opt, hstmp, Option.some.injEq, Prod.mk.injEq] at hts_eq
          obtain ⟨rfl, -⟩ := hts_eq
          have hoff := hrows.ts_offset_sync nm.row r hslI hft (Or.inl hstmp)
          dsimp only at hoff
          have hoff' : r.send_cold.ts_offset.val =
              tcpTsOffset key net inc.pair.localSocket.port inc.pair.remoteSocket.port % 4294967296 := by
            rw [← hnet_info.local_port, ← hnet_info.remote_port] at hoff
            cases hnw : r.ends.network with
            | V4 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
            | V6 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
          apply UInt32.toNat_inj.mp
          rw [htvv, UInt32.toNat_add, LocalConfig.tsValue]
          simp only [tcpLocalConfigOf, id, Nat.zero_add, UInt32.toNat_ofNat', hX_eq_t, hoff']
          omega
      have hts_clk : ts_opt.isSome = true →
          TsClockOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).clock 0
            (bytesSent (proj tr1)) mslMs := by
        intro hsome
        cases hstmp : r.agreed.stamps with
        | Off => simp [ts_opt, hstmp] at hsome
        | On =>
          rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
          exact tsClockOk_of_ts_sync config.receive_bytes key inc.proto (hm.ts_sync hft hstmp).2.2.2.1
      have hpl_ts : ts_opt.isSome = true →
          32 ≤ pathLimit ((tcpLocalConfigOf config.receive_bytes deviceMtu key).pathVersion net.version)
            (proj tr1) := by
        intro hsome
        rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        cases hstmp : r.agreed.stamps with
        | Off => simp [ts_opt, hstmp] at hsome
        | On =>
          have hne_ss : r.state ≠ .SynSent := by
            intro h0; rw [h0] at habS; exact habS
          have hags := hm.agreed_sync hft hne_ss
          by_cases hest : established inc.agreed inc.proto = true
          · -- an established row with Timestamps on sent a timestamped segment, which fit MMS_S
            exact pathLimit_ge_32_of_room config.receive_bytes key net inc.proto
              (tcpDeviceMms_ge_32_of_established htr_inc.events_ok hest
                (by simpa [conn.Conn.agreed, hstmp] using hags.2.2.2.1) (hags.2.2.2.2.2 hest))
              hm.path_room
          · -- a row with Timestamps agreed has the option's 12 octets within its device MSS
            -- (`device_mss_sync`): MMS_S = device MSS + 20 holds 32 octets
            have room := TcpLayerTopFrame.stamps_device_mss hm.device_mss_sync hft hstmp
            have add := TcpLayerDeviceMms.deviceMss_add_twenty r.ends.network deviceMtu
            have version : TcpLayerDeviceMms.nativeVersion r.ends.network = net.version := by
              rw [hnet_eq]
              cases r.ends.network <;> rfl
            exact pathLimit_ge_32_of_room config.receive_bytes key net inc.proto
              (by rw [← version]; omega) hm.path_room
      set es : List (CallsEv Msg) := [.abortOwe t nmId inc.pair tx more]
      set e1 : Ev Msg := .entry (.user t .abort)
      set e2 : Ev Msg := .entry (.sent tx more)
      set e3 : Ev Msg := .entry (.wire (.closed t .abort))
      set x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
      set x2 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e2 }
      set x3 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e3 }
      have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) := by
        rw [toHostLog_append]; rfl
      -- Step-by-step `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `HostReads`!
      have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true :=
        (hm.live_sync hft).1
      -- Step 1: `.user t .abort`
      obtain ⟨htr1, hno1⟩ := endpoint_snoc_abort_user (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
        htr_inc hm.no_pending_obl htr_le hlive_inc
      set inc1 := TcpLayerTopRecoverable.extendLast inc e1
      have hinc1_ent : entries inc1.log = tr1 := entries_extendLast_entry inc (.user t .abort)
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
          (tagOk_some_nonopen inc.pair (.user t .abort) (fun _ _ _ h => by cases h) rfl)
          rfl rfl (fun _ _ => trivial)
          (fun h => by rw [show inc1.toConn.proto = inc.proto from hinc1_proto, hm.not_ended] at h; cases h)
          (stateOf_same_proto_tcbs pre inc e1 _ hinc1_proto hm.not_ended
            (fun _ _ _ _ h => by dsimp [e1] at h; cases h) (fun _ _ h => by dsimp [e1] at h; cases h))
          hrows.handOffs_complete (fun u same => by cases same)
          (TcpLayerTopRecoverable.HandoffIssChange.of_eq (by rw [hinc1_proto]; rfl))
          (TcpLayerTopRecoverable.incOk_snoc_no_receive hreads hm.in_names hcs_eq x1
            (by intro rr more; simp [x1, e1, entries]) hrows.handOffs_complete hinc1_ok) hre1
      -- Step 2: `.sent tx more`
      have hends_inc := hostReads_entries_ends_match_pair hreads hm.in_names inc hinc_mem
      have hph_ne_start : phase inc.agreed inc.proto ≠ .start := by
        rw [hm.phase_eq]
        cases hst_r : r.state <;> simp [TcpLayerTopCloseSpec.AbortSends, rowPhase, hst_r] at habS ⊢
      have hports1 : ∀ pe ∈ (proj tr1).filterMap (fun ev => match ev with
            | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
            | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
            | _ => none),
          pe = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
        intro pe hpe
        rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)] at hpe
        exact hostReads_proto_ports_match_pair hreads hm.in_names inc hinc_mem hph_ne_start pe hpe
      have hlocal1 : (∀ y n, Entry.sent y n ∈ tr1 → n.localAddress = net.localAddress) ∧
          (∀ y n, Entry.received y n ∈ tr1 → n.localAddress = net.localAddress) := by
        have hnet_la : net.localAddress = inc.pair.localSocket.address := by
          rw [hnet_eq]; exact hnet_info.network_local
        refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | h0
          · rw [hnet_la]; exact ((hends_inc _ hy).1 y n rfl).2.2
          · cases h0
        · rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | h0
          · rw [hnet_la]; exact ((hends_inc _ hy).2 y n rfl).2.2
          · cases h0
      have hnl_tw := not_lastAck_of_abortSends hm habS
      have habMay := abortMayRst_of_abortSends hm habS
      have htx_def : tx = abortRstTx net inc.pair.localSocket.port inc.pair.remoteSocket.port
          (sndState inc.agreed (proj tr1)).nxt t ts_opt := by
        have hpr1 : proj tr1 = inc.proto := by
          show proj (entries inc.log ++ [Entry.user t .abort]) = proj (entries inc.log)
          rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [hpr1]
      obtain ⟨htr2, hno2⟩ := endpoint_snoc_abort_sent (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
        inc.pair.localSocket.port inc.pair.remoteSocket.port t ts_opt
        htr1 hno1
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_ended)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_awaiting_rst)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_pending_abort)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact habMay)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
            exact fun h => by rw [show proj (entries inc.log) = inc.proto from rfl, hnl_tw.1] at h; cases h.1)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
            exact fun h => by rw [show proj (entries inc.log) = inc.proto from rfl, hnl_tw.2] at h; cases h.1)
        hports1 hlocal1 hts_val hts_clk hpl_ts
      rw [← htx_def] at htr2 hno2
      have htxf := abortRstTx_fields net inc.pair.localSocket.port inc.pair.remoteSocket.port
        (sndState inc.agreed inc.proto).nxt t ts_opt
      have hrst_tx : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
      have hsyn_tx : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
      set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
      have hinc2_ent : entries inc2.log = tr1 ++ [.sent tx more] := by
        rw [entries_extendLast_entry inc1 (.sent tx more), hinc1_ent]
      have hinc2_proto : inc2.proto = inc.proto ++ [.sent tx] := by
        show proj (entries inc2.log) = proj (entries inc.log) ++ [.sent tx]
        rw [hinc2_ent, proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
      have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
      have hinc2Before : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
        ⟨net, hnet, hev2, by rw [hinc2_ent]; exact_flag htr2⟩
      have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
        intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hhost_le e he ta hta
        · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
      have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
        rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      have hcs1_eq : TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1] := by
        simp [TcpLayerTopRecoverable.csSnoc, inc1]
      have carry {suffix : List (HostEv Msg)} {tailEntries : List (Ev Msg)}
          {after : Inc Msg} {afterRecords : Nat → List (Inc Msg)}
          (extension : TcpLayerTopTimersTickReads.extendMany inc tailEntries = after)
          (afterLast : afterRecords nmId = pre ++ [after])
          (other : ∀ n, n ≠ nmId → afterRecords n = cs n)
          (noReceive : ∀ r m, Entry.received r m ∉ entries tailEntries)
          (ordinary : ∀ n x u, HostEv.conn n x ∈ suffix → x.ev ≠ .entry (.wire (.closed u .handOff)))
          (before : after.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc)) :
          after.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (hostStaleOffer ((toHostLog l) ++ suffix) afterRecords nmId after)
            (hostHandedOff ((toHostLog l) ++ suffix) afterRecords nmId after) := by
        subst after
        have length : (subLog nmId (toHostLog l)).length = TcpLayerTopRecoverable.total pre + inc.own.length := by
          have flat := congrArg List.length (hreads.1 nmId hm.in_names).ownEvents
          rw [hcs_eq] at flat
          simpa [TcpLayerTopRecoverable.total] using flat
        have frame (i n : Nat) :
            (current (afterRecords n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
            (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
          by_cases named : n = nmId
          · subst n
            rw [afterLast, hcs_eq]
            apply TcpLayerTopTimersTickReads.current_key_extendMany
            rw [← length]
            exact TcpLayerTopRecoverable.subLog_take_length_le nmId (toHostLog l) i
          · rw [other n named]
        exact TcpLayerTopRecoverable.incOk_extendOwn_no_receive hcs_eq afterLast (hreads.1 nmId hm.in_names)
          rfl rfl rfl rfl rfl noReceive hrows.handOffs_complete
          (by intro j donor x u y outside found closes paired
              rw [List.getElem?_append_right outside] at found
              exact (ordinary donor x u (List.mem_of_getElem? found) closes).elim)
          frame before
      let cs2 := TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
      let L2 := (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]
      have complete1 : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l ++ [HostEv.conn nmId x1]) := by
        apply TcpLayerTopFrameToListen.handOffsComplete_append_safe hrows.handOffs_complete
        intro n x u member same
        obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
        simp [x1, e1] at same
      have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (hostStaleOffer L2 cs2 nmId inc2) (hostHandedOff L2 cs2 nmId inc2) := by
        have result := carry (suffix := [HostEv.conn nmId x1, HostEv.conn nmId x2]) (tailEntries := [e1, e2])
          (by simp [TcpLayerTopTimersTickReads.extendMany, inc1, inc2, TcpLayerTopRecoverable.extendLast, List.append_assoc])
          (show cs2 nmId = pre ++ [inc2] by simp [cs2, TcpLayerTopRecoverable.csSnoc, inc2])
          (by intro n named; simp [cs2, TcpLayerTopRecoverable.csSnoc, named])
          (by intro rr m bad; simp [e1, e2, entries] at bad)
          (by intro donor x u member same
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with equal | equal <;> obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
                simp [x1, x2, e1, e2] at same)
          hinc2Before
        simpa only [L2, List.append_assoc, List.singleton_append] using result
      have hiss2 : (sndState inc1.agreed inc2.proto).iss = (sndState inc1.agreed inc1.proto).iss := by
        rw [hinc2_proto, hinc1_proto]
        unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [sndStep, hrst_tx]
      have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc2]) :=
        incReopens_extendLast_closeAbort hR1 hnm1 hcs1_eq hhost_le1 (by simp [e2, Ev.time, Entry.time, tx, abortRstTx])
          (fun _ _ h => by dsimp [e2] at h; cases h)
          (fun _ h => by dsimp [e2] at h; cases h)
          hiss2 hinc2_ok
      have htx_ends : ∀ lp rp la, e2.ends = some (lp, rp, la) →
          lp = inc.pair.localSocket.port ∧ rp = inc.pair.remoteSocket.port ∧ la = inc.pair.localSocket.address := by
        intro lp rp la he
        simp only [e2, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨htxf.1, htxf.2.1, by simp [more, abortRstMore, hnet_eq]; exact hnet_info.network_local⟩
      have hne2 : ended inc2.proto = false := by
        rw [hinc2_proto]; unfold ended
        rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
        have h1 : (withPrefix inc.proto).any _ = false := hm.not_ended
        simp [h1, hm.not_awaiting_rst]
      have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2])
          (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) (tcpCookieTags cookieKey) :=
        TcpLayerTopRecoverable.hostReads_snoc hR1 hnm1 hcs1_eq x2 hhost_le1
          (by simp [x2, e2, Ev.time, Entry.time, tx, abortRstTx])
          (tagOk_some_nonopen inc.pair (.sent tx more) htx_ends rfl)
          rfl rfl (fun _ _ => trivial)
          (fun h => by rw [show inc2.toConn.proto = inc2.proto from rfl, hne2] at h; cases h)
          (stateOf_snoc_abortRst_tcbs pre inc1 tx more _ hsyn_tx hrst_tx
            (by rw [hinc1_proto]; exact hm.not_ended) (by rw [hinc1_proto]; exact hm.not_awaiting_rst))
          complete1 (fun u same => by simp [x2, e2] at same)
          (TcpLayerTopRecoverable.HandoffIssChange.of_eq hiss2) hinc2_ok hre2
      -- Step 3: `.wire (.closed t .abort)`
      have htr2_le : ∀ x ∈ tr1 ++ [Entry.sent tx more], x.time ≤ t := by
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact htr_le x hx
          · exact Nat.le_refl _
        · simp [Entry.time, tx, abortRstTx]
      have hnpab2 : pendingAbort inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = true := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        exact abortRstTx_pendingAbort inc.agreed inc.proto net inc.pair.localSocket.port
          inc.pair.remoteSocket.port (sndState inc.agreed inc.proto).nxt t ts_opt hm.no_owed_rst
      have hnrst2 : awaitingRstClose (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        unfold awaitingRstClose lastRxTx
        rw [List.filter_append]
        simp [List.getLast?_append_of_ne_nil]
      have hne_tr2 : ended (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [← hinc2_ent]; exact hne2
      have hof_tx : ourFinSeq (inc.proto ++ [.sent tx]) = ourFinSeq inc.proto := by
        unfold ourFinSeq
        have htxs : txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] := by
          simp [txs, List.filterMap_append, Event.tx?]
        rw [htxs, List.find?_append]
        cases h0 : (txs inc.proto).find? _ with
        | some _ => rfl
        | none =>
          have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
            rw [htxf.2.2.2.2.1]; decide
          simp [hnf]
      have hac_tx : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
        unfold activeClose
        rw [withPrefix_snoc, List.find?_append]
        cases h0 : (withPrefix inc.proto).find? _ with
        | some _ => rfl
        | none =>
          have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
            rw [htxf.2.2.2.2.1]; decide
          simp [hnf]
      have hnl2 : lastAck inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [show proj (entries inc.log) = inc.proto from rfl]
        unfold lastAck at hnl_tw ⊢
        have hpfin : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
          unfold peerFinSeq receiveState
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          cases List.foldl (receiveStep inc.agreed) none (withPrefix inc.proto) <;> rfl
        rw [hac_tx, hof_tx, hpfin]
        exact hnl_tw.1
      have htw2 : timeWait inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [show proj (entries inc.log) = inc.proto from rfl]
        have hsnd : sndState inc.agreed (inc.proto ++ [.sent tx]) = sndState inc.agreed inc.proto := by
          unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [sndStep, hrst_tx]
        have hpfin : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
          unfold peerFinSeq receiveState
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          cases List.foldl (receiveStep inc.agreed) none (withPrefix inc.proto) <;> rfl
        unfold timeWait ourFinAcked at hnl_tw ⊢
        rw [hac_tx, hof_tx, hpfin, hsnd]
        exact hnl_tw.2
      have hvalid3 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
          (proj (tr1 ++ [Entry.sent tx more]) ++ [.closed t .abort]) := by
        apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
          (proj (tr1 ++ [Entry.sent tx more])) t .abort
          htr2.2.2.2.2.1
          (fun e he => by
            obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
            have := htr2_le en hen
            cases en with
            | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
            | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
            | _ => simp [Entry.event?] at hpr)
          hne_tr2 hnrst2 (fun _ => rfl)
          (fun hl _ => by rw [hnl2] at hl; cases hl)
          (fun htw _ => by rw [htw2] at htw; cases htw)
          (fun _ => hnpab2)
      obtain ⟨htr3, hno3⟩ := endpoint_snoc_closed_after_abort (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0
        tcpEndpointConfig inc.agreed (tr1 ++ [Entry.sent tx more]) inc.start.isReopened t
        (entries inc.log).length htr2 hno2 htr2_le hvalid3
        (by simp [tr1]) (by rw [List.getElem?_append_left (by simp [tr1])]; simp [tr1])
        (fun i ti ie hi hat => by
          have hilt : i < (tr1 ++ [Entry.sent tx more]).length := (List.getElem?_eq_some_iff.mp hat).1
          simp only [tr1, List.length_append, List.length_singleton] at hi hilt
          have heq : i = (entries inc.log).length + 1 := by omega
          subst heq; simp [tr1] at hat)
      set inc3 := TcpLayerTopRecoverable.extendLast inc2 e3
      have hinc3_ent : entries inc3.log = (tr1 ++ [.sent tx more]) ++ [.wire (.closed t .abort)] := by
        rw [entries_extendLast_entry inc2 (.wire (.closed t .abort)), hinc2_ent]
      have hinc3_proto : inc3.proto = inc2.proto ++ [.closed t .abort] := by
        show proj (entries inc3.log) = _
        rw [hinc3_ent, proj_snoc_closed, ← hinc2_ent]; rfl
      have hev3 : ∀ x ∈ inc3.own, x.Ok net := hev_snoc hev2 trivial
      have hinc3Before : inc3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
        ⟨net, hnet, hev3, by rw [hinc3_ent]; exact_flag htr3⟩
      have hhost_le2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2],
          ∀ ta, e.time = some ta → ta ≤ t := by
        intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hhost_le1 e he ta hta
        · simp [x2, e2, HostEv.time, Ev.time, Entry.time, tx, abortRstTx] at hta; omega
      have hnm2 : nmId ∈ names ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) := by
        rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm1
      have hcs2_eq : TcpLayerTopRecoverable.csSnoc
          (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2 nmId = pre ++ [inc2] := by
        simp [TcpLayerTopRecoverable.csSnoc, inc2]
      let cs3 := TcpLayerTopRecoverable.csSnoc cs2 nmId pre inc2 e3
      let L3 := L2 ++ [HostEv.conn nmId x3]
      have complete2 : TcpLayerTopFrameToListen.HandOffsComplete L2 := by
        apply TcpLayerTopFrameToListen.handOffsComplete_append_safe complete1
        intro n x u member same
        obtain ⟨_, rfl⟩ := HostEv.conn.inj (List.mem_singleton.mp member)
        simp [x2, e2] at same
      have hinc3_ok : inc3.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (hostStaleOffer L3 cs3 nmId inc3) (hostHandedOff L3 cs3 nmId inc3) := by
        have result := carry (suffix := [HostEv.conn nmId x1, HostEv.conn nmId x2, HostEv.conn nmId x3])
          (tailEntries := [e1, e2, e3])
          (by simp [TcpLayerTopTimersTickReads.extendMany, inc1, inc2, inc3, TcpLayerTopRecoverable.extendLast, List.append_assoc])
          (show cs3 nmId = pre ++ [inc3] by simp [cs3, TcpLayerTopRecoverable.csSnoc, inc3])
          (by intro n named; simp [cs3, cs2, TcpLayerTopRecoverable.csSnoc, named])
          (by intro rr m bad; simp [e1, e2, e3, entries] at bad)
          (by intro donor x u member same
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with equal | equal | equal <;> obtain ⟨_, rfl⟩ := HostEv.conn.inj equal <;>
                simp [x1, x2, x3, e1, e2, e3] at same)
          hinc3Before
        simpa only [L3, L2, List.append_assoc, List.singleton_append] using result
      have hiss3 : (sndState inc2.agreed inc3.proto).iss = (sndState inc2.agreed inc2.proto).iss := by
        rw [hinc3_proto, sndState_snoc_closed]
      have hre3 : IncReopens (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 (pre ++ [inc3]) :=
        incReopens_extendLast_closeAbort hR2 hnm2 hcs2_eq hhost_le2 rfl
          (fun _ _ h => by dsimp [e3] at h; cases h)
          (fun _ h => by dsimp [e3] at h; cases h)
          hiss3 hinc3_ok
      have hend3 : ended inc3.proto = true := by rw [hinc3_proto]; exact ended_snoc_closed _ t .abort
      set cs' := TcpLayerTopRecoverable.csSnoc
        (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2)
        nmId pre inc2 e3
      have hR3_raw := TcpLayerTopRecoverable.hostReads_snoc hR2 hnm2 hcs2_eq x3 hhost_le2 rfl
        (tagOk_some_nonopen inc.pair (.wire (.closed t .abort)) (fun _ _ _ h => by cases h) rfl)
        rfl rfl (fun _ _ => trivial)
        (fun _ => nextStart_of_closed inc2 t .abort (by decide))
        (fun p hp => by rw [stateOf_end_tcbs_empty pre inc2 e3 _ hend3] at hp; cases hp)
        complete2 (fun u same => by simp [x3, e3] at same)
        (TcpLayerTopRecoverable.HandoffIssChange.of_eq hiss3) hinc3_ok hre3
      have hR3 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
        rwa [hhost_eq, show toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) =
          ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3] by simp]
      -- `owedState` and `pendingReports`
      obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
      obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
      have host' : owedState (l ++ es) = some { ost with
          aborts := ost.aborts ++ [(nmId, .conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more)] } := by
        unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
      have hprs' : pendingReports (l ++ es) = some prs := by
        unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
      have hnd_es : NonDecreasing (l ++ es) := by
        have := nonDecreasing_insert (l := l) (m := []) (e := .abortOwe t nmId inc.pair tx more) (t := t)
          (by simpa using hc.non_decreasing) rfl
          (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
          (fun _ h => by cases h)
        simpa [es] using this
      -- `Kept`
      have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es)
          (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) := by
        obtain ⟨⟨-, -, -, -, hicmp_k, -, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
        refine ⟨⟨⟨cs', hR3⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp_k (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathLimitOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_append, hbe, tookBelow_append]; simp [tookBelow, es, CallsEv.below]; rfl
        · rw [List.flatMap_append, hab_k, tookAbove_append]
          simp [tookAbove, es, CallsEv.above, tcpReading, hnm_eq]; rfl
        · have hups : ups (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) =
              ups h ++ [.answer (.Taken, [])] := by simp only [ups, List.filterMap_append]; rfl
          have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
              (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId .taken] := by
            unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
          rw [hups, hmade]
          exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
        · have hdowns : downs (h ++ [.above (.call (.Abort nm, data)), .up (.answer (.Taken, []))]) = downs h := by
            simp only [downs, List.filterMap_append]; simp [Ev.asDown]
          have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) =
              (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
            unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [es, tcpHostForm, HostCalls.form, CallsEv.down]
          rw [hdowns, hmade]; exact hd
      -- `OwedItemMatches` for the newly owed abort `<RST>`
      have howed_item : OwedItemMatches (abortResetOwed r.ends w tos' r.hop_limit ts_p ts_v ts_e)
          (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more) := by
        unfold OwedItemMatches abortResetOwed
        dsimp only
        obtain ⟨_, _, _, _, _, _, _, hds, httl, _⟩ := hm.settings_sync
        refine {
          source := hnet_info.local_address, destination := hnet_info.remote_address, diffserv := ?_, ttl := ?_
          source_port := ?_, destination_port := ?_, sequence := ?_, acknowledgment := ?_
          flags := ?_, window := ?_, urgent := ?_, payload := ?_, options := ?_, bytes := ?_
          dont_fragment := ?_, ect := ?_, encodes := ?_
        }
        · have hds1 : diffservNow tcpEndpointConfig tr1 = diffservNow tcpEndpointConfig (entries inc.log) := by
            unfold diffservNow settingsNow
            rw [show tr1 = entries inc.log ++ [Entry.user t .abort] from rfl, Settings.read_append]; rfl
          change tos'.val / 4 = diffservNow tcpEndpointConfig tr1
          rw [hds1, hds]; exact tos_mask_div4 r.tos
        · intro v hv
          have httl1 : ttlNow tcpEndpointConfig tr1 = ttlNow tcpEndpointConfig (entries inc.log) := by
            unfold ttlNow settingsNow
            rw [show tr1 = entries inc.log ++ [Entry.user t .abort] from rfl, Settings.read_append]; rfl
          change r.hop_limit = some v at hv
          change v.val = ttlNow tcpEndpointConfig tr1
          rw [httl1, httl, hv]
        · rw [htxf.1, hnet_info.local_port]
        · rw [htxf.2.1, hnet_info.remote_port]
        · rw [htxf.2.2.1, hw_eq_nxt]
        · rw [htxf.2.2.2.1]; rfl
        · rw [htxf.2.2.2.2.1]; have : arrive.RST = 4#u8 := by rewrite [arrive.RST_eq]; rfl
          rw [this]; rfl
        · exact htxf.2.2.2.2.2.1
        · exact htxf.2.2.2.2.2.2.1
        · exact htxf.2.2.2.2.2.2.2.2
        · rw [htxf.2.2.2.2.2.2.2.1]
          cases hstmp : r.agreed.stamps <;> simp [ts_opt, ts_p, ts_v, ts_e, hstmp]
        · change WireRoundTrip.encode net tx.seg = _
          rw [hnet_eq]; rfl
        · rfl
        · change false = ((tos'.val % 4 == 2) || (tos'.val % 4 == 1))
          have h0 : tos'.val % 4 = 0 := by
            let a : BitVec 8 := r.tos.bv
            let b : BitVec 8 := (252#u8).bv
            let c : BitVec 8 := (3#u8).bv
            have h1 : (a &&& b) &&& c = 0#8 := by
              rw [BitVec.and_assoc]
              have : b &&& c = 0#8 := by decide
              rw [this, BitVec.and_zero]
            have h2 : ((a &&& b) &&& c).toNat = 0 := by rw [h1]; rfl
            rw [BitVec.toNat_and] at h2
            have hc3 : c.toNat = 3 := by decide
            rw [hc3] at h2
            have h3 : (a &&& b).toNat &&& 3 = (a &&& b).toNat % 4 := by
              simpa using (Nat.and_two_pow_sub_one_eq_mod (a &&& b).toNat 2)
            change (a &&& b).toNat % 4 = 0
            rw [← h3]; exact h2
          rw [h0]; rfl
        · have h1 := abortRstTx_encodes net inc.pair.localSocket.port inc.pair.remoteSocket.port
            (sndState inc.agreed inc.proto).nxt t ts_opt
          change Encodes net tx.seg tx.bytes at h1
          rwa [hnet_eq] at h1
      -- `nmId ∉ ost.aborts.map Prod.fst` (via `live_no_reset`!)
      have hnot_in_ab : nmId ∉ ost.aborts.map Prod.fst := by
        intro hmem
        obtain ⟨⟨n0, en0⟩, hmem0, hn0⟩ := List.mem_map.mp hmem
        dsimp only at hn0; subst hn0
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, -⟩ := hab1 nmId en0 hmem0
        by_cases hji : j = nm.row
        · subst hji
          obtain ⟨_, _, _, h1⟩ := hslj
          obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2
          obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact hne_nmId j rj hji hidj
      -- Assemble `TcpTopRel s' (l ++ es) ...`
      have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = t := by
        rw [TcpLayerTopCloseLog.latest_append, latest_single]
        change max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) t = t
        exact Nat.max_eq_right hlt
      have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
        rw [← ht_eq, hhost_eq]
        intro e he ta hta
        rw [List.mem_append] at he
        rcases he with he | he
        · exact hhost_le e he ta hta
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
          · simp [x2, e2, HostEv.time, Ev.time, Entry.time, tx, abortRstTx] at hta; omega
          · simp [x3, e3, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
      have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
        simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
      have hcs'_nm : cs' nmId = pre ++ [inc3] := by
        simp [cs', TcpLayerTopRecoverable.csSnoc, inc3]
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
              rw [hinc3_proto, hinc2_proto, ourSyns_snoc_closed]
              unfold ourSyns
              rw [show txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] by simp [txs, List.filterMap_append, Event.tx?]]
              have his : tx.seg.isSyn = false := by unfold Segment.isSyn; exact hsyn_tx
              simp [List.filter_append, List.map_append, his]
            have hps : peerSyns inc3.proto = peerSyns inc.proto := by
              rw [hinc3_proto, hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h),
                peerSyns_snoc_nonrx _ _ (fun _ h => by cases h)]
            have hrxs3 : rxs inc3.proto = rxs inc.proto := by
              rw [hinc3_proto, hinc2_proto]
              simp [rxs, List.filterMap_append, Event.rx?]
            have hcr : crossingSyns inc3.proto = crossingSyns inc.proto := by
              unfold crossingSyns; rw [hos, hrxs3]
            rw [hcr] at hnc; rw [hos, hps]
            exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
        · rw [hcs'_ne n hnn] at hc'
          exact hrows.all_syns_ws n hn0 c hc' hnc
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
        · rw [hcs'_ne n hnn] at hc'
          exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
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
            · rw [hr1_eq]; exact hXle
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
      have hq' : HostQueueInv mem laws s' (l ++ es) := by
        refine {
          owed_match := ⟨_, host', hlen, hk1, ?_, ?_, ?_⟩
          deferred_rows_sync := fun ⟨j, r', hsl, hst, hcm⟩ => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact absurd hst1 hst
            · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst, hcm⟩
          deferred_row_logged := fun j r' hsl hst hcm => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact absurd hst1 hst
            · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst hcm)
          deferred_tw_live := fun j r' hsl hst hcm => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact absurd hst1 hst
            · deferred_tw (hq.deferred_tw_live j r' hsl0 hst hcm)
          deferred_owed_imp := hq.deferred_owed_imp
          deferred_mask_bits := hq.deferred_mask_bits
          deferred_at_far := hq.deferred_at_far
          reports_owed_sound := fun hro j r' hsl => by
            rw [show s'.reports_owed = b from rfl, hb_eq] at hro
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · rw [hrep_eq]; exact hq.reports_owed_sound hro nm.row r hslI
            · exact hq.reports_owed_sound hro j r' hsl0
          advice_owed_sound := fun hao j r' hsl => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · rw [hr1_eq]; exact hq.advice_owed_sound hao nm.row r hslI
            · exact hq.advice_owed_sound hao j r' hsl0
          pending_reports_match := ⟨prs, hprs', hpnd, ?_, ?_⟩ }
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd_ab, List.nodup_singleton _, fun a ha b0 hb0 h => ?_⟩
          rw [List.mem_singleton] at hb0; subst hb0; subst h; exact hnot_in_ab ha
        · intro n0 en0 hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h0 | h0
          · obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hm0⟩ := hab1 n0 en0 h0
            have hji : j ≠ nm.row := by
              rintro rfl
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              rw [hlive_nr] at hrstj; cases hrstj
            exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hm0⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
            exact ⟨nm.row, r1, r.ends, w, tos', r.hop_limit, ts_p, ts_v, ts_e, hslotI',
              by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hr1_rst, howed_item⟩
        · intro j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst'
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
          · rw [hr1_rst] at hrst'; cases hrst'
            have hrid1 : slotRecordId nm.row r' = nmId := by
              show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
            rw [hrid1]
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), howed_item⟩
          · obtain ⟨en0, hmem0, hm0⟩ := hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'
            exact ⟨en0, List.mem_append_left _ hmem0, hm0⟩
        · intro j r' hsl
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · simp only [rowPendingReports, hrep_eq]; exact hp1 nm.row r hslI
          · exact hp1 j r' hsl0
        · intro n0 rr
          rw [hp2]
          constructor
          · rintro ⟨j, rj, hslj, hidj, hin⟩
            by_cases hji : j = nm.row
            · subst hji
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
                by simp only [rowPendingReports, hrep_eq]; exact hin⟩
            · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hin⟩
          · rintro ⟨j, r', hsl', hid', hin⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid' ⊢; rw [← hgen1]; exact hid',
                by simp only [rowPendingReports, hrep_eq] at hin; exact hin⟩
            · exact ⟨j, r', hsl0, hid', hin⟩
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
              have hp : inc3.toConn.proto = inc2.proto ++ [.closed t .abort] := hinc3_proto
              unfold nextStart
              rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rfl
            rw [hfr] at hns; cases hns
        · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
      have hinc3_eq : TcpLayerTopTimersTickReads.extendMany inc [e1, e2, e3] = inc3 := by
        simp [TcpLayerTopTimersTickReads.extendMany, inc1, inc2, inc3,
          TcpLayerTopRecoverable.extendLast, List.append_assoc]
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
          rw [hcs'_nm, hcs_eq, ← hinc3_eq]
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
      have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := (hrows.keep (complete := complete) (recipient := recipient) (floor := floor) (fun j g hnm_in => by
          have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
            rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm_in
            rcases List.mem_append.mp hnm_in with h0 | h0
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
                    rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
                retrans_limits_wf := by
                    rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
                next_rtt_default := by
                    rw [hr1_eq]; exact hrows.next_rtt_default nm.row r hslI
                syn_una_iss_sync := fun hft' => by
                    rw [hst1] at hft'; exact False.elim hft'
                ts_offset_sync := fun hft' => by
                    rw [hst1] at hft'; exact False.elim hft'
                receive_shift_sync := fun hft' => by
                    rw [hst1] at hft'; exact False.elim hft'
                pre_sync_clean := by
                    refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
                    rw [hr1_eq]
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
          by_cases hself : n = nmId ∧ c = inc3
          · obtain ⟨rfl, rfl⟩ := hself
            refine ⟨hend3, ⟨net, hnet,
              by rw [hinc3_proto]; exact owedReplies_snoc_closed _ _ t .abort,
              by rw [hinc3_proto]; exact pendingAbort_snoc_closed _ _ t .abort,
              fun _ => hend3,
              by rw [hinc3_ent]; exact (by exact_flag hno3),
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
              · subst hji
                obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                subst hidj
                rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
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
        · -- `NotBeforeInv`
          exact {
            rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
            persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
            persist_at_una := fun j r' c hact =>
              (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
            time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
            time_wait_only := fun j r' hsl hntw => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], by rw [hr1_eq]⟩
              · exact hnb.time_wait_only j r' hsl0 hntw
            user_timeout_valid := fun j r' hsl hut_ne => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
              · exact hnb.user_timeout_valid j r' hsl0 hut_ne
            idle_positive_and_eligible := fun j r' hsl hne0 => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
              · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
            idle_deadlines_exact := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
              · exact hnb.idle_deadlines_exact j r' hsl0
            rtt_min_floor := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq]; exact hnb.rtt_min_floor nm.row r hslI
              · exact hnb.rtt_min_floor j r' hsl0
            timers_wake_eq := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [htim1]; exact timers_none_wake_eq
              · exact hnb.timers_wake_eq j r' hsl0 }
        · -- `DueInv`
          refine {
            owed_conn_replies := fun j r' c hact ho =>
              owedHeld_mono (hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho) hle
            active_open_syn_due := fun j r' c hact hst hni =>
          (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
            fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
              hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
            ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
              obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨a, b, hd⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨a, b, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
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
              · rw [hr1_eq, hr1_rst]; rfl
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
          TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
        intro hrec
        obtain ⟨hcnt1, hrowsI⟩ := hset
        exact TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hcnt1
          (fun j hj => (hrowsI j).trans (ite_eq_right hj)) hslI
          ((hrowsI nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
      refine ⟨(.Taken, []), s', es, hcall, hrel', ?_, ?_, cs', hR3, hrows', hnbdue.1, hnbdue.2, hrecs⟩
      · intro e he t0 ht0
        rw [List.mem_singleton] at he; subst he; cases ht0; rfl
      · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR3 hrows'
          (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
          (by change s'.clock.val ≤ t; rw [ht_eq])
          ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
          (fun n hn => by
            rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
            rcases List.mem_append.mp hn with h0 | h0
            · exact h0
            · simp [names] at h0; rw [h0]; exact hm.in_names)
          rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
          (Or.inr ⟨[.sent tx, .closed t .abort], (by rw [hinc3_proto, hinc2_proto, List.append_assoc]; rfl),
            (fun e he rx h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> cases h),
            (fun e he => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> rfl),
            List.cons_ne_nil _ _, hend3⟩)
            (by simp [es])
    · -- **Case A: `¬ AbortSends r.state`** (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`)
      exact call_abort_no_sends now nm data hrel hreads hrows hnb hdue r r1 now1 t_rows b hrow hgen hne_cl hnow1
        htw_due hset hb hcall hgen1 hst1 htim1 hrep_eq (by rw [hab_nosends habS, hlive_nr])
        (by rw [hr1_eq]; exact hXle) (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
        ⟨by rw [hr1_eq], by rw [hr1_eq]⟩ (by rw [hr1_eq]) (by rw [hr1_eq])
        (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq]) hcm_r1 hwf_r1 habS
  · -- Stale name or `Closed` row
    exact call_abort_stale_records now nm data hrel hreads hrows hnb hdue (fun r hrow howner => by
      by_contra hne
      exact hlive ⟨r, hrow, hne, howner⟩)

end main

end TcpLayerTopCloseAbort

#print axioms TcpLayerTopCloseAbort.call_abort_records
