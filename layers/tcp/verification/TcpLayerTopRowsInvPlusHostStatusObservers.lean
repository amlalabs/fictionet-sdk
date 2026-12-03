import TcpLayerTopStreamClosed
import TcpLayerTopRowDeferredOriginNative
import TcpLayerTopRowsInvPlus
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopClosePullStep
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersAuxRfc
import TcpLayerTopHandshakeStatusSetObservers
import TcpLayerTopHandshakeStatusSetTimes
import TcpLayerTopHandshakeStatusSetRowStep

import TcpLayerTopRowReadsFrame
import TcpLayerTopRowsInvPlusHostSettingKept

/-! # TcpLayerTopRowsInvPlusHost: the observers and RowMatchesInc after a STATUS or setting entry -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

section StatusSet
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem snoc_status_or_setting_observers (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (uc : UserCall) (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc) :
    let tr' := tr ++ [.user t uc]
    proj tr' = proj tr ∧
    rtoAfter tcpEndpointConfig.rto a tr' = rtoAfter tcpEndpointConfig.rto a tr ∧
    congestionNow tr' = congestionNow tr ∧
    dupAcks a tr' = dupAcks a tr ∧
    inRecovery a tr' = inRecovery a tr ∧
    lossEpisode a tr' = lossEpisode a tr ∧
    rtoRecoveryPoint a tr' = rtoRecoveryPoint a tr ∧
    reducedThisWindow a tr' = reducedThisWindow a tr ∧
    urgentEndOffset tr' = urgentEndOffset tr ∧
    sendStream tr' = sendStream tr ∧
    receivedStream tr' = receivedStream tr ∧
    written tr' = written tr ∧
    sentNew a tr' = sentNew a tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr := by
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hp : proj (tr ++ [.user t uc]) = proj tr :=
    TcpLayerTopHandshakeUserTrace.proj_snoc_user tr t uc hnc
  have hev : (Entry.user (Message := Msg) t uc).event? = none := by
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hrto : rtoAfter tcpEndpointConfig.rto a (tr ++ [.user t uc]) =
      rtoAfter tcpEndpointConfig.rto a tr :=
    TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto a tr
      (.user t uc) hev (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)
  have hfold {α : Type} (step : α → List (Entry Msg) × Entry Msg → α) (init : α)
      (hstep : ∀ acc p, step acc (p, .user t uc) = acc) :
      (prefixes (tr ++ [.user t uc])).foldl step init = (prefixes tr).foldl step init := by
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hstep]
  have hurg : urgentEndOffset (tr ++ [.user t uc]) = urgentEndOffset tr := by
    unfold urgentEndOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl
  have hss : sendStream (tr ++ [.user t uc]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hrs : receivedStream (tr ++ [.user t uc]) = receivedStream tr := by
    unfold receivedStream; rw [List.filterMap_append, List.flatten_append]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> simp
  have hwr : written (tr ++ [.user t uc]) = written tr := by
    simp [written, hss]
  have hsn : sentNew a (tr ++ [.user t uc]) = sentNew a tr := by
    unfold sentNew; rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.user t uc]) = lastReductionOffset a tr :=
    hfold _ _ (fun _ _ => rfl)
  have hred : reducedThisWindow a (tr ++ [.user t uc]) = reducedThisWindow a tr := by
    unfold reducedThisWindow; rw [hlro, hp, hsn]
  refine ⟨hp, hrto, by simp [congestionNow, List.reverse_append],
    hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl), hfold _ _ (fun _ _ => rfl),
    hfold _ _ (fun _ _ => rfl), hred, hurg, hss, hrs, hwr, hsn,
    TcpLayerTopHandshakeStatusSet.openedPassively_snoc_status_or_setting tr t uc huc,
    TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting tr t uc huc⟩

private theorem startPrefix_snoc_user_of_ne_start_local {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall)
    (hph_snoc : phase a (proj (entries (xs ++ [Ev.entry (Entry.user t c)]))) ≠ .start) :
    startPrefix a (xs ++ [Ev.entry (Entry.user t c)]) = startPrefix a xs := by
  unfold startPrefix
  have hlen : (xs ++ [Ev.entry (Entry.user t c)]).length + 1 = (xs.length + 1) + 1 := by simp
  rw [hlen, List.range_succ, List.filter_append]
  have hlast_f : (phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take (xs.length + 1)))) == .start) = false := by
    rw [List.take_of_length_le (by simp)]
    exact beq_eq_false_iff_ne.mpr hph_snoc
  have hfc : (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries ((xs ++ [Ev.entry (Entry.user t c)]).take n))) == .start) =
      (List.range (xs.length + 1)).filter
      (fun n => phase a (proj (entries (xs.take n))) == .start) := by
    apply List.filter_congr; intro n hn
    rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp (List.mem_range.mp hn))]
  rw [hfc]
  simp only [List.filter_cons, hlast_f, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
  set flt := (List.range (xs.length + 1)).filter (fun n => phase a (proj (entries (xs.take n))) == .start)
  have hk_le : flt.getLast?.getD 0 ≤ xs.length := by
    cases hgl : flt.getLast? with
    | none => simp
    | some k => exact Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1)
  rw [List.take_append_of_le_length hk_le]

private theorem listenCarried_snoc_user_of_ne_start_local {M : Type} (a : Agreed) (xs : List (Ev M))
    (t : Nat) (c : UserCall)
    (hph_snoc : phase a (proj (entries (xs ++ [Ev.entry (Entry.user t c)]))) ≠ .start) :
    listenCarried a (xs ++ [Ev.entry (Entry.user t c)]) =
      if isListenerSetting c then listenCarried a xs ++ [Ev.entry (Entry.user t c)] else listenCarried a xs := by
  unfold listenCarried; dsimp only
  rw [startPrefix_snoc_user_of_ne_start_local a xs t c hph_snoc,
      List.drop_append_of_le_length (by unfold startPrefix; simp), List.filter_append]
  cases his : isListenerSetting c with
  | true => simp [his, List.append_assoc]
  | false => simp [his]

private theorem mem_entries_listenCarried_local {M : Type} (a : Agreed) (xs : List (Ev M)) (e : Entry M)
    (he : e ∈ entries (listenCarried a xs)) : e ∈ entries xs := by
  have hmem_ev : ∀ x ∈ listenCarried a xs, x ∈ xs := fun x hx => by
    unfold listenCarried at hx
    rcases List.mem_append.mp hx with h1 | h2
    · unfold startPrefix at h1; exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop (List.mem_filter.mp h2).1
  have hfwd : ∀ (ys : List (Ev M)), e ∈ entries ys →
      Ev.entry e ∈ ys ∨ ∃ t0 s0 er0, e = Entry.optionReset t0 s0.bytes er0 ∧ Ev.reset t0 s0 er0 ∈ ys := by
    intro ys h; induction ys with
    | nil => cases h
    | cons y rest ih =>
      cases y with
      | entry e0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inl List.mem_cons_self
        · rcases ih h' with h1 | ⟨t0, s0, er0, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t0, s0, er0, h1, List.mem_cons_of_mem _ h2⟩
      | dropped _ _ _ =>
        simp only [entries] at h
        rcases ih h with h1 | ⟨t0, s0, er0, h1, h2⟩
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr ⟨t0, s0, er0, h1, List.mem_cons_of_mem _ h2⟩
      | reset t0 s0 er0 =>
        simp only [entries, List.mem_cons] at h
        rcases h with rfl | h'
        · exact Or.inr ⟨t0, s0, er0, rfl, List.mem_cons_self⟩
        · rcases ih h' with h1 | ⟨t1, s1, er1, h1, h2⟩
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr ⟨t1, s1, er1, h1, List.mem_cons_of_mem _ h2⟩
  have hback : ∀ (ys : List (Ev M)),
      (Ev.entry e ∈ ys ∨ ∃ t0 s0 er0, e = Entry.optionReset t0 s0.bytes er0 ∧ Ev.reset t0 s0 er0 ∈ ys) →
      e ∈ entries ys := by
    intro ys h; induction ys with
    | nil => rcases h with h1 | ⟨_, _, _, _, h2⟩ <;> cases ‹_ ∈ []›
    | cons y rest ih =>
      rcases h with h1 | ⟨t0, s0, er0, rfl, h2⟩
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact List.mem_cons_self
        · cases y <;> simp only [entries] <;> first | exact List.mem_cons_of_mem _ (ih (Or.inl h1')) | exact ih (Or.inl h1')
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_cons_self
        · cases y <;> simp only [entries] <;> first | exact List.mem_cons_of_mem _ (ih (Or.inr ⟨t0, s0, er0, rfl, h2'⟩)) | exact ih (Or.inr ⟨t0, s0, er0, rfl, h2'⟩)
  exact hback xs ((hfwd _ he).imp (hmem_ev _) (fun ⟨t0, s0, er0, h1, h2⟩ => ⟨t0, s0, er0, h1, hmem_ev _ h2⟩))

private theorem rmi_snoc_status_or_setting_cong {l : List (CallsEv Msg)} {i : Usize}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc) :
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
    HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
    rowCongestionHistory row' inc' := by
  intro inc' hft hest
  have hpres := hstep.preserves
  have hst : row'.state = row.state := hpres.state
  have hent : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, _, _, _, _, hlep, _, _, _, _, _, _, _, _, _⟩ :=
    snoc_status_or_setting_observers inc.agreed (entries inc.log) t uc huc
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
    congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer })
      hpres.send_cold
  rw [hproto] at hest
  have before := (hrm.cong_sync (hst ▸ hft) hest).2.2.2.2.2.2.2.2.2.2.2
  unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at before ⊢
  obtain ⟨c12, c13, c14⟩ := before
  have hrep_hist : rowRepairHistory row' inc' :=
    TcpLayerTopInv.rowRepairHistory_append [Entry.user t uc] c14 hent rfl
      (le_of_eq (by rw [hpres.congestion])) (le_of_eq (by rw [hpres.congestion]))
      (Or.inl (by rw [hpres.congestion]))
      (by rw [hpres.send]) (by rw [hpres.send]) (by rw [hst]; exact id)
      (fun j x m hj => by cases j <;> simp at hj)
      (fun j t' cv pc hj => by cases j <;> simp at hj)
  rw [hent]
  refine ⟨(by
    rw [hlep, hpres.send]
    change match (lossEpisode inc.agreed (entries inc.log)).2 with
      | none => row'.send_cold.prev_loss_end = 0#u64
      | some w => _
    rw [hsc]; exact c12), ?_, hrep_hist⟩
  intro tr idx s0 n0 hidx hget hss y hy1 hy2 hocc hstay caSum
  dsimp only [tr] at hidx hget hss hstay
  have hilt : idx < (entries inc.log).length :=
    TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
  rw [List.getElem?_append_left hilt] at hget
  rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hss
  rw [hpres.send] at hy1 hy2
  have h13 := c13 idx s0 n0 hilt hget hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay)
  have hca_eq : caSum =
      (((List.range (entries inc.log).length).filter
          (fun k => idx < k ∧ k ≤ (entries inc.log).length - 1)).map
        fun k => match (entries inc.log)[k]?, congestionNow ((entries inc.log).take k) with
          | some (Entry.congestion _ c), some pc =>
            if cubicOn ((entries inc.log).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
               caGrowth inc.agreed ((entries inc.log).take k) = true
            then c.cwnd - pc.cwnd else 0
          | _, _ => 0).sum := by
    dsimp only [caSum, tr, inc']
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
        List.map_append, List.sum_append]
    have hcond_last : decide (idx < (entries inc.log).length ∧
        (entries inc.log).length ≤ (entries inc.log).length + 1 - 1) = true := by simp; omega
    have hget_last : (entries inc.log ++ [Entry.user t uc])[(entries inc.log).length]? =
        some (Entry.user t uc) := by simp
    simp only [List.filter_cons, hcond_last, ↓reduceIte, List.filter_nil, List.map_cons,
      List.map_nil, hget_last, List.sum_cons, List.sum_nil, Nat.add_zero]
    have hfeq : (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length + 1 - 1)) =
        (List.range (entries inc.log).length).filter
          (fun k => decide (idx < k ∧ k ≤ (entries inc.log).length - 1)) := by
      apply List.filter_congr; intro k hk
      have hklt := List.mem_range.mp hk
      simp only [decide_eq_decide]; omega
    rw [hfeq]
    congr 1
    apply List.map_congr_left; intro k hk
    have hklt := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left hklt, List.take_append_of_le_length (Nat.le_of_lt hklt)]
    cases (entries inc.log)[k]? with
    | none => rfl
    | some ek => cases ek <;> rfl
  rw [hca_eq, show maxSmssInRange tr idx (tr.length - 1) = maxSmssInRange (entries inc.log) idx ((entries inc.log).length - 1) from
    TcpLayerTopHandshakeStatusSet.maxSmssInRange_snoc_user_pub _ _ _ idx hilt, hpres.congestion]
  exact h13

theorem rmi_snoc_status_or_setting
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s i row)
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hstep : TcpLayerTopHandshakeStatusSet.RowStepOk row row' t)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (huc : TcpLayerTopHandshakeUserTrace.IsStatusOrSetting uc)
    (hno' : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.user t uc]) inc.start.isReopened)
    (hset_new : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc.log ++ [.user t uc]) row')
    (hreads_new : TcpLayerTopHandshakeStatusSet.SettingsReads (entries inc.log ++ [.user t uc]) row')
    (hinc_time_le : ∀ e ∈ entries inc.log, e.time ≤ t) :
    let nm := slotRecordId i row
    let ev : CallsEv Msg := .host (.conn nm ⟨none, none, .entry (.user t uc)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.user t uc)] }
    RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' := by
  intro nm ev inc'
  have hpres := hstep.preserves
  have hst : row'.state = row.state := hpres.state
  have hnc : uc ≠ .close := TcpLayerTopHandshakeStatusSet.ne_close_of_isStatusOrSetting huc
  have hent : entries inc'.log = entries inc.log ++ [.user t uc] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
    rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.entries_snoc_entry]; rfl
  obtain ⟨hp, hrto, hcong, hdup, hinr, hlep, hrrp, hred, hurg, hss, hrs, hwr, hsn, hop, hlis⟩ :=
    snoc_status_or_setting_observers inc.agreed (entries inc.log) t uc huc
  have hproto : inc'.proto = inc.proto := by
    change proj (entries inc'.log) = proj (entries inc.log); rw [hent, hp]
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [.conn nm ⟨none, none, .entry (.user t uc)⟩] := by
    rw [toHostLog_append]; rfl
  have haw : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    rw [hthl]
    exact TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm (toHostLog l)
      ⟨none, none, .entry (.user t uc)⟩
      (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl)
  have hnot_open : ∀ t0 la, (Ev.entry (Message := Msg) (.user t uc)) ≠ .entry (.user t0 (.openPassive la)) := by
    intro t0 la h0; cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> cases h0
  have hsc : row'.send_cold = { row.send_cold with active_ts_offer := row'.send_cold.active_ts_offer } :=
    congrArg (fun cold : conn.SendCold => { cold with active_ts_offer := row'.send_cold.active_ts_offer })
      hpres.send_cold
  have hlive' : connectionLive inc.agreed (entries inc'.log) inc.start.isReopened =
      connectionLive inc.agreed (entries inc.log) inc.start.isReopened := by
    unfold connectionLive; rw [hent, hp]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.openCall] at huc ⊢
  have habort' : (entries inc'.log).any Entry.abortCall = (entries inc.log).any Entry.abortCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.abortCall] at huc ⊢
  have hclose' : (entries inc'.log).any Entry.closeCall = (entries inc.log).any Entry.closeCall := by
    rw [hent]; simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting, Entry.closeCall] at huc ⊢
  have hlastSend (y : UInt32) : lastSend tcpEndpointConfig.rto inc.agreed (entries inc'.log) y =
      lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log) y := by
    rw [hent]; unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hquiet_e : TcpLayerTopRowRecovery.Quiet (Entry.user (Message := Msg) t uc) :=
    ⟨Or.inl (by cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc <;> rfl),
     fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have hmem_proto_time : ∀ e ∈ inc.proto, e.time ≤ t := by
    intro e he
    obtain ⟨ent, hent_mem, hent_eq⟩ := List.mem_filterMap.1 he
    have het : ent.time = e.time := by
      cases ent with
      | sent x _ => cases hent_eq; rfl
      | received x _ => cases hent_eq; rfl
      | wire ev0 => cases ev0 <;> cases hent_eq <;> rfl
      | user _ c => cases c <;> cases hent_eq; rfl
      | _ => cases hent_eq
    rw [← het]; exact hinc_time_le ent hent_mem
  refine
    { hrm with
      in_names := by rw [hthl, TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hrm.in_names
      not_ended := by rw [hproto]; exact hrm.not_ended
      not_awaiting_rst := by rw [hproto]; exact hrm.not_awaiting_rst
      not_pending_abort := by rw [hproto]; exact hrm.not_pending_abort
      no_abort_call := by rw [habort']; exact hrm.no_abort_call
      no_pending_obl := by show NoPendingEndpointObligations _ inc.agreed (entries inc'.log) _; rw [hent]; exact hno'
      sent_le_now := fun t0 ht0 => by
        rw [hproto]
        have h1 := hrm.sent_le_now t0 (Nat.le_trans hnow_ge ht0)
        have h2 := hrm.sent_le_now row'.now.val hnow_ge
        exact h1.trans h2.symm
      listening_eq := by rw [hent, hlis, hst]; exact hrm.listening_eq
      no_owed_rst := fun o => by rw [hproto]; exact hrm.no_owed_rst o
      agreed_scaling_sync := fun hft hns => by rw [hproto, hpres.agreed]; exact hrm.agreed_scaling_sync (hst ▸ hft) (hst ▸ hns)
      agreed_sack_sync := fun hft hns htw => by
        rw [hproto, hpres.agreed]; exact hrm.agreed_sack_sync (hst ▸ hft) (hst ▸ hns) (hst ▸ htw)
      repair_sack_sync := fun hft => by
        rw [hpres.congestion, hpres.agreed]
        exact hrm.repair_sack_sync (hst ▸ hft)
      live_sync := fun hft => by
        rw [hlive', show listens inc'.log = listens inc.log by
          show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = _
          rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; rfl, hst]
        exact hrm.live_sync (hst ▸ hft)
      state_sync := fun hft => by rw [hproto, hst]; exact hrm.state_sync (hst ▸ hft)
      fin_called_iff := fun hft => by rw [hclose', hpres.send]; exact hrm.fin_called_iff (hst ▸ hft)
      fin_in_closing := fun hcl => by rw [hpres.send]; exact hrm.fin_in_closing (by rw [hst] at hcl; exact hcl)
      fin_sent_iff := fun hft => by rw [hproto, hpres.send]; exact hrm.fin_sent_iff (hst ▸ hft)
      phase_eq := by unfold rowPhase; rw [hproto, hst, hpres.send]; exact hrm.phase_eq
      pair_eq := fun hft => by rw [hpres.ends]; exact hrm.pair_eq (hst ▸ hft)
      listen_sync := fun hli => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hrm.listen_sync (hst ▸ hli)
        refine ⟨by show listens (inc.carried ++ (inc.own ++ [.entry (.user t uc)])) = true
                   rw [← List.append_assoc, TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact a1,
          by rw [hent, hlis]; exact a2, by rw [hproto]; exact a3, by rw [haw, hpres.bound, hpres.ends]; exact a4,
          fun e he => by
            rw [hent, List.mem_append, List.mem_singleton] at he
            rcases he with he | rfl
            · rw [hpres.bound]; exact a5 e he
            · cases uc <;> simp [TcpLayerTopHandshakeUserTrace.IsStatusOrSetting, UserCall.isSetting] at huc ⊢,
          fun x hx => by
            rw [hthl, TcpLayerTopHandshakeHostLog.subLog_snoc_eq] at hx
            have hlen_snoc : (subLog nm (toHostLog l) ++ [Tagged.mk none none (Ev.entry (Entry.user t uc))]).length - inc'.own.length =
                (subLog nm (toHostLog l)).length - inc.own.length := by simp [inc']
            rw [hlen_snoc] at hx
            by_cases hle : (subLog nm (toHostLog l)).length - inc.own.length ≤ (subLog nm (toHostLog l)).length
            · rw [List.drop_append_of_le_length hle, List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact a6 x hx
              · rfl
            · omega⟩
      syn_sent_syns := fun hss s0 hs0 => by
        rw [hproto] at hs0
        have hft : HasFourTuple row.state := by simp [HasFourTuple, hst ▸ hss]
        have hwf := (hRows.slot_wf i row hslot).connected hft
        have hiss_le : row.send.iss.val ≤ row.send.max.val := Nat.le_trans hwf.iss_le_una (Nat.le_trans hwf.una_le_next hwf.next_le_max)
        have hne_max : row.send.max.val ≠ row.send.iss.val := fun heq => by
          have hempty := (hrm.unsent_syn_no_syns hft heq).1
          rw [hempty] at hs0; cases hs0
        have hlt : row'.send.iss < row'.send.max := by
          change row'.send.iss.val < row'.send.max.val; rw [hpres.send]
          exact Nat.lt_of_le_of_ne hiss_le (Ne.symm hne_max)
        obtain ⟨hot, hecn⟩ := hstep.syn_opts_ok
          ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inl ⟨hss, hlt⟩))
        rw [hpres.agreed, hot, hecn, hpres.recv_buffer]
        exact hrm.syn_sent_syns (hst ▸ hss) s0 hs0
      syn_recv_passive := fun hsr => by rw [hproto, hpres.opened, hpres.reopen]; exact hrm.syn_recv_passive (hst ▸ hsr)
      syn_recv_reopened := fun hsr hre => by rw [hpres.reopen]; exact hrm.syn_recv_reopened (hst ▸ hsr) hre
      syn_recv_not_resumed := fun hsr => hrm.syn_recv_not_resumed (hst ▸ hsr)
      syn_recv_crossing_offer := by
        rw [hproto]
        have hcross : row'.send_cold.crossing = row.send_cold.crossing := by
          rw [hsc]
        intro hsr hcr
        have hoff := (hstep.syn_opts_ok
          ((TcpLayerUser.connSynOfferUnsettled_iff _).mpr (.inr ⟨hsr, hcr⟩))).1
        exact TcpLayerTopInv.synRecvCrossingOffer_of_same hrm.syn_recv_crossing_offer hst hcross
          hoff rfl hsr hcr
      syn_recv_listen_carried := fun hsr hop' hftw => by
        have hsr0 : row.state = .SynReceived := hst ▸ hsr
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hrm.syn_recv_listen_carried hsr0 (hpres.opened ▸ hop') (hpres.reopen ▸ hftw)
        have haw' : awaitsAt nm (toHostLog (l ++ [ev])) =
            some ⟨boundToAddr row'.bound, UInt16.ofNat row'.ends.local_port.val, none⟩ := by
          rw [haw, hpres.bound, hpres.ends]; exact b5
        have hloc_back : ∀ (net0 : Network), (∀ a, boundToAddr row'.bound = some a → net0.localAddress = a) →
            ∀ a, boundToAddr row.bound = some a → net0.localAddress = a := by
          intro net0 hloc a ha; exact hloc a (by rw [hpres.bound]; exact ha)
        have hinc'_log_eq : inc'.log = inc.log ++ [Ev.entry (Entry.user t uc)] := by
          simp [Conn.log, inc', List.append_assoc]
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [Ev.entry (Entry.user t uc)]))) ≠ .start := by
          rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, hp]
          change phase inc.agreed inc.proto ≠ .start
          rw [hrm.phase_eq]; simp [rowPhase, hsr0]
        have hlc_eq : listenCarried inc'.agreed inc'.log =
            if isListenerSetting uc then listenCarried inc.agreed inc.log ++ [Ev.entry (Entry.user t uc)]
            else listenCarried inc.agreed inc.log := by
          change listenCarried inc.agreed inc'.log = _
          rw [hinc'_log_eq]
          exact listenCarried_snoc_user_of_ne_start_local inc.agreed inc.log t uc hph_snoc
        cases hls : isListenerSetting uc with
        | false =>
          simp only [hls, Bool.false_eq_true, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          exact ⟨b1, b2, b3, b4, haw', fun e he => by rw [hpres.bound]; exact b6 e he,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)⟩
        | true =>
          simp only [hls, ↓reduceIte] at hlc_eq
          rw [hlc_eq]
          have hne_stat : uc ≠ .status := fun h => by rw [h] at hls; cases hls
          refine ⟨b1,
            by rw [TcpLayerTopHandshakeStatusSet.listens_snoc_status_or_setting _ t uc huc]; exact b2,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeStatusSet.listening_snoc_status_or_setting _ t uc huc]; exact b3,
            by rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, TcpLayerTopHandshakeUserTrace.proj_snoc_user _ t uc hnc]; exact b4,
            haw',
            fun e he => by
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry, List.mem_append, List.mem_singleton] at he
              rcases he with hold | rfl
              · rw [hpres.bound]; exact b6 e hold
              · cases uc <;> simp only [isListenerSetting] at hls <;> first | exact Bool.noConfusion hls | rfl,
            fun Secret cfgOf secret net0 a0 timestamps hv0 hloc => by
              obtain ⟨het0, hno0⟩ := b7 Secret cfgOf secret net0 a0 timestamps hv0 (hloc_back net0 hloc)
              rw [TcpLayerTopHandshakeStatusSet.entries_snoc_entry]
              exact TcpLayerTopHandshakeUserTrace.endpointTraceUntimed_and_noPending_snoc_status_or_setting
                cfgOf secret net0 0 tcpEndpointConfig a0 (entries (listenCarried inc.agreed inc.log)) false t uc
                het0 hno0 (fun e he => hinc_time_le e (mem_entries_listenCarried_local inc.agreed inc.log e he)) huc (fun h => absurd h hne_stat)⟩
      snd_sync := fun hft hlt => by
        rw [hproto, hst, hpres.send, hpres.recv]; exact hrm.snd_sync (hst ▸ hft) (hpres.send ▸ hlt)
      unsent_syn_no_syns := fun hft hmax => by
        rw [hproto, hpres.send, hpres.recv]; exact hrm.unsent_syn_no_syns (hst ▸ hft) (hpres.send ▸ hmax)
      rcv_sync := fun hft hns => by
        rw [hproto]
        simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using hrm.rcv_sync (hst ▸ hft) (hst ▸ hns)
      rx_ack_window_sync := fun hft => by rw [hproto, hstep.has_rx_ack, hstep.last_rx_ack]; exact hrm.rx_ack_window_sync (hst ▸ hft)
      rx_urgent_sync := fun hft hns hnf => by
        rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold]
        exact hrm.rx_urgent_sync (hst ▸ hft) (hst ▸ hns) (hpres.recv ▸ hnf)
      ts_sync := fun hft hst_on => by
        obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hrm.ts_sync (hst ▸ hft) (hpres.agreed ▸ hst_on)
        have htsb : row'.send_cold.ts_bytes = row.send_cold.ts_bytes := by rw [hsc]
        have htsba : row'.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at := by rw [hsc]
        refine ⟨by rw [hproto, hst]; exact p1,
          by rw [htsb]; exact p2,
          by rw [htsba]; exact Nat.le_trans p3 hnow_ge,
          by rw [hproto]; exact p4,
          by rw [hproto, htsb, htsba]; exact p5,
          by rw [hproto, htsba]; exact p6,
          fun tc htc => ?_⟩
        rw [hproto] at htc
        obtain ⟨q1, q2, q3, q4, q5, q6⟩ := p7 tc htc
        refine ⟨by rw [hpres.ts_recent]; exact q1, by rw [hpres.last_ack_sent]; exact q2,
          by rw [hpres.recv_cold]; exact q3,
          fun hv => by
            have hrp : row'.recv_cold = row.recv_cold := hpres.recv_cold
            rw [hrp]; exact Nat.le_trans (q4 hv) (Nat.sub_le_sub_right hnow_ge _),
          by rw [hpres.last_ack_sent, hpres.recv]; exact q5,
          by rw [hpres.last_ack_sent, hpres.recv]; exact q6⟩
      agreed_sync := fun hft hns => by rw [hproto, hpres.agreed, hpres.ends]; exact hrm.agreed_sync (hst ▸ hft) (hst ▸ hns)
      our_syns_ws := fun hcr => by rw [hproto] at hcr ⊢; exact hrm.our_syns_ws hcr
      syn_unacked_syn_acks := fun hft hu hns hcr => by
        rw [hproto] at hcr ⊢; rw [hpres.agreed]; exact hrm.syn_unacked_syn_acks (hst ▸ hft) (hpres.send ▸ hu) (hst ▸ hns) hcr
      owed_sync := fun hft => by rw [hproto, hpres.ack_owed, hpres.recv, hpres.send]; exact hrm.owed_sync (hst ▸ hft)
      receive_mss_ok := fun hft => by rw [hpres.agreed]; exact hrm.receive_mss_ok (hst ▸ hft)
      path_room := fun e he => by rw [hproto] at he; exact hrm.path_room e he
      early_fin_below_edge := fun hft hrf => by
        simpa only [hpres.recv, hpres.recv_cold, hst] using
          hrm.early_fin_below_edge (hst ▸ hft) (hpres.recv ▸ hrf)
      syn_sent_edge := fun hss => by
        rw [hpres.recv]; exact hrm.syn_sent_edge (hst ▸ hss)
      syn_ack_ts_stamps := TcpLayerTopInv.syn_ack_ts_stamps_of_same hrm hst (by rw [hpres.agreed]) (by rw [hproto])
      syn_ack_ts_offer := syn_ack_ts_offer_of_append hrm hst (by rw [hpres.agreed]) (by rw [hpres.send])
        (by rw [hpres.send]) (by rw [hproto]) (by rw [hproto]) ⟨_, hent⟩
      stream_closed := hrm.stream_closed.append_eq rfl hent
          (by intro e he; rw [List.mem_singleton] at he; subst he; trivial)
      unacked_rx_le := unackedRxLe_congr hrm.unacked_rx_le hst (by rw [hpres.recv]) (by rw [hpres.recv]) rfl hproto
      syn_unacked_fin_sent := fun hft hu hfw => by rw [hpres.send]; exact hrm.syn_unacked_fin_sent (hst ▸ hft) (hpres.send ▸ hu) (hst ▸ hfw)
      syn_unacked_no_text := fun hft hu hfw => by rw [hpres.send_buffer]; exact hrm.syn_unacked_no_text (hst ▸ hft) (hpres.send ▸ hu) (hst ▸ hfw)
      syn_ack_peer_sync := fun hft hst' hu => by rw [hproto, hpres.recv]; exact hrm.syn_ack_peer_sync (hst ▸ hft) (hst ▸ hst') (hpres.send ▸ hu)
      ecn_setup_syn_ack := fun hft hecn hu => by rw [hproto]; exact hrm.ecn_setup_syn_ack (hst ▸ hft) (hpres.agreed ▸ hecn) (hpres.send ▸ hu)
      early_above_next := fun hft => by rw [hpres.early, hpres.recv]; exact hrm.early_above_next (hst ▸ hft)
      kept_fin_backed := fun hft => by
        simpa only [keptPeerFin, hpres.recv, hpres.recv_cold, hpres.early] using hrm.kept_fin_backed (hst ▸ hft)
      rx_urgent_floor := fun hft hns hnf => by
        rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold]
        exact hrm.rx_urgent_floor (hst ▸ hft) (hst ▸ hns) (hpres.recv ▸ hnf)
      crossing_offers := fun hft hest hcr hns => by
        rw [hproto] at hest hcr hns ⊢; rw [hpres.agreed]
        exact hrm.crossing_offers (hst ▸ hft) hest hcr hns
      cubic_sync := fun four notTimeWait active => by
        obtain ⟨epoch, algorithm⟩ := hpres.active_cubic active
        rw [epoch] at active
        rw [show inc'.agreed = inc.agreed from rfl, hproto, hent,
          cubicCaBounds_snoc_quiet _ _ (.user t uc)
            (fun _ _ eq => by cases eq) (fun _ _ eq => by cases eq) (fun _ eq => by cases eq),
          epoch, algorithm, hpres.congestion, hpres.send]
        exact hrm.cubic_sync (hst ▸ four) (hst ▸ notTimeWait) active
      cong_sync := fun hft hest => by
        have hhist := rmi_snoc_status_or_setting_cong hrm hstep huc hft hest
        rw [hproto] at hest
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, _⟩ := hrm.cong_sync (hst ▸ hft) hest
        rw [hent, hproto]
        refine ⟨by rw [hcong, hpres.congestion]; exact c1,
          by rw [hpres.agreed, hpres.congestion]; exact c2,
          by rw [hpres.congestion, hpres.ends, hpres.agreed]; exact c3,
          by rw [hdup, hpres.congestion]; exact c4,
          by rw [hdup, hpres.congestion]; exact c5,
          by rw [hinr, hlep, hpres.congestion]; exact c6,
          by rw [hinr, hlep]; exact c7,
          ?_, by rw [hrrp, hpres.send, hpres.congestion]; exact c9,
          by rw [hstep.has_rx_ack]; exact c10,
          by rw [hstep.last_rx_ack]; exact c11, hhist⟩
        intro ep hep
        rw [hlep] at hep
        obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 ep hep
        rw [hpres.send, hpres.congestion, hsc]
        exact ⟨e1, e2, e3, e4, e5, TcpLayerTopInv.round_part_append (es := [Entry.user t uc])
          (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
          e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
      ecn_sync := fun hft => by
        obtain ⟨e1, e2, e3, e4, e5, e6, e7, e9, e10⟩ := hrm.ecn_sync (hst ▸ hft)
        rw [hproto, hent, hred, hpres.agreed, hstep.ecn_ece, hstep.ecn_cwr, hstep.ecn_red, hstep.ecn_th,
          hpres.send, hpres.timer_retx]
        refine ⟨e1, e2, e3, e4, e5, e6, e7,
          (fun hnt idx x m hget hpr hece helig hred0 c hcn hcw hno => by
            have hilt : idx < (entries inc.log).length :=
              TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
            rw [List.getElem?_append_left hilt] at hget
            rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at helig hred0 hcn
            have hno0 : ∀ j, idx < j → j < (entries inc.log).length → ∀ e', (entries inc.log)[j]? = some e' →
                (e'.ecnHoldExpiry? = none) := by
              intro j hij hjl e' hgj
              exact hno j hij (by simp; omega) e' (by rw [List.getElem?_append_left hjl]; exact hgj)
            have hres := e9 (hst ▸ hnt) idx x m hget hpr hece helig hred0 c hcn hcw hno0
            rw [TcpLayerTopHandshakeUserTrace.rtoAtReaction_snoc_user _ _ _ _ _ hilt]
            exact hres),
          TcpLayerTopInv.reductionWindow_keep e10
            (by unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]; rfl)
            hsn rfl rfl rfl rfl rfl
            (fun g => g.imp (fun h => h) (fun h => by rwa [hst] at h)) rfl⟩
      urgent_sync := fun hft => by rw [hent, hurg, hproto, hsc, hpres.send]; exact hrm.urgent_sync (hst ▸ hft)
      settings_sync := by
        rw [hent]
        exact ⟨hset_new.1, hset_new.2.1, hset_new.2.2.1, hset_new.2.2.2.1, hset_new.2.2.2.2.1,
          hset_new.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.1, hset_new.2.2.2.2.2.2.2.2,
          by rw [hop, hpres.opened]; exact hrm.settings_sync.2.2.2.2.2.2.2.2.2⟩
      settings_reads := by rw [hent]; exact hreads_new
      alive_sync := fun hft => by
        obtain ⟨a1, a2, a3, a4⟩ := hrm.alive_sync (hst ▸ hft)
        rw [hproto]
        refine ⟨Nat.le_trans hstep.probes_le a1, fun hon => ⟨?_, ?_, ?_⟩,
          fun live => by rw [hpres.send, hstep.probe_ans_eq]; exact a3 (hst ▸ live),
          fun live t0 ht0 => (congrArg UScalar.val hpres.last_keep_alive).trans
            (a4 (hst ▸ live) t0 ht0)⟩
        · intro r hr
          rcases hstep.last_heard_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle
          · rw [heq]; exact (a2 hon0).1 r hr
        · intro r hr
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · exact Nat.le_trans (hmem_proto_time (.received r) (TcpLayerTopHandshakeStatusSet.mem_rxs_event (List.mem_filter.mp hr).1)) hle
          · rw [heq]; exact (a2 hon0).2.1 r hr
        · intro t0 ht0
          rcases hstep.ka_from_ok hon with hle | ⟨hon0, heq⟩
          · obtain ⟨x, hx, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
            rw [← hxt]; exact Nat.le_trans (hmem_proto_time (.sent x) hx) hle
          · rw [heq]; exact (a2 hon0).2.2 t0 ht0
      ack_owed_read := fun hft hns hao h0 hno => by
        rw [hpres.ack_owed] at hao
        rw [hproto] at h0 hno
        rw [hent]
        exact readSinceAck_append (by simp [AckSend]) (hrm.ack_owed_read (hst ▸ hft) (hst ▸ hns) hao h0 hno)
      ack_allowance_sync := fun hft hns => by
        dsimp only [OfferOpens]
        rw [hproto, hpres.recv, hpres.ack_owed, hpres.agreed, hpres.recv_buffer]
        exact hrm.ack_allowance_sync (hst ▸ hft) (hst ▸ hns)
      ack_timer_unacked := fun hft hns hne => by
        rw [hpres.recv]; exact hrm.ack_timer_unacked (hst ▸ hft) (hst ▸ hns) (hpres.timer_ack ▸ hne)
      syn_probe_unanswered := fun hft hu => by
        rw [hstep.probe_ans_eq]; exact hrm.syn_probe_unanswered (hst ▸ hft) (hpres.send ▸ hu)
      tw_una_max := fun htw => by rw [hpres.send]; exact hrm.tw_una_max (hst ▸ htw)
      tw_probe_clear := fun htw => hstep.probe_clear (hrm.tw_probe_clear (hst ▸ htw))
      tw_retransmit_clear := fun htw => by rw [hpres.timer_retx]; exact hrm.tw_retransmit_clear (hst ▸ htw)
      probe_at_sync := by
        rw [hproto]
        exact TcpLayerTopFrame.probeAt_keep hrm.probe_at_sync hst hpres.retrans_probe_at
          (by rw [hpres.send]) (le_of_eq (by rw [hpres.send])) id
      retrans_sync := fun hft hlt => by
        have hft0 : HasFourTuple row.state := hst ▸ hft
        have hlt0 : row.send.una.val < row.send.max.val := hpres.send ▸ hlt
        obtain ⟨r1, r2, r3, r4⟩ := hrm.retrans_sync hft0 hlt0
        have hwf_i := (hRows.slot_wf i row hslot).connected hft0
        have := hwf_i.iss_le_una
        have := hwf_i.una_le_next
        have := hwf_i.next_le_max
        obtain ⟨hs_iss, hs_una, hs_nxt, _, _, _⟩ := hrm.snd_sync hft0 (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          TcpLayerTopFrame.outstanding_una_of _ _ _ (by rw [hs_iss]; rfl) hs_una hs_nxt hlt0 (span_of_room hwf_i.send_room)
        rw [hent, hpres.send]
        have hst_eq : stalledSince inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold stalledSince
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        have hpr_eq : probeTransmissions inc.agreed (entries inc.log ++ [.user t uc]) (UInt32.ofNat row.send.una.val) =
            probeTransmissions inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) := by
          unfold probeTransmissions
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only
          have hp0 : proj (entries inc.log ++ [.user t uc]) = inc.proto := hp
          rw [hp0, hout]; rfl
        refine ⟨by rw [hst_eq, hpres.retrans_una]; exact r1,
          fun hon => hstep.out_sync hft hlt hon,
          by
            rw [TcpLayerTopInv.rtoProbeSince_snoc_keep _ _ _ _ (by intro _ _ h; cases h)
              (by intro _ _ _ h; cases h) (by intro _ _ h; cases h) hpr_eq, hstep.retrans_probe]
            exact r3, fun hadv hrep_on => ?_⟩
        have hadv0 : row.retrans.r1_advised = true := hpres.retrans_r1_adv hadv
        have hrep_row' : row'.settings.reports = conn.ReportSwitch.On := by
          have := hset_new.2.2.2.2.2.2.1; rw [hrep_on] at this
          cases he : row'.settings.reports <;> simp [he] at this ⊢
        have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
          rw [hrm.settings_sync.2.2.2.2.2.2.1, hstep.r1_adv_reports hadv hrep_row']
        obtain ⟨k, tk, hss0, hreach, hget⟩ := r4 hadv0 hrep0
        have hklt : k < (entries inc.log).length := hss0.elim (·.1) (·.1)
        refine ⟨k, tk, TcpLayerTopRowRecovery.sameR1Stall_append_quiet _ _ [_] _ _
          (fun _ he => by
            rw [List.mem_singleton] at he; subst he
            exact ⟨Or.inl (by simp [Entry.event?, hnc]), fun _ => nofun, fun _ _ _ => nofun,
              fun _ _ => nofun⟩) hss0,
          by rw [List.take_append_of_le_length (Nat.le_of_lt hklt)]; exact hreach,
          by rw [List.getElem?_append_left hklt]; exact hget⟩
      rto_sync := fun hft => by rw [hent, hrto, hpres.rtt]; exact hrm.rto_sync (hst ▸ hft)
      retrans_timer_ge_lastSend := fun hft hne hlt t0 r0 hls => by
        rw [hpres.send, hlastSend] at hls; rw [hpres.timer_retx]
        exact hrm.retrans_timer_ge_lastSend (hst ▸ hft) (hpres.timer_retx ▸ hne) (hpres.send ▸ hlt) t0 r0 hls
      last_send_rto := fun hft he y t0 r0 hout hls => by
        rw [hlastSend y] at hls; rw [hent, hrto]; rw [hproto] at he hout
        exact hrm.last_send_rto (hst ▸ hft) he y t0 r0 hout hls
      karn_sync := fun hft => by
        obtain ⟨k1, k2, k3⟩ := hrm.karn_sync (hst ▸ hft)
        rw [hent]
        refine ⟨fun hact => ?_, fun hoff hinact idx s0 n0 hidx hget hss honce y hy1 hy2 hocc => ?_,
          fun hk3a => by rw [hpres.agreed]; exact k3 (hstep.karn_eq ▸ hk3a)⟩
        · obtain ⟨a1, a2, idx, s0, n0, hidx, hget, hst0, hss, honce, hocc⟩ := k1 (hstep.karn_eq ▸ hact)
          refine ⟨by rw [hpres.send, hstep.karn_eq]; exact a1, by rw [hpres.send, hstep.karn_eq]; exact a2,
            idx, s0, n0, by simp; omega, by rw [List.getElem?_append_left hidx]; exact hget,
            by rw [hstep.karn_eq]; exact hst0, by rw [List.take_append_of_le_length (Nat.le_of_lt hidx)]; exact hss,
            fun k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand => ?_, by rw [hstep.karn_eq]; exact hocc⟩
          have hk0_old : k0 < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget0 (by simp)
          rw [List.getElem?_append_left hk0_old] at hget0
          rw [List.take_append_of_le_length (Nat.le_of_lt hk0_old)] at hss0
          exact honce k0 hk0_old hne z0 n1 hget0 hss0 y0 hy0 (fun l0 hl1 hl2 => by
            have h0 := hstand l0 hl1 hl2; rwa [List.take_append_of_le_length (by omega)] at h0)
        · have hlt_old : idx < (entries inc.log).length :=
            TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne hget (by simp)
          rw [List.getElem?_append_left hlt_old] at hget
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt_old)] at hss
          have honce0 : sentOnce inc.agreed (entries inc.log) idx s0 := by
            intro k0 hk0 hne z0 n1 hget0 hss0 y0 hy0 hstand
            exact honce k0 (by simp; omega) hne z0 n1 (by rw [List.getElem?_append_left hk0]; exact hget0)
              (by rw [List.take_append_of_le_length (Nat.le_of_lt hk0)]; exact hss0) y0 hy0
              (fun l0 hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hstand l0 hl1 hl2)
          rw [hpres.send] at hy1 hy2
          rcases k2 (hpres.agreed ▸ hoff) (hstep.karn_eq ▸ hinact) idx s0 n0 hlt_old hget hss honce0 y hy1 hy2 hocc with
            ⟨k, tk, r0, hik, hkl, hgk⟩ | ⟨k, ek, hik, hkl, hgk, hmatch⟩
          · exact Or.inl ⟨k, tk, r0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk⟩
          · refine Or.inr ⟨k, ek, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hgk, ?_⟩
            cases ek <;> try exact hmatch
            simpa [List.take_append_of_le_length (Nat.le_of_lt hkl)] using hmatch
      sent_before := fun hft => by rw [hproto, textStart, hpres.send, hpres.send_buffer]; exact hrm.sent_before (hst ▸ hft)
      written_eq := fun hft => by rw [hent, hwr, hsn, textStart, hpres.send, hpres.send_buffer]; exact hrm.written_eq (hst ▸ hft)
      send_buf_bytes := fun hft => by rw [hent, hss, textStart, hpres.send, hpres.send_buffer]; exact hrm.send_buf_bytes (hst ▸ hft)
      recv_buf_bytes := fun hft hns => by rw [hent, hrs, hproto, hpres.recv, hpres.recv_cold, hpres.recv_buffer]; exact hrm.recv_buf_bytes (hst ▸ hft) (hst ▸ hns)
      recv_early_bytes := fun hft hns => by rw [hproto, hpres.recv, hpres.recv_buffer, hpres.early]; exact hrm.recv_early_bytes (hst ▸ hft) (hst ▸ hns) }

/-- `TcpTopInvPlus` twin of `TcpLayerTopHandshakeStatusSet.step_status_or_setting_conn`. -/
theorem reopenBody_latest_settings_local {Bf Rn : Type}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {inc inc' prev : Inc Msg} {saved : conn.Incarnation} {settings : conn.Settings}
    {prevMax : U64} {ends : conn.Ends} {stored now : Nat} {row' : conn.Conn Bf Rn}
    (body : TcpLayerTopTimersTickSlot.ReopenBody config key inc prev
      saved settings prevMax ends stored now)
    (pair : inc'.pair = inc.pair)
    (matched : TcpLayerTopHandshakeStatusSet.SettingsMatch (entries inc'.log) row')
    (keepAlive : row'.keep_alive_ms = seq.FAR ∨
      (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (userTimeout : row'.user_timeout_ms = seq.FAR ∨
      (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) :
    TcpLayerTopTimersTickSlot.ReopenBody config key inc' prev
      saved row'.settings prevMax ends stored now := by
  unfold TcpLayerTopTimersTickSlot.ReopenBody at body ⊢
  dsimp only at body ⊢
  rw [pair]
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  obtain ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl⟩ := matched
  refine ⟨nagle, cubic, r2, timeout, keepOn, keepMs, reports, diffserv, ttl, ?_⟩
  replace body := body.2.2.2.2.2.2.2.2.2
  repeat (refine ⟨body.1, ?_⟩; replace body := body.2)
  exact ⟨keepAlive, userTimeout, body.2.2⟩

end StatusSet

end TcpLayerTopRowsInvPlusHost
