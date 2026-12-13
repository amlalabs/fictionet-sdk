import TcpLayer.Lemmas.NoHangs.Unsent.PrepareQuiet

/-! # `prepare` chooses a row with no retransmission timeout due

`prepare_row_quiet`: when `prepare` answers a row's segment, the row is
marked deferred or its retransmission timer lies past the host's clock
(`RowQuietAt`). `choose_len` (`layers/tcp/src/lib.rs`) moves the clock on,
clears deferral marks older than it (`walkRow` keeps a row's timers), and
walks the rows (`choose_len_loop0_quiet`, `choose_rows_cold_loop_quiet`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows TcpLayerTopTimersQuiet
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem choose_len_row_quiet
    (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n len : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hwf_all : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      QuietRowWf (runsLaw laws) s.clock row)
    (hfar : s.clock.val < seq.FAR.val)
    (h : Tcp.choose_len mem s now = ok (some len, s1)) :
    ∀ ridx, s1.prepared = .Row ridx → RowQuietAt mem s1 ridx := by
  let hRows := laws.rows
  let lwE := runsLaw laws
  have huv_of_all : ∀ (sx : Tcp M Bf Rn Rw Ow) (at_ : Usize),
      (∀ i row, i.val < n.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sx.rows i = ok (some row) →
        QuietRowWf lwE sx.clock row) →
      UnvisitedQuietWf mem lwE sx n at_ 0#usize :=
    fun sx at_ hall j row hj _ hr => hall j row hj hr
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at h; simp only [uncurry_apply_pair] at h
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have hclk_ge : s.clock.val ≤ eff.val := by rw [effNow_val]; omega
    have steppedRows : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
    have hcnt_st : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok n := by
      rw [steppedRows]; exact hcnt
    have hwf_st : ∀ i row, i.val < n.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some row) →
        QuietRowWf lwE s_st.clock row := by
      intro i row hi hr
      rw [steppedRows] at hr
      exact quietRowWf_mono (hwf_all i row hi hr) (by rw [hclk_st]; exact hclk_ge)
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have hst_far : s_st.clock.val < seq.FAR.val := by
      rw [hclk_st]; exact TcpLayerStepClock.effNow_lt_far s now hfar
    have hs2_props :
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n ∧
        (∀ i row, i.val < n.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) →
          QuietRowWf lwE s2.clock row) ∧
        s2.clock.val < seq.FAR.val ∧ s2.clock = eff := by
      split at hs2
      · simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        split at hs2
        · obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem hRows s_st (fun _ => ⟨n, hcnt_st⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2
          refine ⟨hc'.trans hcnt_st, fun i row hi hr => ?_, hst_far, hclk_st⟩
          have hclk_eq : (TcpLayerTopTimersDeferred.cleared s_st t').clock = s_st.clock := rfl
          rw [hclk_eq]
          obtain ⟨row0, hrow0, heq_r⟩ := (hrows' i row).1 ⟨n, hc'.trans hcnt_st, hi, hr⟩
          obtain ⟨_, _, _, hrow0'⟩ := hrow0
          rw [heq_r]
          exact walkRow_preserves_quiet_wf mem s_st.clock _ row0 (hwf_st i row0 hi hrow0')
        · obtain rfl := ok_inj hs2; exact ⟨hcnt_st, hwf_st, hst_far, hclk_st⟩
      · obtain rfl := ok_inj hs2; exact ⟨hcnt_st, hwf_st, hst_far, hclk_st⟩
    obtain ⟨hcnt2, hwf2, hfar2, _⟩ := hs2_props
    split at h
    · simp only [lift, bind_ok] at h
      split at h
      · obtain ⟨⟨o3, s3⟩, hc3, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hc3
        obtain ⟨count, hcount, hc3⟩ := bind_ok_inv hc3
        rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
        obtain ⟨at_, hat_, hc3⟩ := bind_ok_inv hc3
        have hat_lt : 0 < n.val → at_.val < n.val := by
          intro hpos
          split at hat_
          · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
          · obtain rfl := ok_inj hat_; exact hpos
        have hc3' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt eff) n at_ 0#usize = ok (o3, s3) := by
          have hlt : eff.val < seq.FAR.val := TcpLayerStepClock.effNow_lt_far s now hfar
          have hmax : U64.max = 18446744073709551615 := U64.max_eq
          have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
          rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hc3
        have hq := choose_rows_cold_loop_quiet mem laws n.val s2 s3 eff n at_ 0#usize o3
          (by omega) hcnt2 (fun hlt => hat_lt (by omega)) hfar2 (huv_of_all s2 at_ hwf2) hc3'
        cases o3 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · cases (Prod.mk.inj (ok_inj h)).1
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
            intro ridx hsel; cases hsel
        | some p =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          intro ridx hsel
          have e : ridx = p.1 := (Prepared.Row.inj hsel).symm
          rw [e]
          exact hq p.1 p.2 rfl
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        intro ridx hsel; cases hsel
    · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
      rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
      split at h
      · rename_i hpos
        obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
        intro ridx hsel
        exact choose_len_loop0_quiet mem laws n.val s2 s1 now n at_ at_ (some len)
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt2 hfar2
          (fun j row hj _ hr => hwf2 j row hj hr) h ridx len rfl hsel
      · cases (Prod.mk.inj (ok_inj h)).1
  · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    rw [hcnt] at hcount; obtain rfl := ok_inj hcount
    split at h
    · rename_i hpos
      obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now n at_ at_ hslt hslt] at h
      intro ridx hsel
      exact choose_len_loop0_quiet mem laws n.val s s1 now n at_ at_ (some len)
        hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt hfar
        (fun j row hj _ hr => hwf_all j row hj hr) h ridx len rfl hsel
    · cases (Prod.mk.inj (ok_inj h)).1

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- **The row `prepare` chooses is marked deferred, or no retransmission
timeout of it is due at the host's clock.** -/
theorem prepare_row_quiet {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_) :
    RowQuietAt mem s' at_ := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨n, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    have quiet := choose_len_row_quiet mem laws s s1 now n len hcnt
      (fun i row hi hr => quietRowWf_of_rel hRel ⟨n, hcnt, hi, hr⟩)
      hRel.clock_inv.clock_lt_far hcl
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj hprep)
      subst hs_eq
      rw [hp] at selected
      cases selected
    | Row ridx =>
      simp only [hp] at hprep
      obtain ⟨o_row, _, hprep⟩ := bind_ok_inv hprep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row0 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, _, _⟩, hbo, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj hprep)
        have hs'_eq : s' = s1 := by rw [← hs_eq, ← hp, hb_eq]
        rw [hs'_eq] at selected ⊢
        exact quiet at_ selected

end TcpLayerNoHangs
