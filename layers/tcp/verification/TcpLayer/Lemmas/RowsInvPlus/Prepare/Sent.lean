import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers
import TcpLayer.Lemmas.RowsInvPlus.Returns
import TcpLayer.Lemmas.RowsInvPlus.Syn.Emit
import TcpLayer.Lemmas.RowsInvPlus.Syn.Rto
import TcpLayer.Lemmas.Row.Path.Native
import TcpLayer.Lemmas.Timers.Deferred
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Timers.Progress.Wrap
import TcpLayer.Lemmas.Timers.ColdReset
import TcpLayer.Lemmas.Timers.Row.Deferred
import TcpLayer.Lemmas.Timers.OfferRow
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.IdleRestart
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Residual
import TcpLayer.Lemmas.Timers.Tick.HeldFuture
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Step.Timers.PrepareCompose
import TcpLayer.Lemmas.Timers.Finished
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.MinimalDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
/-! # TcpLayerTopRowsInvPlusPrepare: what output.Conn.sent keeps of the path and the congestion state -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

/-! ## Section 5: `Layer.emit` & `Layer.unsent` on `Prepared.Row at_` over `TcpTopInvPlus` -/

section RowEmitAndUnsentPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem sent_cold_preserves_path_cmss_reopen {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r r' : conn.Conn B E) (pl : output.Plan) (pm ex now : U64)
    (hsound : ColdMaskSound r)
    (hrun : output.Conn.sent_cold bR bM eR eM r pl pm ex now = ok r') :
    r'.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss ∧
    r'.incarnation.congestion.mss = r.incarnation.congestion.mss ∧
    r'.reopen = r.reopen := by
  obtain ⟨r1, hr1, _, _, _, _, _, _, _, hcong, _, _, _, _, hreop, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM r pl pm ex now hsound
  obtain rfl := ok_inj (hrun.symm.trans hr1)
  refine ⟨?_, congrArg (·.mss) hcong, hreop⟩
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq] at hrun
  dsimp only at hrun
  have htail : ∀ (r0 out : conn.Conn B E),
      r0.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl pm ex now = ok out →
      out.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
    intro r0 out hpm ht
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_pm : s1.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact hpm
        · dsimp only; split <;> exact hpm
      · obtain rfl := ok_inj hs1; exact hpm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_pm : s2.incarnation.send_cold.path_mss = r.incarnation.send_cold.path_mss := by
      split at hs2
      · obtain ⟨_, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM _
        rw [hmask] at hs2; obtain rfl := ok_inj hs2; exact hs1_pm
      · obtain rfl := ok_inj hs2; exact hs1_pm
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    obtain ⟨sc0, hsc0, ht⟩ := bind_ok_inv ht
    have hsc0_pm : sc0.path_mss = s2.incarnation.send_cold.path_mss := by
      split at hsc0
      · obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0; obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0
        obtain rfl := ok_inj hsc0; rfl
      · obtain rfl := ok_inj hsc0; rfl
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨sc1, hsc1, ht⟩ := bind_ok_inv ht
    have hsc1_pm : sc1.path_mss = sc0.path_mss := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; rfl
      · obtain rfl := ok_inj hsc1; rfl
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · split at ht
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
      · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
    · obtain rfl := ok_inj ht; exact hsc1_pm.trans (hsc0_pm.trans hs2_pm)
  let sc_lim := TcpLayerTopTimersEmitSent.scLimited r pl pm
  let sc_cnt : conn.SendCold := { sc_lim with iw_sent := (TcpLayerTopTimersEmitSent.scIW r pl pm ex).iw_sent }
  split at hrun
  · split at hrun
    · obtain rfl := ok_inj hrun; rfl
    · exact htail { r with incarnation.send_cold := sc_cnt } r' rfl hrun
  · exact htail { r with incarnation.send_cold := sc_lim } r' rfl hrun

private theorem step_bind_ok {α β : Type} {m m' : Result α} {v : α} {k : α → Result β} {out : β}
    (hv : m' = ok v) (heq : m = m') (h : Bind.bind m k = ok out) :
    k v = ok out := by
  rw [heq, hv] at h
  change Aeneas.Std.bind (ok v) k = ok out at h
  rwa [bind_ok] at h

private theorem step_bind2_ok {α β γ : Type} {m m' : Result α} {v : α}
    {k1 : α → Result β} {k2 : β → Result γ} {out : γ}
    (hv : m' = ok v) (heq : m = m') (h : Bind.bind (Bind.bind m k1) k2 = ok out) :
    Bind.bind (k1 v) k2 = ok out := by
  rw [heq, hv] at h
  change Bind.bind (Aeneas.Std.bind (ok v) k1) k2 = ok out at h
  rwa [bind_ok] at h

private theorem step_bind3_ok {α β γ δ : Type} {m m' : Result α} {v : α}
    {k1 : α → Result β} {k2 : β → Result γ} {k3 : γ → Result δ} {out : δ}
    (hv : m' = ok v) (heq : m = m')
    (h : Bind.bind (Bind.bind (Bind.bind m k1) k2) k3 = ok out) :
    Bind.bind (Bind.bind (k1 v) k2) k3 = ok out := by
  rw [heq, hv] at h
  change Bind.bind (Bind.bind (Aeneas.Std.bind (ok v) k1) k2) k3 = ok out at h
  rwa [bind_ok] at h

private theorem sent_finish_after_cold_plus {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 c1 : conn.Conn B E) (now : U64) (idle tc1 : Bool)
    (hpm6 : self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss)
    (hcm6 : self6.incarnation.congestion.mss = c.incarnation.congestion.mss)
    (hrp6 : self6.reopen = c.reopen ∨ self6.reopen.from_tw = false)
    (ht : (do
      let unsent ← conn.Conn.unsent bR bM eR eM self6
      let (i27, tc2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc1)
      let self7 ←
        if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 ←
        if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← match self9.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
          (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false,
          reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  obtain ⟨_, _, ht⟩ := bind_ok_inv ht
  obtain ⟨⟨i27, tc2⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨self7, hs7, ht⟩ := bind_ok_inv ht
  have hs7_p : self7.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self7.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self7.reopen = c.reopen ∨ self7.reopen.from_tw = false) := by
    cases idle with
    | false => obtain rfl := ok_inj hs7; exact ⟨hpm6, hcm6, hrp6⟩
    | true =>
      simp only [↓reduceIte] at hs7
      obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM _
      obtain rfl := ok_inj (hs7.symm.trans harm)
      exact ⟨hpm6, hcm6, hrp6⟩
  obtain ⟨self8, hs8, ht⟩ := bind_ok_inv ht
  have hs8_p : self8.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self8.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self8.reopen = c.reopen ∨ self8.reopen.from_tw = false) := by
    cases tc2 with
    | false => obtain rfl := ok_inj hs8; exact hs7_p
    | true =>
      simp only [↓reduceIte] at hs8
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain rfl := ok_inj hs8; exact hs7_p
  obtain ⟨⟨self9, _⟩, hs9, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  have hs9_p : self9.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self9.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self9.reopen = c.reopen ∨ self9.reopen.from_tw = false) := by
    split at hs9
    · obtain ⟨⟨_, _⟩, _, hs9⟩ := bind_ok_inv hs9; simp only [uncurry_apply_pair] at hs9
      obtain ⟨_, _, hs9⟩ := bind_ok_inv hs9
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact hs8_p
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs9); exact hs8_p
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
  split at ht <;> (obtain rfl := ok_inj ht; exact hs9_p)

private theorem sent_finish_syn_fin_cold_plus {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_tup c1 : conn.Conn B E) (pl : output.Plan) (now : U64) (syn_fin : U8) (end1 : U64)
    (idle tc1 : Bool)
    (hpm_t : c_tup.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss)
    (hcm_t : c_tup.incarnation.congestion.mss = c.incarnation.congestion.mss)
    (hrp_t : c_tup.reopen = c.reopen ∨ c_tup.reopen.from_tw = false)
    (hcms_t : pl.text = 0#u64 → ColdMaskSound c_tup)
    (ht : (do
      let self6 ←
        if syn_fin != 0#u8 then
          if pl.text = 0#u64 then
            if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
              output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
            else ok c_tup
          else ok c_tup
        else ok c_tup
      let unsent ← conn.Conn.unsent bR bM eR eM self6
      let (i27, tc2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 ← output.Conn.persist_ms bR bM eR eM self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc1)
      let self7 ←
        if idle then
          alive.Conn.arm_idle bR bM eR eM
            { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 ←
        if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7
      let (self9, more_text) ←
        if unsent > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)
      let (f, b8) ← match self9.incarnation.send.fin with
        | conn.Fin.None => ok (conn.Fin.None, true)
        | conn.Fin.Queued => ok (conn.Fin.Queued, false)
        | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
      let (r9, b9) ← match self9.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
          (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false,
          reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  obtain ⟨self6, hs6, ht⟩ := bind_ok_inv ht
  have hs6_p : self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self6.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self6.reopen = c.reopen ∨ self6.reopen.from_tw = false) := by
    split at hs6
    · split at hs6
      · rename_i ht0
        split at hs6
        · obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM c_tup self6
            pl c.incarnation.send.max end1 now (hcms_t ht0) hs6
          exact ⟨p1.trans hpm_t, p2.trans hcm_t, hrp_t.imp (p3.trans ·) (by rw [p3]; exact ·)⟩
        · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
      · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
    · obtain rfl := ok_inj hs6; exact ⟨hpm_t, hcm_t, hrp_t⟩
  exact sent_finish_after_cold_plus bR bM eR eM c self6 c1 now idle tc1 hs6_p.1 hs6_p.2.1 hs6_p.2.2 ht

private theorem sent_close_arm_cms {B E : Type}
    (c self5 s7 : conn.Conn B E) (pl : output.Plan) (end1 now rto pers0 : U64) (tc2 : Bool)
    (hcms7 : pl.text = 0#u64 → ColdMaskSound s7) :
    ∃ (i49 : U64) (rl2 : conn.RetransLimits) (es2 : conn.EcnState) (b14 : Bool),
      (if (end1 != pl.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (c.incarnation.send.max = self5.incarnation.send.una)) then do
        let (fh, first_deferred) ← match s7.incarnation.retrans.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let wireSince ←
          if c.incarnation.send.max = s7.incarnation.send.una then
            if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
          else ok s7.incarnation.retrans.una_since
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
            ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
              fh2, s7.incarnation.retrans.r1_advised, s7.incarnation.ecn)
          else do
            let (i52, i53, b16) ←
              if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
                  (c.incarnation.send.max = s7.incarnation.send.una) then
                ok (now, 0#u8, false)
              else
                ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
                  s7.incarnation.retrans.r1_advised)
            ok (i52, i53, fh, b16, s7.incarnation.ecn)
        let (es4, at1) ←
          if first_deferred then do
            let i52 ← if es3.timer_hold then ok s7.incarnation.timers.retransmit
              else ok (core.num.U64.saturating_add now rto)
            ok (es3, i52)
          else
            ok (es3, core.num.U64.saturating_add now rto)
        let (i52, b16) ←
          if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then
            ok (at1, true)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i52, s7.incarnation.send,
          { s7.incarnation.retrans with
            una_since := wireSince,
            retry_since := i50,
            retransmissions := i51,
            first_handoff := fh1,
            r1_advised := b15 },
          es4, b16)
      else do
        let (i50, b16) ←
          if ((end1 != pl.seq) && (pl.seq = self5.incarnation.send.una)) &&
            (pl.seq < c.incarnation.send.max)
          then
            if core.num.U64.saturating_add now rto > s7.incarnation.timers.retransmit then
              ok (core.num.U64.saturating_add now rto, true)
            else ok (s7.incarnation.timers.retransmit, tc2)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i50, s7.incarnation.send, s7.incarnation.retrans, s7.incarnation.ecn, b16)) =
        ok (i49, s7.incarnation.send, rl2, es2, b14) ∧
      (pl.text = 0#u64 →
        ColdMaskSound { s7 with
          incarnation := { s7.incarnation with
            timers := { s7.incarnation.timers with retransmit := i49, persist := pers0 },
            retrans := rl2,
            ecn := es2 } }) := by
  split
  · let wireClock : U64 :=
      if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then now else s7.incarnation.retrans.una_since
      else s7.incarnation.retrans.una_since
    have wireRun : (if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
      else ok s7.incarnation.retrans.una_since) = ok wireClock := by
      dsimp only [wireClock]
      split
      · split <;> rfl
      · rfl
    cases hfh : s7.incarnation.retrans.first_handoff <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, wireRun]
    · let arm_rst : Bool := ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
        (c.incarnation.send.max = s7.incarnation.send.una)
      set i52_arm : U64 := if arm_rst then now else s7.incarnation.retrans.retry_since
      set i53_arm : U8 := if arm_rst then 0#u8 else s7.incarnation.retrans.retransmissions
      set b16_arm : Bool := if arm_rst then false else s7.incarnation.retrans.r1_advised
      have hp_arm : (if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
            (c.incarnation.send.max = s7.incarnation.send.una)
          then ok (now, 0#u8, false)
          else ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
            s7.incarnation.retrans.r1_advised)) = ok (i52_arm, i53_arm, b16_arm) := by
        dsimp only [i52_arm, i53_arm, b16_arm, arm_rst]; split <;> rfl
      rw [hp_arm]; simp only [bind_ok, uncurry_apply_pair]
      set at2 := core.num.U64.saturating_add now rto
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then at2 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit)
          then ok (at2, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨i52, _, s7.incarnation.ecn, b16, rfl, fun ht0 => ?_⟩
      have hc7 := hcms7 ht0
      refine ⟨hc7.1, fun hcr => hc7.2 ?_⟩
      dsimp only [b16_arm] at hcr
      split at hcr
      · cases hr1 : s7.retrans.r1_advised
        · unfold coldRx; rw [hr1]; exact hcr
        · unfold coldRx; simp only [hr1, Bool.true_or, Bool.or_true]
      · exact hcr
    · set fh2 : conn.FirstHandoff := if end1 > c.incarnation.send.max then .None else .Deferred
      have hfh2 : (if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok conn.FirstHandoff.Deferred) = ok fh2 := by
        dsimp only [fh2]; split <;> rfl
      set at1 : U64 := if s7.incarnation.ecn.timer_hold then s7.incarnation.timers.retransmit else core.num.U64.saturating_add now rto
      have hat1 : (if s7.incarnation.ecn.timer_hold then ok s7.incarnation.timers.retransmit else ok (core.num.U64.saturating_add now rto)) = ok at1 := by
        dsimp only [at1]; split <;> rfl
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then at1 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit)
          then ok (at1, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hfh2, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hat1, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      exact ⟨i52, _, s7.incarnation.ecn, b16, rfl, fun ht0 => hcms7 ht0⟩
  · -- the fast-retransmit rearm (N14) moves only the retransmit deadline
    split
    · split <;> simp only [bind_ok, uncurry_apply_pair] <;>
        exact ⟨_, _, _, _, rfl, fun ht0 => hcms7 ht0⟩
    · simp only [bind_ok, uncurry_apply_pair]
      exact ⟨_, _, _, _, rfl, fun ht0 => hcms7 ht0⟩

/-- **100% Unconditional** preservation of `send_cold.path_mss`, `congestion.mss`, and
reopen state (`reopen = c.reopen ∨ reopen.from_tw = false`) across `output.Conn.sent`
on any row satisfying `ColdMaskSound`. -/
theorem sent_preserves_path_and_cmss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (b : output.Built) (now : U64)
    (hcms : ColdMaskSound c)
    (hsent : output.Conn.sent bR bM eR eM c b now = ok c1) :
    c1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
    c1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
    (c1.reopen = c.reopen ∨ c1.reopen.from_tw = false) := by
  unfold output.Conn.sent at hsent
  obtain ⟨⟨r_init, b0_init⟩, hrb, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hr_init : r_init = c.incarnation.resend := by
    cases hh : c.incarnation.resend <;> rw [hh] at hrb <;> exact (Prod.mk.inj (ok_inj hrb)).1.symm
  obtain ⟨⟨self1, pl1⟩, hs1, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair, lift, bind_ok] at hsent
  have hpl1 : pl1 = b.plan := by
    cases b0_init with
    | true => simp only [↓reduceIte] at hs1; exact (Prod.mk.inj (ok_inj hs1)).2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨_, _, hs1⟩ := bind_ok_inv hs1
      exact (Prod.mk.inj (ok_inj hs1)).2.symm
  subst pl1
  have hs1_p : self1.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self1.reopen = c.reopen ∨ self1.reopen.from_tw = false) ∧ ColdMaskSound self1 := by
    have hc_id : ({ c with incarnation := { c.incarnation with resend := r_init } } : conn.Conn B E) = c := by
      rw [hr_init]
    rw [hc_id] at hs1
    cases b0_init with
    | true =>
      simp only [↓reduceIte] at hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1)
      exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨c0, hc0, hs1_ok⟩ := bind_ok_inv hs1
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs1_ok)
      have hres_direct : ∀ r_out, output.Conn.resent bR bM eR eM c b.plan.seq b.plan.text c.incarnation.send.max = ok r_out →
          r_out.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
          r_out.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          (r_out.reopen = c.reopen ∨ r_out.reopen.from_tw = false) ∧ ColdMaskSound r_out := by
        intro r_out hro
        unfold output.Conn.resent at hro
        split at hro
        · obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
        · obtain ⟨_, _, hro⟩ := bind_ok_inv hro
          obtain ⟨⟨_, _⟩, _, hro⟩ := bind_ok_inv hro; simp only [uncurry_apply_pair] at hro
          obtain ⟨_, _, hro⟩ := bind_ok_inv hro
          obtain ⟨⟨_, _⟩, _, hro⟩ := bind_ok_inv hro; simp only [uncurry_apply_pair] at hro
          split at hro
          · obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
          · obtain ⟨_, _, hro⟩ := bind_ok_inv hro
            simp only [lift, bind_ok] at hro
            split at hro <;> (obtain rfl := ok_inj hro; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩)
      split at hc0
      · exact hres_direct _ hc0
      · obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        split at hc0
        · obtain rfl := ok_inj hc0; exact ⟨rfl, rfl, Or.inl rfl, hcms⟩
        · exact hres_direct _ hc0
  obtain ⟨idle, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨self2, hs2, hsent⟩ := bind_ok_inv hsent
  have hs2_p : self2.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self2.reopen = c.reopen ∨ self2.reopen.from_tw = false) ∧ ColdMaskSound self2 := by
    cases idle with
    | false => obtain rfl := ok_inj hs2; exact hs1_p
    | true =>
      simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec] at hs2
      obtain rfl := ok_inj hs2
      exact ⟨hs1_p.1, hs1_p.2.1, hs1_p.2.2.1, ⟨fun h => hs1_p.2.2.2.1 h, fun h => hs1_p.2.2.2.2 h⟩⟩
  set syn_fin := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  obtain ⟨⟨self3, end1⟩, hs3, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs3_p : self3.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self3.reopen = c.reopen ∨ self3.reopen.from_tw = false) ∧ ColdMaskSound self3 := by
    split at hs3
    · obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3); exact hs2_p
    · obtain ⟨self4_pre, hs4p, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := bind_ok_inv hs3
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs3)
      split at hs4p
      · obtain ⟨_, _, hs4p⟩ := bind_ok_inv hs4p
        rw [TcpLayerTopTimersEmitSent.after_fin_sent_spec] at hs4p
        obtain rfl := ok_inj hs4p
        refine ⟨hs2_p.1, hs2_p.2.1, ?_, ?_⟩
        · dsimp only
          cases self2.incarnation.state
          all_goals dsimp only
          case SynReceived =>
            cases self2.reopen.from_tw
            · exact hs2_p.2.2.1
            · exact Or.inr rfl
          all_goals exact hs2_p.2.2.1
        · constructor
          · intro hct; apply hs2_p.2.2.2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hs2_p.2.2.2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
      · obtain rfl := ok_inj hs4p; exact hs2_p
  obtain ⟨⟨s_st, b1_st⟩, hsb1, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs_st_eq : s_st = self3.incarnation.agreed.stamps := by
    cases hh : self3.incarnation.agreed.stamps <;> rw [hh] at hsb1 <;> exact (Prod.mk.inj (ok_inj hsb1)).1.symm
  obtain ⟨self4, hs4, hsent⟩ := bind_ok_inv hsent
  have hs4_p : self4.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self4.reopen = c.reopen ∨ self4.reopen.from_tw = false) ∧ ColdMaskSound self4 := by
    have hag_id : ({ self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } } : conn.Conn B E) = self3 := by
      rw [hs_st_eq]
    rw [hag_id] at hs4
    split at hs4
    · rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hs4
      obtain rfl := ok_inj hs4
      split <;> [exact hs3_p; (split <;> exact hs3_p)]
    · obtain rfl := ok_inj hs4; exact hs3_p
  obtain ⟨next1, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨max1, _, hsent⟩ := bind_ok_inv hsent
  obtain ⟨⟨self5, tc0⟩, hs5, hsent⟩ := bind_ok_inv hsent
  simp only [uncurry_apply_pair] at hsent
  have hs5_p : self5.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
      self5.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      (self5.reopen = c.reopen ∨ self5.reopen.from_tw = false) ∧ ColdMaskSound self5 := by
    split at hs5
    · obtain ⟨⟨i4_ack, _⟩, _, hs5⟩ := bind_ok_inv hs5; simp only [uncurry_apply_pair] at hs5
      obtain ⟨c0, hc0, hs5_ok⟩ := bind_ok_inv hs5
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5_ok)
      split at hc0
      · unfold arrive.Conn.offered_syn at hc0
        simp only [lift, bind_ok] at hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain rfl := ok_inj hc0
        exact hs4_p
      · unfold arrive.Conn.offered at hc0
        simp only [lift, bind_ok] at hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain ⟨_, _, hc0⟩ := bind_ok_inv hc0
        obtain rfl := ok_inj hc0
        exact hs4_p
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs5)
      exact hs4_p
  -- Step 6: step through the 57-field tuple block with `step_bind*_ok` (zero `simp` on 57-tuples!).
  split at hsent
  · obtain ⟨rto, hrto, _⟩ := TcpLayerTopHandshakeConnSpecs.rto_ms_spec bR bM eR eM self5
    have hsent := step_bind2_ok hrto rfl hsent
    split at hsent
    · rename_i htxt_gt
      have hnot_zero : ∀ h0 : b.plan.text = 0#u64, False := fun h0 => by
        have : 0 < b.plan.text.val := htxt_gt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨i49, hi49, _⟩ := TcpLayerTopTimersPlan.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      have hsent := step_bind3_ok hi49 rfl hsent
      let s5_lfs : conn.Conn B E :=
        { self5 with
          incarnation := { self5.incarnation with
            send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
      have hs6_txt : ∃ self6 : conn.Conn B E,
          (if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM s5_lfs b.plan c.incarnation.send.max end1 now
           else ok s5_lfs) = ok self6 ∧
          self6.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss ∧
          self6.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
          (self6.reopen = c.reopen ∨ self6.reopen.from_tw = false) := by
        split
        · obtain ⟨sc0, hsc0, _⟩ := TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM s5_lfs b.plan
            c.incarnation.send.max end1 now hs5_p.2.2.2
          obtain ⟨p1, p2, p3⟩ := sent_cold_preserves_path_cmss_reopen bR bM eR eM s5_lfs sc0
            b.plan c.incarnation.send.max end1 now hs5_p.2.2.2 hsc0
          exact ⟨sc0, hsc0, p1.trans hs5_p.1, p2.trans hs5_p.2.1,
            hs5_p.2.2.1.imp (p3.trans ·) (by rw [p3]; exact ·)⟩
        · exact ⟨s5_lfs, rfl, hs5_p.1, hs5_p.2.1, hs5_p.2.2.1⟩
      obtain ⟨self6, hs6_t, hs6_p⟩ := hs6_txt
      have hsent := step_bind3_ok hs6_t rfl hsent
      set pers0 : U64 := if self6.incarnation.timers.persist != seq.FAR then seq.FAR else self6.incarnation.timers.persist
      set b14 : Bool := if self6.incarnation.timers.persist != seq.FAR then true else tc0
      have hp_eq : (if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc0)) = ok (pers0, b14) := by
        dsimp only [pers0, b14]; split <;> rfl
      have hsent := step_bind3_ok hp_eq rfl hsent
      have hsent := step_bind2_ok rfl rfl hsent
      let s6_ls : conn.Conn B E := { self6 with incarnation := { self6.incarnation with last_send := now } }
      obtain ⟨i49', rl2, es2, b14', harm_eq, hcms_arm⟩ :=
        sent_close_arm_cms c self5 s6_ls b.plan end1 now rto pers0 b14 (fun h0 => (hnot_zero h0).elim)
      have hsent := step_bind2_ok harm_eq rfl hsent
      have hsent := step_bind_ok rfl rfl hsent
      exact sent_finish_syn_fin_cold_plus bR bM eR eM c
        { s6_ls with
          incarnation := { s6_ls.incarnation with
            timers := { s6_ls.incarnation.timers with retransmit := i49', persist := pers0 },
            retrans := rl2,
            ecn := es2 } }
        c1 b.plan now syn_fin end1 idle b14'
        hs6_p.1 hs6_p.2.1 hs6_p.2.2 hcms_arm hsent
    · have hsent := step_bind2_ok rfl rfl hsent
      obtain ⟨i49', rl2, es2, b14', harm_eq, hcms_arm⟩ :=
        sent_close_arm_cms c self5 self5 b.plan end1 now rto self5.incarnation.timers.persist tc0
          (fun _ => hs5_p.2.2.2)
      have hsent := step_bind2_ok harm_eq rfl hsent
      have hsent := step_bind_ok rfl rfl hsent
      exact sent_finish_syn_fin_cold_plus bR bM eR eM c
        { self5 with
          incarnation := { self5.incarnation with
            timers := { self5.incarnation.timers with retransmit := i49', persist := self5.incarnation.timers.persist },
            retrans := rl2,
            ecn := es2 } }
        c1 b.plan now syn_fin end1 idle b14'
        hs5_p.1 hs5_p.2.1 hs5_p.2.2.1 hcms_arm hsent
  · have hsent := step_bind_ok rfl rfl hsent
    exact sent_finish_syn_fin_cold_plus bR bM eR eM c self5 c1 b.plan now syn_fin end1 idle tc0
      hs5_p.1 hs5_p.2.1 hs5_p.2.2.1 (fun _ => hs5_p.2.2.2) hsent

end RowEmitAndUnsentPlus

#print axioms sent_preserves_path_and_cmss

end TcpLayerTopRowsInvPlusPrepare
