import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import LayerRfc
import Pool
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Top.CallForm.ClockLog
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.ChooseLen
import LayerDeferred
import TcpLayer.Top.CallForm.SendOfOwedFacts
import TcpLayer.Top.CallForm.HostNoConn
import TcpLayer.Top.CallForm.TopRel
import TcpSegmentRfc.Constants

/-! # `prepare` of `tcp_meets_rfc_quiet_of_rows`

The `prepare` clause of `MeetsRfc` for the translated TCP layer over `topRel`. With
the owed-reset queue empty, `prepare` answers nothing and the log is finished once
nothing is owed. With a reply at the head, `prepare` steps the clock and logs a clock
tick; if the head was deferred and waits, it answers nothing; otherwise it answers the
head's header, and `emit` sends the reply (`sendReply`), `unsent` drops it
(`unsentReply`), and `deferred` marks it waiting below the clock's ceiling or drops it at
the ceiling (`droppedReply`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- The `prepare` clause of `MeetsRfc` for `tcp_meets_rfc_quiet_of_rows`, over `topRel`. -/
theorem tcp_meets_rfc_prepare {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rowsOk : Rw → Prop)
    (keepRows : ∀ {before after},
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before j) →
        rowsOk before → rowsOk after) :
    let m := Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem
    let cap : Nat := (lw.view s₀.owed).length
    let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
        TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
        (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
      tcpReadingN
    let Rel := topRel mem lw cap n s₀ rfc rd rowsOk
    ∀ {s l h} (now : U64), Rel s l h → ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ rfc.At (rfc.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime rfc l es (rfc.clock l now) (rfc.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            rfc.At (rfc.clock (l ++ es) now) es' ∧
            OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          rfc.At (rfc.clock (l ++ es) now) es' ∧
          OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen rfc rd Rel s'' (l ++ es) es' h hd.requested now ∧
          rfc.At (rfc.clock (l ++ es) now) es' ∧
          OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now))) ∧
      (o = none → OnTime rfc l es (rfc.clock l now + 1) (rfc.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → rfc.clock l now < w.val →
            ¬ rfc.Due (l ++ es) (rfc.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            rfc.Recoverable (l ++ es) (rfc.latest (l ++ es)) → rfc.Finished (l ++ es))) := by
  intro m cap rfc rd Rel
  have recov : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      ∀ t,
      (recv : TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
        (fun _ _ => False) := by recv_kept) →
      rfc.Recoverable l t := fun hnc hq hprs hnd t recv =>
    topRel_recoverable cfgOf secret tolPpm cfg hnc hq hprs hnd recv t
  have allowedOf : ∀ {l q}, HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      (recv : TcpProtoSpec.HostCalls.HostReceiveRefusedOk l
        (fun _ _ => False) := by recv_kept) →
      rfc.Allowed l := fun hnc hq hprs hnd recv =>
    topRel_allowed cfgOf secret tolPpm cfg hnc hq hprs hnd recv
  -- A call that steps the clock logs an event at the call's clock, which keeps the clock in the log.
  have clkStep : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
      {e : TcpProtoSpec.HostCalls.CallsEv Msg} (now : U64) (s' : Tcp M Bf Rn Rw Ow),
      (s.clock.val ≤ max (rfc.latest l) s₀.clock.val ∧ rfc.latest l < seq.FAR.val) →
      s'.clock = TcpLayerStepClock.effNow s now →
      rfc.time e = some (rfc.clock l now) →
      s'.clock.val ≤ max (rfc.latest (l ++ [e])) s₀.clock.val ∧
        rfc.latest (l ++ [e]) < seq.FAR.val := fun now s' h hs' he =>
    clock_step_effNow rfc s₀ now s' h hs' he
  -- The clock tick such a call logs when it has nothing else to log.
  have tickOf : ∀ {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)} {q} (t : Nat),
      rfc.latest l ≤ t →
      HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l) →
      TcpProtoSpec.HostCalls.owedState l = some { replies := q, aborts := [] } →
      TcpProtoSpec.HostCalls.pendingReports l = some [] →
      TcpProtoSpec.HostCalls.NonDecreasing l →
      TcpProtoSpec.HostCalls.owedState (l ++ [.clockTick t]) = some { replies := q, aborts := [] } ∧
      TcpProtoSpec.HostCalls.pendingReports (l ++ [.clockTick t]) = some [] ∧
      TcpProtoSpec.HostCalls.NonDecreasing (l ++ [.clockTick t]) ∧
      HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [.clockTick t])) :=
    fun t hle hnc hoq hprs hnd => tick_keeps cfgOf secret tolPpm cfg t hle hnc hoq hprs hnd
  have hclk_qm : ∀ (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) (now : U64),
      QueueMatch lw cap s q →
      QueueMatch lw cap (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) q :=
    fun s q now hqm => queueMatch_clockAt lw cap s q now hqm
  intro s l h now hrel0
  refine Machines.Calls.prepare_of_plain (r := rfc) (allowLowerWait := false)
    (sizedDown := fun _ _ => True) (fun _ h => h)
    (fun _ _ _ _ ⟨q, a1, a2, a3, a4, a5, a6, a7, a8, a9, hr, hk⟩ =>
      ⟨q, a1, a2, a3, a4, a5, a6, a7, a8, a9, hr, hk.deferred (fun _ => rfl)⟩) ?_
  obtain ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, rowsBefore, hk⟩ := hrel0
  cases q with
  | nil =>
    have hlen0 : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
    have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
    have hdef0 : s.deferred_mask = 0#u8 :=
      hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
    obtain ⟨t', hloop, hcl', reads⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
    have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
      simp only [TcpEffect.Tcp.choose_len_eq]
      rw [TcpLayerStepClock.clock_at_eq, bind_ok]
      have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
        simp [hnotpos, hdef0]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
      exact hloop
    let s1 : Tcp M Bf Rn Rw Ow := { s with rows := t', prepared := .Nothing }
    have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        mem s now = ok (none, s1) := by
      simp only [TcpEffect.Tcp.layer_prepare_eq]
      simp only [hclen, bind_ok, uncurry, s1]
    have hqm1 : QueueMatch lw cap s1 [] :=
      (hqm.frame rfl rfl rfl)
    refine ⟨none, s1, [], hprep, ?_, (fun _ he => by cases he),
      (fun _ h => by cases h),
      fun _ => ⟨fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _,
        fun _ => ⟨fun _ _ _ hdue => hdue, fun _ _ _ _ => ?_⟩⟩⟩
    · rw [List.append_nil]
      exact ⟨[], hcl', hrep_s, Or.inl hdef0, hqm1, hoq, hprs, hnd, hnc, hclk, keepRows reads rowsBefore, hk⟩
    · rw [List.append_nil]
      obtain ⟨cs, hreads, -, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
      have hnames := names_nil_of_noConn hnc
      exact ⟨⟨cs, hreads,
        (fun nm hm => by rw [hnames] at hm; cases hm),
        (fun nm hm => by rw [hnames] at hm; cases hm)⟩, hoq, hprs, hnd,
        unmatchedIcmp_of_noConn hnc, hostThrottle_of_noConn hnc, pathLimit_of_noConn hnc (by recv_kept)⟩
  | cons head rest =>
    have h0_raw := hqm.entry 0 (by simp)
    obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
    simp only [List.getElem_cons_zero] at hhead_eq
    subst hhead_eq
    have hpos : s.owed_len > 0#usize := by
      have := hqm.q_len; simp at this
      show (0#usize).val < s.owed_len.val; simp; omega
    have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
      hdef_s.imp id And.left
    let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
    have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
    have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
    have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
    have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
    have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
      rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
    obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
    have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
      simpa [hsClk_owed, hsClk_start] using ho
    -- `prepare` steps the clock: it logs a clock tick at the call's clock
    let tick : TcpProtoSpec.HostCalls.CallsEv Msg := .clockTick (rfc.clock l now)
    have hTick := tickOf (rfc.clock l now) (Nat.le_max_right _ _) hnc hoq hprs hnd
    have hoqT : TcpProtoSpec.HostCalls.owedState (l ++ [tick]) =
        some { replies := .reply a r bs :: rest, aborts := [] } := hTick.1
    have hprsT : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick]) = some [] := hTick.2.1
    have hndT : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick]) := hTick.2.2.1
    have hncT : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick])) := hTick.2.2.2
    have hkT : Kept rfc rd (l ++ [tick]) h := by
      have hk1 := kept_step cfgOf secret tolPpm cfg (xs := []) hk (allowedOf hncT hoqT hprsT hndT)
        (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
        (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
        (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.up, ups])
        (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.down, downs])
      rwa [List.append_nil] at hk1
    have hsClk_c : sClk.clock = TcpLayerStepClock.effNow s now := TcpLayerStepClock.stepped_clock s now
    have hclkT : sClk.clock.val ≤ max (rfc.latest (l ++ [tick])) s₀.clock.val ∧
        rfc.latest (l ++ [tick]) < seq.FAR.val :=
      clkStep now sClk hclk hsClk_c rfl
    have hatT : rfc.At (rfc.clock l now) [tick] := fun e' he' t'' ht'' => by
      rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl
    by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
    · -- held: the deferred head waits; `prepare` answers nothing
      obtain ⟨hdmo, hat, hbelow⟩ := hheld
      obtain ⟨t', hprep, hcl', reads⟩ := prepare_closed_held hRows' s n now hcl hpos hdmo hat hbelow
      let s1 : Tcp M Bf Rn Rw Ow := { sClk with rows := t', prepared := .Nothing }
      have hprep1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, s1) := hprep
      have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
      have hpos1 : s1.owed_len > 0#usize := by
        show sClk.owed_len > 0#usize; rw [hsClk_len]; exact hpos
      have hpos1v : 0 < s1.owed_len.val := hpos1
      have hdm1 : s1.deferred_mask = DEFERRED_OWED := by
        show sClk.deferred_mask = _; rw [hsClk_dm]; exact hdmo
      have hclk1 : s1.clock = s1.deferred_at := by
        show sClk.clock = sClk.deferred_at
        dsimp only [sClk]
        by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
        · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
        · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
      have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
        (hqm_clk.frame rfl rfl rfl)
      refine ⟨none, s1, [tick], hprep1, ?_, hatT, (fun _ h => by cases h),
        fun _ => ⟨fun _ => recov hncT hoqT hprsT hndT _,
          fun _ => ⟨fun _ _ _ hdue => hdue, fun w hw hmax _ => ?_⟩⟩⟩
      · exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
          Or.inr ⟨hdm1, hpos1v⟩, hqm1, hoqT, hprsT, hndT, hncT, hclkT, keepRows reads rowsBefore, hkT⟩
      · exfalso
        obtain ⟨w0, hw0, hw0v⟩ := wake_closed_held hRows' lw s1 n hcl' hpos1 hdm1 hclk1
        have hw1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s1 = ok w := hw
        rw [hw0] at hw1
        have hwv : w.val = seq.FAR.val - 1 := by rw [← ok_inj hw1]; exact hw0v
        have hF := seq.FAR_val_max
        have hF2 := seq.FAR_val
        omega
    obtain ⟨t', dm', da', hclen, hcl', hdm', reads⟩ :=
      choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
    obtain ⟨rq, hrq, hrq_src, hrq_dst, hrq_proto, hrq_len⟩ := send_of_owed_facts o
    have h0' := hqm_clk.entry 0 (by simp)
    have hmod0 : (sClk.owed_start.val + 0) % cap = sClk.owed_start.val := by
      simp [Nat.mod_eq_of_lt hqm_clk.start_lt]
    simp only [List.getElem_cons_zero, hmod0, ← hov] at h0'
    obtain ⟨a', r', bs', hq0', h01, h02, h03, h04⟩ := h0'
    cases hq0'
    have h0 : r = owedSentSeg o ∧ bs = owedBytes o ∧
        a.destination = localAddrOf o.ends.network ∧ a.source = remoteAddrOf o.ends.network :=
      ⟨h01, h02, h03, h04⟩
    let hd : fictionet_core.layer.Header Rd :=
      { len := owedLen o, requested := rq, least := 0#usize }
    let s1 : Tcp M Bf Rn Rw Ow :=
      { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
    have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
      rw [TcpLayerStepClock.step_clock_ite]
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
      · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
        simp [s1, sClk, hgt, hnot]
      · simp [s1, sClk, hgt]
    have hprep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        mem s now = ok (some hd, s1) := by
      simp only [TcpEffect.Tcp.layer_prepare_eq]
      change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
      simp only [hclen, bind_ok, uncurry, s1, hd, lw.as_ref, ho, hrq]
    have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
      (hqm_clk.frame rfl rfl rfl)
    have hclr : (dm' &&& ~~~DEFERRED_OWED) = 0#u8 := by
      rcases hdm' with rfl | rfl <;> (rewrite [DEFERRED_OWED_eq]; decide)
    have hset : (dm' ||| DEFERRED_OWED) = DEFERRED_OWED := by
      rcases hdm' with rfl | rfl <;> (rewrite [DEFERRED_OWED_eq]; decide)
    have hpos1 : 0 < s1.owed_len.val := by dsimp [s1]; rw [hsClk_len]; exact hpos
    refine ⟨some hd, s1, [tick], hprep, ?_, hatT,
      fun hd' hhd => ?_, fun h => by cases h⟩
    · exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
        hdm'.imp id (fun h => ⟨h, hpos1⟩), hqm1, hoqT, hprsT, hndT, hncT, hclkT, keepRows reads rowsBefore, hkT⟩
    · obtain rfl := Option.some.inj hhd
      have hhd_len : hd.len.val = (owedLen o).val := rfl
      have hhd_le : hd.len.val ≤ TcpProtoSpec.maxIpPayload := by
        cases hts : o.ts_present <;>
          simp [hd, owedLen, hts, fictionet_proto_tcp.segment.FIXED_LEN_eq, TcpProtoSpec.maxIpPayload]
      refine ⟨hhd_le, trivial, (fun _ => recov hncT hoqT hprsT hndT _),
        ?_, ?_, ?_⟩
      · -- emit
        intro out hout
        rw [hhd_len] at hout
        obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
          take_owed_pop_spec lw hqm1
        have ho_eq : o' = o := by
          simp only [TcpEffect.Tcp.take_owed_eq] at htake
          dsimp only [s1] at htake
          rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
          obtain ⟨_, _, htake⟩ := bind_ok_inv htake
          obtain ⟨_, _, htake⟩ := bind_ok_inv htake
          simp only [lift, bind_ok] at htake
          split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
        subst o'
        obtain ⟨out', hwr, hout'_len, hout'_octs, -⟩ := owed_write_spec o out hout
        have hmss : o.syn_mss = 0#u16 := hqm1.head_syn_mss (by simp) (by dsimp only [s1]; exact ho)
        have hwrite_reset : Tcp.write_reset mem s1 out = ok (s2, out') := by
          simp only [TcpEffect.Tcp.write_reset_eq]
          rw [htake, bind_ok]
          cases hts : o.ts_present <;>
            simp only [hts, hmss, bne_self_eq_false, TcpEffect.owed_wire_len_reset_eq hmss, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
              fictionet_proto_tcp.segment.Summary.absent_eq, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
            (rw [hwr]; simp only [bind_ok, uncurry_apply_pair, ite_self])
        let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
        have hemit : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
            mem s1 now out = ok (s3, out') := by
          simp only [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq]
          rw [hs1_sc, bind_ok]
          simp [s1, s3, hwrite_reset]
        let t' : Nat := rfc.clock (l ++ [tick]) now
        let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .sendReply t' a r bs
        have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
        have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
          nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
        have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
            some { replies := rest, aborts := [] } := by
          unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
          rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
          simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
        have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
          unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
          rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
        have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
          rw [TcpProtoSpec.HostCalls.toHostLog_append]
          simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
        have hdown_ok : rd.down (.unit hd.requested out'.val) (.reply a.destination a.source bs) := by
          refine ⟨?_, ?_, hrq_proto, ?_, ?_⟩
          · exact hrq_src.trans ha_dest.symm
          · exact hrq_dst.trans ha_src.symm
          · rw [hrq_len]; exact hout'_len.symm
          · rw [hout'_octs, hbs_eq]
        have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) (h ++ [.down (.unit hd.requested out'.val)]) := by
          exact kept_step cfgOf secret tolPpm cfg hkT (allowedOf hnc' hoq' hprs' hnd')
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
        have hqm3 : QueueMatch lw cap s3 rest :=
          (hqm2.frame rfl rfl rfl)
        have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
        exact ⟨s3, out', [ev], hemit, by rw [hhd_len]; exact hout'_len,
          ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
            Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc',
            TcpLayerTopClock.clock_step rfc hclkT
              (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
            hrows2 ▸ keepRows reads rowsBefore, hk'⟩,
          (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
          (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
      · -- unsent
        intro f
        obtain ⟨o', s2, htake, hr_eq, hbs_eq, ha_dest, ha_src, hqm2, hrows2, hrep2, hdef2⟩ :=
          take_owed_pop_spec lw hqm1
        have ho_eq : o' = o := by
          simp only [TcpEffect.Tcp.take_owed_eq] at htake
          dsimp only [s1] at htake
          rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
          obtain ⟨_, _, htake⟩ := bind_ok_inv htake
          obtain ⟨_, _, htake⟩ := bind_ok_inv htake
          simp only [lift, bind_ok] at htake
          split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
        subst ho_eq
        let s3 : Tcp M Bf Rn Rw Ow := { s2 with prepared := .Nothing }
        have huns : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
            mem s1 now f = ok s3 := by
          rw [TcpEffect.Tcp.layer_unsent_not_row mem s1 now f (fun r hr => by simp [s1] at hr)]
          simp only [TcpEffect.Tcp.unsent_chosen_eq]
          rw [hs1_sc, bind_ok]
          simp [s1, s3, htake]
        let t' : Nat := rfc.clock (l ++ [tick]) now
        let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unsentReply t' a r bs (ipRefusalN f)
        have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
        have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
          nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
        have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
            some { replies := rest, aborts := [] } := by
          unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
          rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
          simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
        have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
          unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
          rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
        have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
          rw [TcpProtoSpec.HostCalls.toHostLog_append]
          simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
        have hdown_ok : rd.down (.request hd.requested) (.reply a.destination a.source bs) := by
          refine ⟨?_, ?_, hrq_proto, ?_⟩
          · exact hrq_src.trans ha_dest.symm
          · exact hrq_dst.trans ha_src.symm
          · rw [hrq_len, hbs_eq, owedBytes_len]
        have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) := by
          exact kept_step cfgOf secret tolPpm cfg hkT (allowedOf hnc' hoq' hprs' hnd')
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs]; exact hdown_ok)
        have hqm3 : QueueMatch lw cap s3 rest :=
          (hqm2.frame rfl rfl rfl)
        have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
        exact ⟨s3, [ev], huns,
          ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
            Or.inl (hdef2.trans hclr), hqm3, hoq', hprs', hnd', hnc',
            TcpLayerTopClock.clock_step rfc hclkT
              (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
            hrows2 ▸ keepRows reads rowsBefore, hk'⟩,
          (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
          (fun _ => recov hnc' hoq' hprs' hnd' _)⟩
      · -- deferred: below the clock's ceiling marks DEFERRED_OWED and records
        -- deferred_at; at the ceiling drops the head, logged as `droppedReply`
        have hs1_sc' : Tcp.step_clock mem s1 now = ok (TcpLayerStepClock.effNow s now, s1) := hs1_sc
        have hp1 : s1.prepared = .Reset := rfl
        by_cases hbelow : (TcpLayerStepClock.effNow s now).val < seq.FAR.val - 1
        · have hlt : TcpLayerStepClock.effNow s now < 18446744073709551614#u64 := by
            have hf := seq.FAR_val
            show (TcpLayerStepClock.effNow s now).val < 18446744073709551614
            omega
          let s3 : Tcp M Bf Rn Rw Ow :=
            { s1 with
              prepared := .Nothing, deferred_mask := DEFERRED_OWED,
              deferred_at := TcpLayerStepClock.effNow s now }
          have hdef_call : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
              mem s1 now = ok s3 := by
            simp only [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq]
            rw [hs1_sc', bind_ok]
            simp only [uncurry_apply_pair, hp1, TcpLayerTopClock.far_sub_one_eq, bind_ok, hlt,
              ↓reduceIte]
            simp [s1, s3, hset, lift]
          have hqm3 : QueueMatch lw cap s3 (.reply a r bs :: rest) :=
            (hqm1.frame rfl rfl rfl)
          refine ⟨s3, [], hdef_call, ?_, (fun _ he => by cases he),
            (fun _ => by simp only [List.append_nil]; exact recov hncT hoqT hprsT hndT _)⟩
          simp only [List.append_nil]
          exact ⟨.reply a r bs :: rest, hcl', hsClk_rep.trans hrep_s,
            Or.inr ⟨rfl, hpos1⟩, hqm3, hoqT, hprsT, hndT, hncT, hclkT, keepRows reads rowsBefore, hkT⟩
        · have hge : ¬ TcpLayerStepClock.effNow s now < 18446744073709551614#u64 := by
            have hf := seq.FAR_val
            show ¬ (TcpLayerStepClock.effNow s now).val < 18446744073709551614
            omega
          obtain ⟨o', s2, htake, -, -, -, -, hqm2, hrows2, hrep2, hdef2⟩ :=
            take_owed_pop_spec lw hqm1
          have hs2c : s2.clock = s1.clock := TcpLayerTopClock.take_owed_clock mem s1 htake
          have hdef_call : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
              mem s1 now = ok { s2 with prepared := .Nothing } := by
            simp only [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq]
            rw [hs1_sc', bind_ok]
            simp only [uncurry_apply_pair, hp1, TcpLayerTopClock.far_sub_one_eq, bind_ok, hge,
              ↓reduceIte]
            simp [htake]
          -- the call's clock is the ceiling, the only time the spec drops a reply
          have hceil : rfc.clock (l ++ [tick]) now = 18446744073709551614 :=
            TcpLayerTopClock.clock_ceiling rfc hclkT hclock
              (by rw [hsClk_c]; exact Nat.le_trans (Nat.le_of_not_lt hbelow) (Nat.le_max_right _ _))
          let t' : Nat := rfc.clock (l ++ [tick]) now
          let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .droppedReply t'
          have ht'_eq : t' = 18446744073709551614 := hceil
          have ht'_ge : rfc.latest (l ++ [tick]) ≤ t' := Nat.le_max_right _ _
          have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick] ++ [ev]) :=
            nonDecreasing_snoc cfgOf secret tolPpm cfg hndT rfl ht'_ge
          have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [tick] ++ [ev]) =
              some { replies := rest, aborts := [] } := by
            unfold TcpProtoSpec.HostCalls.owedState at hoqT ⊢
            rw [TcpProtoSpec.HostCalls.owedFrom_append, hoqT]
            simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev, ht'_eq]
          have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick] ++ [ev]) = some [] := by
            unfold TcpProtoSpec.HostCalls.pendingReports at hprsT ⊢
            rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprsT]; rfl
          have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick] ++ [ev])) := by
            rw [TcpProtoSpec.HostCalls.toHostLog_append]
            simpa [TcpProtoSpec.HostCalls.toHostLog, ev] using hncT
          have hk' : Kept rfc rd (l ++ [tick] ++ [ev]) h := by
            have hk1 := kept_step cfgOf secret tolPpm cfg (xs := []) hkT
              (allowedOf hnc' hoq' hprs' hnd')
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs])
            rwa [List.append_nil] at hk1
          exact ⟨{ s2 with prepared := .Nothing }, [ev], hdef_call,
            ⟨rest, hrows2 ▸ hcl', hrep2.trans (hsClk_rep.trans hrep_s),
              Or.inl (hdef2.trans hclr), hqm2.frame rfl rfl rfl, hoq', hprs', hnd', hnc',
              TcpLayerTopClock.clock_step rfc hclkT
                (Nat.le_trans (Nat.le_of_eq (congrArg UScalar.val hs2c)) (Nat.le_max_right _ _)) rfl,
              hrows2 ▸ keepRows reads rowsBefore, hk'⟩,
            (fun e' he' t'' ht'' => by rw [List.mem_singleton] at he'; subst he'; cases ht''; rfl),
            (fun _ => recov hnc' hoq' hprs' hnd' _)⟩

end TcpLayerTop
