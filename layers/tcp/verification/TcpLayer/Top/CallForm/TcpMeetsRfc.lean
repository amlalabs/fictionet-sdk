import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Arrive.SegOf
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Top.CallForm.ClockLog
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.TakeWithCe
import DatagramsInterface.Effect.DatagramAddresses
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Tcp.EndsOf
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Tcp.LayerUnblocked
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.TakesArrive
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Top.CallForm.CookieClosedRows
import LayerDeferred
import TcpLayer.Top.CallForm.OwedRstForm
import TcpLayer.Top.CallForm.OwePush
import TcpLayer.Top.CallForm.SendOfOwedFacts
import TcpLayer.Top.CallForm.HostNoConn
import TcpLayer.Top.CallForm.TopRel
import TcpLayer.Top.CallForm.MeetsRfcPrepare
import TcpLayer.Top.CallForm.MeetsRfcProgress
import TcpLayer.Top.CallForm.MtuClosed
import TcpLayer.Lemmas.Datagram.TypedAddresses

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

private theorem dg_addresses_ok (d : fictionet_interface_datagrams.Datagram (Slice U8)) :
    ∃ src dst net,
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses d = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      (toAddrN src) = (match fictionet_interface_datagrams.Datagram.endpoints d with
        | .V4 x _ => AddressesRoutes.Address.v4 x.bv
        | .V6 x _ => AddressesRoutes.Address.v6 x.bv) ∧
      (toAddrN dst) = (match fictionet_interface_datagrams.Datagram.endpoints d with
        | .V4 _ x => AddressesRoutes.Address.v4 x.bv
        | .V6 _ x => AddressesRoutes.Address.v6 x.bv) ∧
      net = TcpEffect.endpointsNetwork d.endpoints ∧
      ((∃ a b, src = .V4 a ∧ dst = .V4 b ∧
          net = .V4 (core.num.U32.from_be_bytes a) (core.num.U32.from_be_bytes b)) ∨
       (∃ a b, src = .V6 a ∧ dst = .V6 b ∧
          net = .V6 (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b))) :=
  TcpLayerDatagram.dg_typed_addresses d

variable {M Bf Rn Rw Ow : Type}

/-! ## The top theorem -/

/-- `tcp_meets_rfc`, with its relation kept by clearing `too_big` (the Too Big
lesson TCP took for IP): the relation does not read it. -/
theorem tcp_meets_rfc_quiet_of_rows {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR)
    (rowsOk : Rw → Prop) (initialRows : rowsOk s₀.rows)
    (keepRows : ∀ {before after},
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before j) →
        rowsOk before → rowsOk after) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel ∧
      (∀ s l h, Rel s l h → Rel { s with too_big := none } l h) ∧
      ∃ lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
          mem.coreconvertAsMutSelf_OwedSliceOwedInst,
        Rel = topRel mem lw (lw.view s₀.owed).length n s₀
          (TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg) tcpReadingN rowsOk := by
  obtain ⟨view, has_ref, has_mut⟩ := hOwed
  let lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst := ⟨view, has_ref, has_mut⟩
  have hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := hRows
  let cap : Nat := (lw.view s₀.owed).length
  obtain ⟨hstart₀, hcap_add⟩ := hcap (lw.view s₀.owed) (lw.as_ref s₀.owed)
  have hcap_pos : 0 < cap := by omega
  let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
  let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
    tcpReadingN
  let Rel : Tcp M Bf Rn Rw Ow → List (TcpProtoSpec.HostCalls.CallsEv Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Empty Empty Nr) → Prop :=
    topRel mem lw cap n s₀ rfc rd rowsOk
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
  refine ⟨Rel, ?_, ?_, ?_, lw, rfl⟩
  · -- Initial state
    refine ⟨[], ⟨hn, hclosed⟩, hrep, Or.inl hdef,
      { cap_eq := rfl, cap_pos := hcap_pos, cap_add := hcap_add, start_lt := hstart₀,
        len_le := by rw [hlen]; simp, q_len := by rw [hlen]; simp,
        entry := fun _ hk => by simp at hk, syn_mss := fun _ hk => by simp at hk },
      rfl, rfl, .nil, (fun _ hm => by cases hm),
      ⟨Nat.le_max_right _ _, TcpLayerTopClock.latest_nil_lt_far rfc⟩,
      initialRows, ⟨TcpProtoSpec.HostCalls.form_allowed_nil, rfl, rfl, .nil, .nil⟩⟩
  · refine
      { kept := fun ⟨_, _, _, _, _, _, _, _, _, _, _, hk⟩ => hk
        arrive := fun {s l h} now b hrel =>
          (fun hf => by
            obtain ⟨a, s', ha, hh, hdisj⟩ := hf now b hrel
            rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
            · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
            · obtain ⟨hdone, howes, hctl, hrest⟩ := h2
              exact ⟨a, s', ha, hh, Or.inr ⟨hdone, howes, hctl, hrest⟩⟩)
          (?_ : ∀ {s l h} (now : U64)
            (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8))), Rel s l h →
            ∃ a s',
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive s now b = ok (a, s') ∧
              Hands (fun pu b => ∃ proto, b = fictionet_interface_datagrams.Up.Upward
                (fictionet_interface_datagrams.Upward.Transport proto pu.datagram)) b a ∧
              ((∃ es, Rel s' (l ++ es) (h ++ .below b :: answer a) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now) ∧
                (a = .Held → HeldThen (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) rfc (fun _ _ => False) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
                ∀ x, a = .Up x → ∀ why, (fun _ _ => False) why x → ∃ s'' es',
                  (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).refused s' now why = ok s'' ∧
                  Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
                  rfc.At (rfc.clock (l ++ es) now) es' ∧
                  OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∨
               (a = .Done ∧ (OwesPrepare (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now ∨
                  HeldBack (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now) ∧
                rfc.controlOnly l (rd.below (downs h) (.record b)) ∧
                ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
                rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now))))
        call := fun _ q _ _ => q.elim
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        unblocked := ?_
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
      let t : Nat := rfc.clock l now
      have ht_ge : rfc.latest l ≤ t := Nat.le_max_right _ _
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsc : Tcp.step_clock mem s now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, sClk) := by
        rw [TcpLayerStepClock.step_clock_ite]; by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [sClk, hgt]
      have hsClk_rows : sClk.rows = s.rows := by dsimp [sClk]; split <;> rfl
      have steppedRows : rowsOk sClk.rows := hsClk_rows.symm ▸ rowFacts
      have hsClk_rep : sClk.reports_owed = s.reports_owed := by dsimp [sClk]; split <;> rfl
      have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
      have hcl_clk : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n sClk.rows :=
        hsClk_rows ▸ hcl
      have hqm_clk : QueueMatch lw cap sClk q := hclk_qm s q now hqm
      have hdef_clk : sClk.deferred_mask = 0#u8 ∨ (sClk.deferred_mask = DEFERRED_OWED ∧ 0 < sClk.owed_len.val) := by
        rw [hsClk_dm, hsClk_len]; exact hdef_s
      have hclkA : ∀ e : TcpProtoSpec.HostCalls.CallsEv Msg, rfc.time e = some t →
          sClk.clock.val ≤ max (rfc.latest (l ++ [e])) s₀.clock.val ∧
            rfc.latest (l ++ [e]) < seq.FAR.val :=
        fun e he => clkStep now sClk hclk (TcpLayerStepClock.stepped_clock s now) he
      cases b with
      | ProbeDue p pn =>
        have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
            mem s now (.ProbeDue p pn) = ok (.Done, sClk) := by
          simp only [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq]
          rw [hsc, bind_ok]; simp only [uncurry_apply_pair]
        let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
          .unmatchedPath t (toAddrN pn.source) (toAddrN pn.destination) pn.tos.val pn.mtu.val
        have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
          nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
        have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
          unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
          rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
        have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
          unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
          rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
        have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
          rw [TcpProtoSpec.HostCalls.toHostLog_append]
          simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
        have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.ProbeDue p pn) :: answer .Done) :=
          kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
            (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
        exact ⟨.Done, sClk, harr, trivial, Or.inl ⟨[ev],
          ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, steppedRows, hk'⟩,
          (fun e he t' ht' => by rw [List.mem_singleton] at he; subst he; cases ht'; rfl),
          (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
      | Upward u =>
        cases u with
        | Error proto e =>
          have hrep_e := report_closed hRows' sClk n hcl_clk e
          let sClk' : Tcp M Bf Rn Rw Ow := { sClk with too_big := none }
          have harr : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
              mem s now (.Upward (.Error proto e)) = ok (.Done, sClk') := by
            simp only [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq]
            rw [hsc, bind_ok]; simp only [uncurry_apply_pair, hrep_e, bind_ok, sClk']
          let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .unmatchedIcmp t (erroredN e)
          have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
            nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
          have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
            unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
            rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
          have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
            unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
            rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
          have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
            rw [TcpProtoSpec.HostCalls.toHostLog_append]
            simpa [ev, TcpProtoSpec.HostCalls.toHostLog] using hnc
          have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Error proto e)) :: answer .Done) :=
            kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, rd, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
              (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
          exact ⟨.Done, sClk', harr, trivial, Or.inl ⟨[ev],
            ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk,
              (by cases hqm_clk; constructor <;> assumption), hoq', hprs', hnd', hnc', hclkA ev rfl, steppedRows, hk'⟩,
            (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
            (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
        | Transport proto dg =>
          obtain ⟨srcA, dstA, net, haddr, hnet_of, hsrc_eq, hdst_eq, hnetE, hfam⟩ := dg_addresses_ok dg
          obtain ⟨bytes, hbytes, hbytes_val⟩ := dg_datagram_ok dg
          let syns : Syns := if ((match dg.delivery with | .Unicast => false | _ => true)) || (match dg.source_class with | .Broadcast | .Anycast => true | _ => false)
            then Syns.Ignored else Syns.Taken
          have hsyns : syns_of dg = ok syns := TcpLayerHost.syns_of_eq dg
          obtain ⟨ce, hce⟩ := ce_of_ok net dg
          let groupDest := (match dg.delivery with | .Unicast => false | _ => true) || (netSwap (netOf net)).localGroup
          have discardGroup (group : groupDest = true) :
              (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, sClk) := by
            apply TcpLayerHost.arrive_discard_group mem s now proto dg srcA dstA net haddr hnet_of
            cases net <;> exact group
          have htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
              groupDest = false →
              Tcp.take_with_ce mem s net bytes syns ce now = ok (r, s') →
              ∃ c : U32, Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
                mem s now (.Upward (.Transport proto dg)) = ok (.Done, { s' with cookie_ack_mtu := c }) := by
            intro r s' unicast ht
            have hor := Bool.or_eq_false_iff.mp unicast
            have hdeliv : dg.delivery = .Unicast := by
              cases hd : dg.delivery <;> simp_all
            have hgroup : TcpEffect.endpointsGroup dg.endpoints = false := by
              rw [TcpLayerHost.endpoints_group_local net dg haddr hnet_of]
              cases net <;> exact hor.2
            exact arrive_unicast_closed hRows' s n hcl now proto dg net bytes syns ce hdeliv hgroup
              (TcpEffect.network_of_addresses dg haddr hnet_of) hbytes hsyns hce ht
          have htwc := take_with_ce_falls_to_general hRows' s n hcl net bytes syns ce now
          have hsrc_dst_net :
              (match fictionet_interface_datagrams.Datagram.endpoints dg with
                | .V4 s d => TcpProtoSpec.Network.ipv4 d.bv s.bv
                | .V6 s d => TcpProtoSpec.Network.ipv6 d.bv s.bv) = netSwap (netOf net) := by
            subst hnetE; cases dg.endpoints <;> rfl
          have hnet_pair : ∀ (sp dp : UInt16),
              TcpProtoSpec.HostForm.network ⟨⟨toAddrN dstA, dp⟩, ⟨toAddrN srcA, sp⟩⟩ =
                some (netSwap (netOf net)) := by
            intro sp dp
            rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
              simp [TcpProtoSpec.HostForm.network, netSwap, netOf]
          have hbelow_eq :
              rd.below (downs h) (.record (.Upward (.Transport proto dg))) =
                TcpProtoSpec.HostCalls.CallsBelow.host
                  (TcpProtoSpec.HostForm.Below.segment (toAddrN srcA) (toAddrN dstA)
                    { bytes := octsN bytes.val
                      facts :=
                        { segment := ()
                          broadcastDestination :=
                            (match dg.delivery with | .Unicast => false | _ => true) ||
                            (netSwap (netOf net)).localGroup
                          sourceValid :=
                            (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
                            !(netSwap (netOf net)).remoteGroup
                          sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                          more := false
                          ce :=
                            decide ((fictionet_interface_datagrams.Datagram.traffic_class dg).val % 4 = 3)
                          returnRoute := none }
                      ip := { localAddress := toAddrN dstA, ipOptions := [] } }) := by
            dsimp only [rd]
            simp only [← hsrc_eq, ← hdst_eq, hsrc_dst_net, hbytes_val]
            by_cases hc : dg.start.val ≤ dg.end.val ∧ dg.end.val ≤ dg.packet.val.length <;> simp [hc]
          let segIn : TcpProtoSpec.SegmentIn :=
            { bytes := octsN bytes.val
              facts :=
                { segment := ()
                  broadcastDestination :=
                    (match dg.delivery with | .Unicast => false | _ => true) ||
                    (netSwap (netOf net)).localGroup
                  sourceValid :=
                    (match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
                    !(netSwap (netOf net)).remoteGroup
                  sourceUnspecified := TcpProtoSpec.unspecifiedSource (toAddrN srcA)
                  more := false
                  ce :=
                    decide ((fictionet_interface_datagrams.Datagram.traffic_class dg).val % 4 = 3)
                  returnRoute := none }
              ip := { localAddress := toAddrN dstA, ipOptions := [] } }
          obtain ⟨decR, hdec, hdec_post⟩ := TcpLayerCalls.decode_received_total_rfc net bytes
          cases decR with
          | Err decErr =>
            have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Dropped, sClk) :=
              TcpLayerTakeGeneral.of_run mem (.dropped hsc hdec)
            obtain ⟨cArr, harr⟩ : ∃ c : U32, (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                s now (.Upward (.Transport proto dg)) = ok (.Done, { sClk with cookie_ack_mtu := c }) := by
              cases group : groupDest
              · exact htake_arr .Dropped sClk group (htwc.trans htg)
              · exact ⟨sClk.cookie_ack_mtu, discardGroup group⟩
            obtain ⟨errSpec, hrec_raw⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.drop errSpec) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.drop errSpec) hrec_raw'
            let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
              .host (.discarded t (toAddrN srcA) (toAddrN dstA) segIn errSpec)
            have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
              nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
            have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
              unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
              rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
            have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
              unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
              rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
            have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
              rw [TcpProtoSpec.HostCalls.toHostLog_append]
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hnc x hx
              · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                subst hx
                exact ⟨trivial, fun _ => ⟨rfl, netSwap (netOf net), hnet_pair _ _, hrec⟩⟩
            have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
              kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                      TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, segIn])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                      tookAbove, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                      ups, answer])
                (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                      downs, answer])
            exact ⟨.Done, { sClk with cookie_ack_mtu := cArr }, harr, trivial, Or.inl ⟨[ev],
              topRel_cookie_ack_mtu mem (s := sClk) cArr ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, steppedRows, hk'⟩,
              (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
              (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
          | Ok decoded =>
            obtain ⟨seg, hrec_raw, hseg_hdr, hseg_data⟩ := hdec_post
            have hrec_raw' : TcpProtoSpec.Received (netOf net) (octsN bytes.val) (.accept seg) := by
              cases net <;> exact hrec_raw
            have hrec := received_swap (netOf net) (octsN bytes.val) (.accept seg) hrec_raw'
            have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
              have h1 := hrec_raw'.2.2.2.1
              rw [← hrec_raw'.2.2.2.2.2.1, hseg_hdr] at h1
              simpa [Slice.length] using h1
            obtain ⟨sg, hsg, -⟩ := TcpEffect.seg_of_exists decoded (Slice.len bytes)
              (by rw [Slice.len_val]; exact h4do)
            obtain ⟨gseq, gack, gfl, -, -, gtext, -, -⟩ :=
              TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg hsg
            have hseg_seq : seg.header.seq = UInt32.ofNat sg.seq.val := by rw [hseg_hdr, gseq]
            have hseg_ack : seg.header.ack = UInt32.ofNat sg.ack.val := by rw [hseg_hdr, gack]
            have hseg_flags : seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by rw [hseg_hdr, gfl]
            have hseg_text : sg.text.val = seg.data.length := by
              rw [gtext, Slice.len_val, hseg_data, List.length_map, List.length_drop]
            have htext_lt : sg.text.val < 4294967296 := by
              have hmx := hrec_raw'.2.1
              have hle : TcpProtoSpec.maxSegmentLen (netOf net) ≤ TcpProtoSpec.maxIpPayload := by
                cases net <;> simp [netOf, TcpProtoSpec.maxSegmentLen, TcpProtoSpec.maxIpPayload]
              unfold TcpProtoSpec.maxIpPayload at hle
              have hlen_tb : (octsN bytes.val).length = bytes.val.length := List.length_map ..
              rw [hlen_tb] at hmx
              rw [hseg_text, hseg_data, List.length_map, List.length_drop]
              omega
            let arr : TcpProtoSpec.HostForm.Arriving :=
              { source := toAddrN srcA, destination := toAddrN dstA, s := segIn, seg := seg }
            have hacc : arr.Accepted := ⟨netSwap (netOf net), hnet_pair _ _, hrec⟩
            obtain ⟨syns', hsyns', hign⟩ := TcpLayerHost.syn_ignored_rfc dg net sg.flags seg hseg_flags
            rw [hsyns] at hsyns'; obtain rfl := ok_inj hsyns'
            have hign' : syn_ignored sg.flags syns net = ok (TcpProtoSpec.discardsSyn arr.arrival) := by
              rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> exact hign
            have groupEq : TcpProtoSpec.discardsBroadcast arr.arrival = groupDest := rfl
            cases ingress : TcpProtoSpec.Lookup.discardsIngress arr.arrival with
            | true =>
              obtain ⟨cArr, harr⟩ : ∃ c : U32, (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem).arrive
                  s now (.Upward (.Transport proto dg)) = ok (.Done, { sClk with cookie_ack_mtu := c }) := by
                cases group : groupDest
                · have hdisc : TcpProtoSpec.discardsSyn arr.arrival = true := by
                    simpa [TcpProtoSpec.Lookup.discardsIngress, groupEq, group] using ingress
                  rw [hdisc] at hign'
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Ignored, sClk) :=
                    TcpLayerTakeGeneral.of_run mem (.ignored hsc hdec hsg hign')
                  exact htake_arr .Ignored sClk group (htwc.trans htg)
                · exact ⟨sClk.cookie_ack_mtu, discardGroup group⟩
              let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.ignored t arr)
              have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
              have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
              have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
              have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                rw [TcpProtoSpec.HostCalls.toHostLog_append]
                intro x hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hnc x hx
                · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                  subst hx
                  exact ⟨trivial, fun _ => ⟨rfl, hacc, ingress⟩⟩
              have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                        TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                        tookAbove, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                        ups, answer])
                  (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                        downs, answer])
              exact ⟨.Done, { sClk with cookie_ack_mtu := cArr }, harr, trivial, Or.inl ⟨[ev],
                topRel_cookie_ack_mtu mem (s := sClk) cArr ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoq', hprs', hnd', hnc', hclkA ev rfl, steppedRows, hk'⟩,
                (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
            | false =>
              obtain ⟨broadcast, hdisc⟩ := Bool.or_eq_false_iff.mp ingress
              have unicast := groupEq.symm.trans broadcast
              rw [hdisc] at hign'
              let ts_p : Bool := sg.stamps.isSome
              let ts_e : U32 := match sg.stamps with | none => 0#u32 | some p => p.1
              have hts_e : ts_e = TcpLayerTakeGeneral.stampEcr sg := by
                dsimp only [ts_e, TcpLayerTakeGeneral.stampEcr]
                rcases sg.stamps with _ | ⟨v, e⟩ <;> rfl
              have hfind := find_for_closed hRows' sClk n hcl_clk net
                decoded.fields.source_port decoded.fields.destination_port
              by_cases hfull : s.owed_len.val = cap
              · -- Closed-port queue full: Untaken + OwesPrepare + controlOnly (Form 2 Option C)
                have heq_full : sClk.owed_len = Slice.len (lw.view sClk.owed) :=
                  UScalar.eq_of_val_eq (by rw [Slice.len_val, hqm_clk.cap_eq, hsClk_len]; exact hfull)
                have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Untaken, sClk) :=
                  TcpLayerTakeGeneral.of_run mem
                    (.kept hsc hdec hsg hign' (.untaken hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) heq_full))
                have hpos : s.owed_len > 0#usize := by
                  show (0#usize).val < s.owed_len.val; simp; have := hqm.cap_pos; omega
                have hdm : s.deferred_mask = 0#u8 ∨ s.deferred_mask = DEFERRED_OWED :=
                  hdef_s.imp id And.left
                have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
                have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
                  rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
                obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
                have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
                  simpa [hsClk_owed, hsClk_start] using ho
                have hmss := (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
                obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
                have howes : OwesPrepare (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now ∨
                    HeldBack (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem) s now := by
                  by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
                  · -- held: `unblocked` clears the deferral, then `prepare` answers the head
                    right
                    let s1 : Tcp M Bf Rn Rw Ow := { s with deferred_mask := 0#u8, deferred_at := seq.FAR }
                    have hne0' : ¬ ((0#u8 : U8) = DEFERRED_OWED) := by rewrite [DEFERRED_OWED_eq]; decide
                    obtain ⟨t', dm', da', hclen, -, -, -⟩ :=
                      choose_len_closed_owed hRows' lw s1 n now o hcl hpos ho_s (Or.inl rfl)
                        (fun h => absurd h hne0') hmss
                    exact ⟨s1, unblocked_owed s hheld.1,
                      ⟨_, _, prepare_of_choose_len_reset lw hclen rfl (by split <;> exact ho_s) hrq⟩⟩
                  · left
                    obtain ⟨t', dm', da', hclen, -, -, -⟩ :=
                      choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s hdm (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) hmss
                    exact ⟨_, _, prepare_of_choose_len_reset lw hclen rfl (by split <;> exact ho_s) hrq⟩
                obtain ⟨cArr, harr⟩ := htake_arr .Untaken sClk unicast (htwc.trans htg)
                have hctrl : rfc.controlOnly l (rd.below (downs h) (.record (.Upward (.Transport proto dg)))) := by
                  rw [hbelow_eq]
                  obtain ⟨cs, hreads, -⟩ := hostFinished_of_noConn cfgOf secret tolPpm cfg hnc hnd
                  refine ⟨cs, hreads, Or.inl ⟨?_, ?_⟩⟩ <;>
                    simp [TcpProtoSpec.HostForm.held, names_nil_of_noConn hnc]
                -- the call steps the clock and offers nothing: it logs a clock tick
                let tick : TcpProtoSpec.HostCalls.CallsEv Msg := .clockTick t
                have hTick := tickOf t ht_ge hnc hoq hprs hnd
                have hoqT : TcpProtoSpec.HostCalls.owedState (l ++ [tick]) =
                    some { replies := q, aborts := [] } := hTick.1
                have hprsT : TcpProtoSpec.HostCalls.pendingReports (l ++ [tick]) = some [] := hTick.2.1
                have hndT : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [tick]) := hTick.2.2.1
                have hncT : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [tick])) := hTick.2.2.2
                have hk' : Kept rfc rd (l ++ [tick]) (h ++ [.offered (.Upward (.Transport proto dg))]) :=
                  kept_step cfgOf secret tolPpm cfg hk (allowedOf hncT hoqT hprsT hndT)
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.up, ups])
                    (by simp [tick, TcpProtoSpec.HostCalls.CallsEv.down, downs])
                exact ⟨.Done, { sClk with cookie_ack_mtu := cArr }, harr, trivial, Or.inr ⟨rfl, howes, hctrl, [tick],
                  topRel_cookie_ack_mtu mem (s := sClk) cArr ⟨q, hcl_clk, hsClk_rep.trans hrep_s, hdef_clk, hqm_clk, hoqT, hprsT, hndT, hncT,
                    hclkA tick rfl, steppedRows, hk'⟩,
                  (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                  (fun _ => recov hncT hoqT hprsT hndT _)⟩⟩
              · have hlt_cap : sClk.owed_len.val < cap := by have := hqm_clk.len_le; rw [hsClk_len] at *; omega
                have hne_full : ¬ (sClk.owed_len = Slice.len (lw.view sClk.owed)) := fun e => by
                  have := congrArg UScalar.val e; rw [Slice.len_val, hqm_clk.cap_eq] at this; omega
                obtain ⟨ends, hends⟩ : ∃ ends, ends_of net decoded.fields.source_port
                    decoded.fields.destination_port = ok ends := by
                  cases net <;> exact ⟨_, rfl⟩
                have hends_net : netOf ends.network = netSwap (netOf net) := by
                  cases net <;> simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_dest : arr.destination = localAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_src : arr.source = remoteAddrOf ends.network := by
                  rcases hfam with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;>
                    simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;> rfl
                have hends_ports : UInt16.ofNat ends.local_port.val = seg.header.dstPort ∧
                    UInt16.ofNat ends.remote_port.val = seg.header.srcPort := by
                  cases net <;> simp only [TcpEffect.ends_of_eq] at hends <;> obtain rfl := ok_inj hends <;>
                    simp [hseg_hdr]
                obtain ⟨rep, hrep_fn, hrf_rst, hrf_ack, hrf_noack⟩ :=
                  TcpLayerDispatch.reset_for_spec sg seg hseg_seq hseg_flags hseg_text htext_lt
                by_cases hrep_none : rep = .None
                · subst hrep_none
                  obtain ⟨s', howe, hqm', hrows', hrep', hdef'⟩ :=
                    owe_none_spec lw hqm_clk hlt_cap ends ts_p 0#u32 ts_e
                  have hs'c : s'.clock = sClk.clock :=
                    TcpLayerTopClock.owe_none_clock mem _ _ _ _ _ _ _ howe
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') :=
                    TcpLayerTakeGeneral.of_run mem (.kept hsc hdec hsg hign'
                      (.closed hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) hne_full hends hrep_fn (by rw [← hts_e]; exact howe)))
                  obtain ⟨cArr, harr⟩ := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrst_true : seg.header.flags.rst = true := by
                    cases hr : seg.header.flags.rst with
                    | true => rfl
                    | false =>
                      exfalso
                      cases ha : seg.header.flags.ack with
                      | true => cases hrf_ack hr ha
                      | false => obtain ⟨a, heq, -⟩ := hrf_noack hr ha; cases heq
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival none := by
                    simp [TcpProtoSpec.ClosedOk, TcpProtoSpec.HostForm.Arriving.arrival, arr, hdisc, hrst_true]
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg := .host (.closed t arr none)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) = some { replies := q, aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]; rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, fun _ => ⟨rfl, hacc, trivial,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                            TcpProtoSpec.HostCalls.hostBelowToCalls, tookBelow, answer, hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, TcpProtoSpec.HostForm.HostEv.above,
                            tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, TcpProtoSpec.HostForm.HostEv.up,
                            ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down,
                            downs, answer])
                  exact ⟨.Done, { s' with cookie_ack_mtu := cArr }, harr, trivial, Or.inl ⟨[ev],
                    topRel_cookie_ack_mtu mem (s := s') cArr ⟨q, hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, h2⟩ => ⟨hdef'.trans h1, by have := hqm_clk.q_len; have := hqm'.q_len; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', (by rw [hs'c]; exact hclkA ev rfl), hrows' ▸ steppedRows, hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
                · have hrst_false : seg.header.flags.rst = false := by
                    cases hr : seg.header.flags.rst with
                    | false => rfl
                    | true => exact absurd (hrf_rst hr) hrep_none
                  obtain ⟨s', o, howe, ho_ends, ho_rep, hqm', hrows', hrep', hdef', hs'c⟩ :=
                    owe_push_spec lw hqm_clk hlt_cap ends rep hrep_none ts_p 0#u32 ts_e arr hends_dest hends_src
                      (TcpEffect.reset_for_not_advise hrep_fn)
                  have htg : Tcp.take_general mem s net bytes syns ce now = ok (.Closed, s') :=
                    TcpLayerTakeGeneral.of_run mem (.kept hsc hdec hsg hign'
                      (.closed hfind (cookie_overflow_closed hRows' sClk n hcl_clk _ _ _ _ _) (lw.as_ref _) hne_full hends hrep_fn (by rw [← hts_e]; exact howe)))
                  obtain ⟨cArr, harr⟩ := htake_arr .Closed s' unicast (htwc.trans htg)
                  have hrep_ok : TcpProtoSpec.HostForm.ReplyOk arr (some (owedSentSeg o, owedBytes o)) :=
                    ⟨netOf o.ends.network, by rw [ho_ends, hends_net]; exact hnet_pair _ _, owed_encodes o⟩
                  have hrst_ok : TcpProtoSpec.RstFormOk seg (owedSentSeg o) :=
                    owed_rstFormOk sg seg rep o hseg_seq hseg_ack hseg_flags hseg_text htext_lt
                      hrst_false hrep_fn (by rw [ho_ends]; exact hends_ports)
                      (by cases rep <;> exact ho_rep)
                  have hcl_ok : TcpProtoSpec.ClosedOk arr.arrival (some (owedSentSeg o)) := by
                    rw [TcpProtoSpec.ClosedOk, hdisc, broadcast]
                    simp only [TcpProtoSpec.HostForm.Arriving.arrival, arr, hrst_false,
                      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨owedSentSeg o, rfl, hrst_ok⟩
                  let ev : TcpProtoSpec.HostCalls.CallsEv Msg :=
                    .closedOwe t arr (owedSentSeg o) (owedBytes o)
                  have hnd' : TcpProtoSpec.HostCalls.NonDecreasing (l ++ [ev]) :=
                    nonDecreasing_snoc cfgOf secret tolPpm cfg hnd rfl ht_ge
                  have hoq' : TcpProtoSpec.HostCalls.owedState (l ++ [ev]) =
                      some { replies := q ++ [.reply arr (owedSentSeg o) (owedBytes o)], aborts := [] } := by
                    unfold TcpProtoSpec.HostCalls.owedState at hoq ⊢
                    rw [TcpProtoSpec.HostCalls.owedFrom_append, hoq]
                    rfl
                  have hprs' : TcpProtoSpec.HostCalls.pendingReports (l ++ [ev]) = some [] := by
                    unfold TcpProtoSpec.HostCalls.pendingReports at hprs ⊢
                    rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs]; rfl
                  have hnc' : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog (l ++ [ev])) := by
                    rw [TcpProtoSpec.HostCalls.toHostLog_append]
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · exact hnc x hx
                    · simp only [ev, TcpProtoSpec.HostCalls.toHostLog, List.mem_singleton] at hx
                      subst hx
                      exact ⟨trivial, fun _ => ⟨rfl, hacc, hrep_ok,
                        ⟨by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names],
                         by simp [TcpProtoSpec.HostForm.held, TcpProtoSpec.HostForm.names], hcl_ok⟩⟩⟩
                  have hk' : Kept rfc rd (l ++ [ev]) (h ++ .below (.Upward (.Transport proto dg)) :: answer .Done) :=
                    kept_step cfgOf secret tolPpm cfg hk (allowedOf hnc' hoq' hprs' hnd')
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.below, tookBelow, answer,
                            hbelow_eq, arr, segIn])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.above, tookAbove, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.up, ups, answer])
                      (by simp [ev, TcpProtoSpec.HostCalls.CallsEv.down, downs, answer])
                  exact ⟨.Done, { s' with cookie_ack_mtu := cArr }, harr, trivial, Or.inl ⟨[ev],
                    topRel_cookie_ack_mtu mem (s := s') cArr ⟨q ++ [.reply arr (owedSentSeg o) (owedBytes o)],
                      hrows' ▸ hcl_clk, hrep'.trans (hsClk_rep.trans hrep_s),
                      hdef_clk.imp (fun h => hdef'.trans h)
                        (fun ⟨h1, _⟩ => ⟨hdef'.trans h1, by have := hqm'.q_len; simp at this; omega⟩),
                      hqm', hoq', hprs', hnd', hnc', (by rw [hs'c]; exact hclkA ev rfl), hrows' ▸ steppedRows, hk'⟩,
                    (fun e' he' t' ht' => by rw [List.mem_singleton] at he'; subst he'; cases ht'; rfl),
                    (fun _ => recov hnc' hoq' hprs' hnd' _), (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · -- pull
      intro s l h now ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
      have hpull : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
          mem s now = ok (.Nothing, s) := by
        simp only [TcpEffect.Tcp.takes_pull_eq]
        simp [hrep_s]
      refine ⟨.Nothing, s, [], hpull, ?_, (fun _ he => by cases he),
        (fun _ => by rw [List.append_nil]; exact recov hnc hoq hprs hnd _),
        (fun _ h => by cases h)⟩
      rw [List.append_nil, show pulled (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit)
        (Ur := Ur) (Rd := Rd) (Rf := Rf) (Q := Empty) (A := Empty) (N := Nr) .Nothing = [] from rfl,
        List.append_nil]
      exact ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
    · -- prepare
      exact tcp_meets_rfc_prepare mem cfgOf secret tolPpm cfg s₀ n hclock lw hRows' rowsOk keepRows
    · -- unblocked
      intro s l h ⟨q, hcl, hrep_s, hdef_s, hqm, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
      rcases hdef_s with hdm0 | ⟨hdmo, hpos⟩
      · refine ⟨s, ?_, q, hcl, hrep_s, Or.inl hdm0, hqm, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
        show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s
        simp only [TcpEffect.Tcp.layer_unblocked_eq]
        simp [hdm0]
      · have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
        have hmor : (DEFERRED_OWED &&& DEFERRED_ROWS) = 0#u8 := by
          rewrite [DEFERRED_OWED_eq, DEFERRED_ROWS_eq]; decide
        let s1 : Tcp M Bf Rn Rw Ow := { s with deferred_mask := 0#u8, deferred_at := seq.FAR }
        have hunb : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
            mem s = ok s1 := by
          simp only [TcpEffect.Tcp.layer_unblocked_eq]
          simp only [TcpEffect.Tcp.clear_deferred_eq]
          simp [s1, hdmo, hne0, hmor, lift]
        have hqm1 : QueueMatch lw cap s1 q :=
          (hqm.frame rfl rfl rfl)
        exact ⟨s1, hunb, q, hcl, hrep_s, Or.inl rfl, hqm1, hoq, hprs, hnd, hnc, hclk, rowFacts, hk⟩
    · -- wake
      intro s l h ⟨q, hcl, _, hdef_s, hqm, hoq, hprs, hnd, hnc, _, _, _⟩
      have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
      by_cases hpos : s.owed_len > 0#usize
      · rcases hdef_s with hdm0 | ⟨hdmo, _⟩
        · have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok 0#u64 := by
            simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
            simp [hpos, hdm0, hm0, lift]
          exact ⟨0#u64, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
        · have hmoo : (DEFERRED_OWED &&& DEFERRED_OWED) = DEFERRED_OWED := by
            rewrite [DEFERRED_OWED_eq]; decide
          have hne0 : (DEFERRED_OWED != 0#u8) = true := by rewrite [DEFERRED_OWED_eq]; decide
          have hne0' : ¬ (DEFERRED_OWED = 0#u8) := by rewrite [DEFERRED_OWED_eq]; decide
          obtain ⟨w, hw_ed, -⟩ := earliest_deferred_closed hRows' s n hcl hpos hdmo _ (lw.as_ref s.owed)
          have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok w := by
            simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
            simp only [hdmo, hmoo, hne0, hne0', decide_false, lift, bind_ok, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, hw_ed]
          exact ⟨w, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
      · have hdef0 : s.deferred_mask = 0#u8 :=
          hdef_s.resolve_right (fun ⟨_, h⟩ => hpos h)
        have hw : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s = ok seq.FAR := by
          simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
          simp only [hpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl.1]
          simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' s n hcl n.val 0#usize (by simp)
        exact ⟨seq.FAR, hw, fun _ t hnot => absurd (recov hnc hoq hprs hnd t) hnot⟩
    · -- progress
      exact tcp_meets_rfc_progress mem cfgOf secret tolPpm cfg s₀ n lw hRows' rowsOk
  · rintro s l h ⟨q, hc, hr, hd, qm, rest⟩
    exact ⟨q, hc, hr, hd, by cases qm; constructor <;> assumption, rest⟩

theorem tcp_meets_rfc_quiet {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel ∧
      ∀ s l h, Rel s l h → Rel { s with too_big := none } l h := by
  obtain ⟨Rel, starts, meets, learns, _⟩ :=
    tcp_meets_rfc_quiet_of_rows mem cfgOf secret tolPpm cfg s₀ n hOwed hRows hlen hcap
      hrep hdef hclock hn hclosed (fun _ => True) trivial (fun _ _ => trivial)
  exact ⟨Rel, starts, meets, learns⟩

/-- The translated TCP layer (`FictionetLayerTcp`) meets `rfc/tcp`
(`TcpProtoSpec.HostCalls.form`) in the call form (`Machines.Calls.MeetsRfc`)
from any valid initial state `s₀` with empty owed-reset queue and closed rows,
whose clock is below the ceiling `FAR - 1` (`Tcp::new` starts it at `0`). -/
theorem tcp_meets_rfc {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel :=
  let ⟨Rel, h₀, m, _⟩ := tcp_meets_rfc_quiet mem cfgOf secret tolPpm cfg s₀ n hOwed hRows hlen hcap hrep hdef hclock hn hclosed
  ⟨Rel, h₀, m⟩

#print axioms tcp_meets_rfc_quiet
#print axioms tcp_meets_rfc

end TcpLayerTop
