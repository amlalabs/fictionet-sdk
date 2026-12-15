import StackProofs.Top.Glue.PollUdpConfiguredSync
import UdpLayer.Step.Recoverable
import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Lemmas.Sim.Deferred

/-! Shared steady-state relation (`UdpConfiguredStable` / `UdpConfiguredStableRel`)
for the evolving-configuration UDP layer between sync calls, with live
`LayerFactsOf` projection, unconditional `Recoverable`/`OnTime`, sync-exit
bridges, and common `udpPullReading` history extension helpers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredStableCore

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSt (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- All 11 `LayerFactsOf` equations remain valid at any evolved live configuration `live`. -/
theorem layerFactsOf_effective {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (lf : LayerFactsOf c₀ facts₀) (live : Option UdpLiveCfg) :
    LayerFactsOf (cfgWithLive c₀ live) (effectiveConfigFacts facts₀ c₀ live) := by
  cases live with
  | none => exact lf
  | some _ =>
    exact { settings := lf.settings
            send_buffer := lf.send_buffer
            max_send_options := lf.max_send_options
            max_ports := lf.max_ports
            host_addresses := rfl
            send_tunnel_ports := lf.send_tunnel_ports
            local_fragmentation := lf.local_fragmentation
            send_facts := rfl
            host := rfl
            ephemeral := lf.ephemeral
            ephemeral_draw := lf.ephemeral_draw }

/-- Extract `FactsMatchesBase` from `LayerFactsOf`. -/
theorem factsMatchesBase_of_layerFactsOf {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (lf : LayerFactsOf c₀ facts₀) : FactsMatchesBase facts₀ c₀ :=
  ⟨lf.settings, lf.send_buffer, lf.max_send_options, lf.send_tunnel_ports,
    lf.local_fragmentation, lf.host_addresses, lf.host, lf.send_facts⟩

/-- Steady-state evolving-configuration UDP relation (`.synced` + `.normal` + `ReportSlotSound`),
shared by ordinary `MeetsRfc` calls/arrivals/egress and recovered on exit from `sync_sockets_slow`. -/
structure UdpConfiguredStable (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q
  kept : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h
  notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT
  body : UdpSizeNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged
  slotSound : q.res.ReportSlotSound

/-- Existential steady-state relation for `MeetsRfc` and `ParametricJoinedBundle.m₄`. -/
def UdpConfiguredStableRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List UdpConfiguredEvent) (h : List UdpPullHistoryItem) : Prop :=
  ∃ q tagged, UdpConfiguredStable mem c₀ facts₀ n s l h q tagged

theorem UdpConfiguredStable.toConfiguredRel {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredRel mem c₀ facts₀ n s l h q tagged :=
  ⟨st.run, st.kept, .synced (.normal st.notUnfit st.body)⟩

theorem UdpConfiguredStable.count_eq {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    (uRowsSt mem).count s.rows = ok n :=
  st.body.sim.count

theorem UdpConfiguredStable.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged) :
    UdpConfiguredStable mem c₀ facts₀ n { s with too_big := none } l h q tagged :=
  ⟨st.run, st.kept, st.notUnfit,
    ⟨by cases st.body.sim; constructor <;> assumption,
      st.body.agrees, st.body.queueMap, st.body.heads, st.body.fifo,
      st.body.tailsReady, st.body.tagPresent, st.body.emptyReady⟩,
    st.slotSound⟩

theorem UdpConfiguredStableRel.kept {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h :=
  let ⟨_, _, st⟩ := rel; st.kept

theorem UdpConfiguredStableRel.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    UdpConfiguredStableRel mem c₀ facts₀ n { s with too_big := none } l h :=
  let ⟨q, tagged, st⟩ := rel; ⟨q, tagged, st.clear_too_big⟩

/-- Lossless upgrade from static `UdpReportPullRel` to `UdpConfiguredStableRel`. -/
theorem UdpConfiguredStableRel.of_udpReportPullRel {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpPullEvent} {h : List UdpPullHistoryItem}
    (rel : UdpReportPullRel mem c₀ facts₀ n s l h) :
    UdpConfiguredStableRel mem c₀ facts₀ n s (l.map UdpConfiguredEvent.pull) h := by
  obtain ⟨kept, q, tagged, rcr, slotSound⟩ := rel
  obtain ⟨liftedRun, liftedKept⟩ := udpConfiguredForm_lift_pull (c₀ := c₀) rcr.run kept
  exact ⟨{ res := q, live := none }, tagged,
    ⟨liftedRun, liftedKept, rcr.sim.config.send_error,
      ⟨rcr.sim, rcr.agrees, rcr.queueMap, rcr.heads, rcr.fifo,
        rcr.tailsReady, rcr.tagPresent, rcr.emptyReady⟩,
      slotSound⟩⟩

/-- Recover `UdpConfiguredStable` from any synced `UdpConfiguredRel` with `notUnfit` and `ReportSlotSound`
(e.g. the post-state of `sync_sockets_slow_udp_configured_replay` or `check_sources_step`). -/
theorem UdpConfiguredStable.of_synced {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (sm : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
    (slotSound : q.res.ReportSlotSound) :
    UdpConfiguredStable mem c₀ facts₀ n s l h q tagged := by
  cases sm with
  | normal _ body => exact ⟨rel.run, rel.kept, notUnfit, body, slotSound⟩
  | unfit _ err atU _ _ _ _ =>
    cases notUnfit with
    | inl h0 => rw [err] at h0; cases h0
    | inr hne => exact (hne atU).elim

theorem UdpConfiguredStableRel.of_sync_exit {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rel : UdpConfiguredRel mem c₀ facts₀ n s l h q tagged)
    (sm : UdpSizeMode mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged)
    (noErr : s.send_error = none) (slotSound : q.res.ReportSlotSound) :
    UdpConfiguredStableRel mem c₀ facts₀ n s l h :=
  ⟨q, tagged, UdpConfiguredStable.of_synced rel sm (Or.inl noErr) slotSound⟩

/-- `udpConfiguredForm` carries no timestamps, so `latest` is always `0`. -/
theorem udpConfiguredForm_latest (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (l : List UdpConfiguredEvent) :
    (udpConfiguredForm facts₀ c₀).latest l = 0 := by
  induction l with
  | nil => rfl
  | cons _ rest ih => change max 0 ((udpConfiguredForm facts₀ c₀).latest rest) = 0; rw [ih]; rfl

/-- Every event list in `udpConfiguredForm` trivially satisfies `At`. -/
theorem udpConfiguredForm_at (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (t : Nat) (es : List UdpConfiguredEvent) :
    (udpConfiguredForm facts₀ c₀).At t es :=
  fun _ _ _ ht => nomatch ht

/-- Every `UdpConfiguredStable` state is unconditionally `Recoverable` in `udpConfiguredForm`
at any time `now`, draining every queued send and IP error under its live effective configuration. -/
theorem UdpConfiguredStable.recoverable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsSt mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : Nat) :
    (udpConfiguredForm facts₀ c₀).Recoverable l now := by
  let r := udpConfiguredForm facts₀ c₀
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  let measure (state : Udp.Host.RunWithResolution) := 2 * state.pending.length + state.udp.errors.length
  let admissible (packet : Udp.Host.PendingSend) :=
    ∀ host : Udp.Host.State,
      (packet.ended = false ∧ ∃ out, Udp.Host.SendAllowed (sendFactsOf c host.ports host.bootstrap packet.request)
        packet.request (.sent out packet.reportedSource)) ∨
      ∃ reason, Udp.Host.SendAllowed (heldFacts (sendFactsOf c host.ports host.bootstrap packet.request)
        packet.ended) packet.request (.refused reason)
  have finish : ∀ (count : Nat) (state : Udp.Host.RunWithResolution) (hist : List UdpConfiguredEvent),
      measure state = count →
      Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) hist { res := state, live := q.live } →
      state.agrees → state.udp.errors.length ≤ state.udp.host.sent →
      (∀ packet ∈ state.pending, admissible packet) → r.Recoverable hist now := by
    intro count
    induction count using Nat.strong_induction_on with
    | _ count ih =>
      intro state hist measured run agrees enough canSend
      have extend (ev : Udp.Host.ResolutionEvent Msg) (next : Udp.Host.RunWithResolution)
          (step : Udp.Host.ResolutionEvent.step (Message := Msg) fLive state ev next)
          (agrees' : next.agrees)
          (own : r.Own (.pull (.base ev))) (shorter : measure next < count)
          (bound : next.udp.errors.length ≤ next.udp.host.sent)
          (remains : ∀ packet ∈ next.pending, admissible packet) : r.Recoverable hist now := by
        obtain ⟨events, theirs, _, completed⟩ :=
          ih (measure next) shorter next (hist ++ [.pull (.base ev)]) rfl
            (Rfc.Runs.snoc run (show UdpConfiguredEvent.step facts₀ c₀ { res := state, live := q.live }
              (.pull (.base ev)) { res := next, live := q.live } from ⟨rfl, step⟩))
            agrees' bound remains
        refine ⟨.pull (.base ev) :: events, ?_, (fun _ _ _ ht => nomatch ht), ?_⟩
        · intro e mem'; rcases List.mem_cons.mp mem' with rfl | later
          · exact own
          · exact theirs e later
        · simpa only [List.append_assoc, List.singleton_append] using completed
      cases errors : state.udp.errors with
      | cons reason rest =>
        let next : Udp.Host.RunWithResolution :=
          { state with udp := { state.udp with host := { state.udp.host with sent := state.udp.host.sent - 1 }, errors := rest } }
        have positive : 0 < state.udp.host.sent := by rw [errors] at enough; simp only [List.length_cons] at enough; omega
        have delivery : Udp.Host.RunStep (Message := Msg) state.udp (.deliverError reason) next.udp :=
          Udp.Host.runStep_deliverError_iff.mpr ⟨⟨[], rest, errors, rfl⟩, ⟨positive, rfl, rfl⟩, rfl, rfl⟩
        apply extend (.ordinary (.deliverError reason)) next ⟨agrees, agrees, trivial, delivery, rfl⟩ agrees ⟨rfl, rfl⟩
        · simp only [measure, next, ← measured, errors, List.length_cons]; omega
        · simp only [next]; rw [errors, List.length_cons] at enough; omega
        · exact canSend
      | nil =>
        cases pending : state.pending with
        | nil => exact ⟨[], by simp, by simp [Rfc.From], { res := state, live := q.live }, by simpa using run, pending, errors⟩
        | cons packet rest =>
          have first : state.udp.sending = packet.taken :: rest.map Udp.Host.PendingSend.taken := by
            rw [← agrees, pending, List.map_cons]
          have later : ∀ queued ∈ rest, admissible queued := fun queued hm => canSend queued (by rw [pending]; exact List.mem_cons_of_mem _ hm)
          by_cases failed : ∃ token, packet.resolution = .failed token
          · obtain ⟨token, debt⟩ := failed
            let next : Udp.Host.RunWithResolution :=
              { udp := { state.udp with
                  host := { state.udp.host with sent := state.udp.host.sent + 1 },
                  errors := [.addressUnreachable6],
                  sending := rest.map Udp.Host.PendingSend.taken },
                pending := rest }
            have refill : Udp.Host.QueueResolutionError state.udp state.pending next.udp next.pending := by
              rw [pending]; exact Udp.Host.QueueResolutionError.queue state.udp packet [] rest token debt errors first
            apply extend .refill next ⟨agrees, rfl, refill⟩ rfl ⟨rfl, rfl⟩
            · simp only [measure, next, ← measured, pending, errors, List.length_cons, List.length_nil]; omega
            · simp [next]
            · exact later
          · have sendable : packet.resolution.isFailed = false := by
              cases status : packet.resolution with
              | ready => rfl
              | waiting _ => rfl
              | failed token => exact (failed ⟨token, status⟩).elim
            have available := canSend packet (by rw [pending]; exact List.mem_cons_self) state.udp.host
            let sf := sendFactsOf c state.udp.host.ports state.udp.host.bootstrap packet.request
            rcases available with ⟨hend, out, allowed⟩ | ⟨reason, allowed⟩
            · have first' : state.udp.sending = ⟨packet.request, packet.reportedSource, false⟩ :: rest.map Udp.Host.PendingSend.taken := by
                rw [first, Udp.Host.PendingSend.taken, hend]
              let event : Udp.Host.Ev Msg := .send sf packet.request packet.reportedSource out
              let next : Udp.Host.RunWithResolution :=
                { udp := { state.udp with
                    host := { state.udp.host with sent := state.udp.host.sent + 1 },
                    sending := rest.map Udp.Host.PendingSend.taken },
                  pending := rest }
              have factual : event.Factual fLive state.udp := by change sf = fLive.sendFacts _ _ _; rw [hSf]
              have sent : Udp.Host.RunStep state.udp event next.udp :=
                Udp.Host.runStep_send_iff.mpr ⟨⟨[], _, first', rfl⟩, ⟨allowed, rfl⟩, rfl, rfl⟩
              apply extend (.ordinary event) next
                ⟨agrees, rfl, factual, sent, [], packet, rest, pending, rfl, hend, sendable, rfl⟩ rfl ⟨rfl, rfl⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]; omega
              · exact Nat.le_trans enough (Nat.le_succ _)
              · exact later
            · let event : Udp.Host.Ev Msg := refuseEv sf packet.request packet.reportedSource packet.ended reason
              let next : Udp.Host.RunWithResolution :=
                { udp := { state.udp with sending := rest.map Udp.Host.PendingSend.taken }, pending := rest }
              have factual : event.Factual fLive state.udp := refuseEv_factual (by rw [hSf])
              have refused : Udp.Host.RunStep state.udp event next.udp := refuseEv_step (pre := []) first allowed
              have occurrences : Udp.Host.pendingSendsStep state.udp.host event state.pending next.pending := by
                rw [pending]; exact refuseEv_pending (earlier := []) rfl rfl sendable
              apply extend (.ordinary event) next ⟨agrees, rfl, factual, refused, occurrences⟩ rfl
                ⟨show (refuseEv sf packet.request packet.reportedSource packet.ended reason).below.map Sum.inl = [] by
                    rw [refuseEv_below]; rfl,
                  by show ((refuseEv sf packet.request packet.reportedSource packet.ended reason).above.map
                      (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit)) = []
                     rw [refuseEv_above]; rfl⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]; omega
              · exact enough
              · exact later
  refine finish (measure q.res) q.res l rfl (by cases q; exact st.run) st.body.agrees st.body.sim.sentBound ?_
  intro packet present
  have fromQueue : packet.taken ∈ q.res.udp.sending := by
    rw [← st.body.agrees]; exact List.mem_map.mpr ⟨packet, present, rfl⟩
  exact send_allowed_in_sim rows st.body.sim packet.taken fromQueue

/-- Immediate `OnTime` discharge from post-step `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.onTime {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s' : UdpState}
    {l es : List UdpConfiguredEvent} {h' : List UdpPullHistoryItem}
    {q' : RunWithConfig} {tagged' : List (Usize × Udp.Host.PendingSend)}
    (st' : UdpConfiguredStable mem c₀ facts₀ n s' (l ++ es) h' q' tagged')
    (rows : RowsOk (uRowsSt mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (t0 t1 : Nat) :
    OnTime (udpConfiguredForm facts₀ c₀) l es t0 t1 :=
  fun _ => st'.recoverable rows hSendFacts t0

/-- Append ordinary `Udp.Host.ResolutionEvent`s and projected history step onto `udpConfiguredForm`. -/
theorem kept_append_cfg_base_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {h step : List UdpPullHistoryItem}
    {events : List (Udp.Host.ResolutionEvent Msg)}
    (before : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h)
    (allowed : (udpConfiguredForm facts₀ c₀).Allowed (l ++ events.map (fun e => .pull (.base e))))
    (below : events.flatMap Udp.Host.ResolutionEvent.below = tookBelow udpPullReading h step)
    (above : (events.flatMap Udp.Host.ResolutionEvent.above).map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit) =
      tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step)
      ((events.flatMap Udp.Host.ResolutionEvent.up).map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool)))
    (down : List.Forall₂ udpPullReading.down (downs step) (events.flatMap Udp.Host.ResolutionEvent.down)) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading (l ++ events.map (fun e => .pull (.base e))) (h ++ step) := by
  have flatMap_map : ∀ {A B C : Type} (xs : List A) (f : A → List B) (g : B → C),
      xs.flatMap (fun a => (f a).map g) = (xs.flatMap f).map g := by
    intro A B C xs f g; induction xs <;> simp_all
  refine kept_append_cfg_events before allowed ?_ ?_ ?_ ?_
  · rw [List.flatMap_map]; exact below
  · rw [List.flatMap_map]
    change events.flatMap (fun e => e.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit)) = _
    rw [flatMap_map]; exact above
  · change List.Forall₂ udpPullReading.up (ups step) ((events.map (fun e => UdpConfiguredEvent.pull (.base e))).flatMap _)
    rw [List.flatMap_map]; change List.Forall₂ udpPullReading.up (ups step) (events.flatMap (fun e => e.up.map Sum.inl))
    rw [flatMap_map]; exact up
  · change List.Forall₂ udpPullReading.down (downs step) ((events.map (fun e => UdpConfiguredEvent.pull (.base e))).flatMap _)
    rw [List.flatMap_map]; exact down

/-- Append an addressed report pull (`udpAddressedPullEvents report es`) onto `udpConfiguredForm`,
matching `udpPullReading` byte-for-byte. -/
theorem kept_append_cfg_addressed_pull {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {report : layer.Pulled Ab} {events : List (Udp.Host.ResolutionEvent Msg)}
    (before : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l h)
    (allowed : (udpConfiguredForm facts₀ c₀).Allowed (l ++ (udpAddressedPullEvents report events).map .pull))
    (below : events.flatMap Udp.Host.ResolutionEvent.below = [])
    (above : events.flatMap Udp.Host.ResolutionEvent.above = [])
    (made : List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled report : List UdpBaseHistoryItem))
      (events.flatMap Udp.Host.ResolutionEvent.up))
    (down : events.flatMap Udp.Host.ResolutionEvent.down = []) :
    Kept (udpConfiguredForm facts₀ c₀) udpPullReading
      (l ++ (udpAddressedPullEvents report events).map .pull)
      (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) := by
  have flatMap_map : ∀ {A B C : Type} (xs : List A) (f : A → List B) (g : B → C),
      xs.flatMap (fun a => (f a).map g) = (xs.flatMap f).map g := by
    intro A B C xs f g; induction xs <;> simp_all
  refine kept_append_cfg_events before allowed ?_ ?_ ?_ ?_
  · unfold udpAddressedPullEvents; dsimp only
    rw [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map]
    change [] ++ events.flatMap Udp.Host.ResolutionEvent.below = []; exact below
  · unfold udpAddressedPullEvents; dsimp only
    rw [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map]
    change [Sum.inr ()] ++ events.flatMap (fun e => e.above.map Sum.inl) = [Sum.inr ()]
    rw [flatMap_map, above]; rfl
  · let outputs := events.flatMap Udp.Host.ResolutionEvent.up
    have hProj : events.flatMap (fun e => e.up.map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool)) =
        outputs.map Sum.inl := flatMap_map events Udp.Host.ResolutionEvent.up Sum.inl
    change List.Forall₂ udpPullReading.up [.answer (.inr report)]
      (((udpAddressedPullEvents report events).map UdpConfiguredEvent.pull).flatMap _)
    unfold udpAddressedPullEvents; dsimp only
    rw [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map]
    cases report with
    | Nothing =>
      have hNil : outputs = [] := List.length_eq_zero_iff.mp made.length_eq.symm
      change List.Forall₂ udpPullReading.up [.answer (.inr .Nothing)]
        ([Sum.inr false] ++ events.flatMap (fun e => e.up.map Sum.inl))
      rw [hProj, hNil]; exact .cons rfl .nil
    | Taken =>
      have hNil : outputs = [] := List.length_eq_zero_iff.mp made.length_eq.symm
      change List.Forall₂ udpPullReading.up [.answer (.inr .Taken)]
        ([Sum.inr true] ++ events.flatMap (fun e => e.up.map Sum.inl))
      rw [hProj, hNil]; exact .cons rfl .nil
    | Up x =>
      change List.Forall₂ Udp.Host.udpResolutionReading.up [.record x] outputs at made
      rcases outputs with _ | ⟨out, rest⟩
      · cases made
      · cases made with
        | cons h1 h2 =>
          cases h2
          change List.Forall₂ udpPullReading.up [.answer (.inr (.Up x))]
            ([] ++ events.flatMap (fun e => e.up.map Sum.inl))
          rw [hProj]; exact .cons h1 .nil
  · change List.Forall₂ udpPullReading.down []
      (((udpAddressedPullEvents report events).map UdpConfiguredEvent.pull).flatMap _)
    unfold udpAddressedPullEvents; dsimp only
    rw [List.map_cons, List.flatMap_cons, List.map_map, List.flatMap_map]
    change List.Forall₂ udpPullReading.down [] ([] ++ events.flatMap Udp.Host.ResolutionEvent.down)
    rw [down]; exact .nil

/-- Preserve `UdpConfiguredStable` across any receive-only / send-queue-preserving step. -/
theorem UdpConfiguredStable.same_send_queues {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l l' : List UdpConfiguredEvent} {h h' : List UdpPullHistoryItem}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    (hLv : q'.live = q.live)
    (run' : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l' q')
    (kept' : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l' h')
    (sim' : Sim mem (cfgWithLive c₀ q'.live) next q'.res.udp (ups (projectUdpHistory h')) n)
    (agrees' : q'.res.agrees) (pending' : q'.res.pending = q.res.pending)
    (slot' : q'.res.ReportSlotSound) :
    UdpConfiguredStable mem c₀ facts₀ n next l' h' q' tagged := by
  have rowBefore {i sock} (read : (uRowsSt mem).row next.rows i = ok (some sock)) :
      ∃ old, (uRowsSt mem).row s.rows i = ok (some old) ∧ sock.tx = old.tx ∧ sock.wait_v6 = old.wait_v6 := by
    rcases queues i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, tx, wait⟩
    · rw [absent] at read; cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, tx, wait⟩
  obtain ⟨_, seen, _, _⟩ := sim'.rows
  refine ⟨run', kept', sim'.config.send_error, ⟨sim', agrees', st.body.queueMap.trans pending'.symm, ?_, ?_,
    st.body.tailsReady, ?_, ?_⟩, slot'⟩
  · intro i sock inside read nonempty
    obtain ⟨old, oldRead, tx, wait⟩ := rowBefore read
    rw [tx] at nonempty; rw [wait]; exact st.body.heads i old inside oldRead nonempty
  · intro i sock inside read
    obtain ⟨old, oldRead, tx, _⟩ := rowBefore read
    have recv := seen i sock inside read
    refine ⟨recv.handle, recv.rx, ?_⟩
    rw [tx, hLv]; exact (st.body.fifo i old inside oldRead).tx
  · intro entry member
    obtain ⟨inside, old, read⟩ := st.body.tagPresent entry member
    rcases queues entry.1 with ⟨absent, _⟩ | ⟨_, sock, _, newRead, _, _⟩
    · rw [absent] at read; cases Library.ok_inj read
    · exact ⟨inside, sock, newRead⟩
  · intro i sock inside slot empty
    obtain ⟨old, oldRead, tx, wait⟩ := rowBefore slot
    rw [tx] at empty; rw [wait]; exact st.body.emptyReady i old inside oldRead empty

/-- Preserve `UdpConfiguredStable` across sender-selection deferral updates (`SelectKept`). -/
theorem UdpConfiguredStable.selected {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {now : U64}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsSt mem))
    (sim' : Sim mem (cfgWithLive c₀ q.live) next q.res.udp (ups (projectUdpHistory h)) n)
    (kept : SelectKept mem s next n now) :
    UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  refine st.same_send_queues ?_ rfl st.run st.kept sim' st.body.agrees rfl st.slotSound
  rcases kept with ⟨sameRows, _⟩ | ⟨_, _, _, readback⟩
  · rw [sameRows]; exact SameSendQueues.refl rows s.rows
  · intro i
    by_cases inside : i.val < n.val
    · obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      obtain ⟨absent, present⟩ := readback i inside
      cases old with
      | none => exact .inl ⟨access.row, absent access.row⟩
      | some old => exact .inr ⟨old, { old with deferred := false }, access.row, present old access.row, rfl, rfl⟩
    · have past := Nat.le_of_not_gt inside
      exact .inl ⟨rows.past s.rows n i st.body.sim.count past, rows.past next.rows n i sim'.count past⟩

/-- Record an upper-layer refusal (`.above (.refusal reason)`) on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.upper_refusal {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsSt mem)) (reason : Ur) :
    UdpConfiguredStable mem c₀ facts₀ n s
      (l ++ [.pull (.base (.ordinary .upperRefusal))])
      (h ++ [.above (.refusal reason)]) q tagged := by
  have step : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.ordinary .upperRefusal) q.res :=
    ⟨st.body.agrees, st.body.agrees, trivial, rfl, rfl⟩
  have run' := Rfc.Runs.snoc st.run (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary .upperRefusal))) q from ⟨rfl, step⟩)
  have kept' := kept_append_cfg_base_events (events := [.ordinary .upperRefusal]) (step := [.above (.refusal reason)])
    st.kept ⟨q, run'⟩ rfl rfl .nil .nil
  refine st.same_send_queues (SameSendQueues.refl rows s.rows) rfl run' kept' ?_ st.body.agrees rfl st.slotSound
  rw [projectUdpHistory_append, ups_append]
  change Sim mem (cfgWithLive c₀ q.live) s q.res.udp (ups (projectUdpHistory h) ++ []) n
  rw [List.append_nil]; exact st.body.sim

/-- `udpPullReading.above` on an ordinary call `.inl request` reads `callOf` over `ups (projectUdpHistory h)`. -/
theorem udpPullReading_above_call_inl (h : List UdpPullHistoryItem) (request : Qy) :
    udpPullReading.above (ups h) (.call (.inl request)) = .inl (callOf (ups (projectUdpHistory h)) request) := by
  dsimp only [udpPullReading, Udp.Host.udpResolutionReading]
  rw [← udpReading_above_call_eq (ups (projectUdpHistory h)) request]
  apply congrArg Sum.inl
  apply congrArg (fun p => Udp.Host.udpReading.above p (.call request))
  induction h with
  | nil => rfl
  | cons x xs ih =>
    unfold projectUdpHistory at ih ⊢
    cases x with
    | up t => cases t with
      | record v => exact congrArg (List.cons _) ih
      | answer a => cases a with
        | inl v => exact congrArg (List.cons _) ih
        | inr p => cases p with
          | Up v => exact congrArg (List.cons _) ih
          | Taken => exact ih
          | Nothing => exact ih
      | never r => exact congrArg (List.cons _) ih
    | above a => cases a with
      | unit _ _ | request _ | refusal _ => exact ih
      | call c => cases c <;> exact ih
    | lost t => cases t with
      | record _ | never _ => exact ih
      | answer a => cases a with
        | inl _ => exact ih
        | inr p => cases p <;> exact ih
    | below _ | offered _ | unsent _ | down _ | deferred _ | released | failedUp _ | failed _ | resolving _ | waiting _ =>
      exact ih

/-- Shared helper lifting `HostAnswer` ordinary calls (`Close`, `Query`, `Receive`, `EndBootstrap`)
onto `UdpConfiguredStable` under `udpPullReading`. -/
theorem UdpConfiguredStable.host_call {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    {request : Qy} {answer : An} {event : Udp.Host.Event Msg} {reply : Udp.Host.Result Msg}
    {after : Udp.Host.Run}
    (effect : HostAnswer mem (cfgWithLive c₀ q.live) q.res.udp.host event reply after.host answer next after
      (ups (projectUdpHistory h)) n)
    (noEnd : ∀ p, event = .permitBootstrap p → reply = .bootstrap .permitted → False)
    (fact : (Udp.Host.Ev.step event reply).Factual (effectiveConfigFacts facts₀ c₀ q.live) q.res.udp)
    (sending : after.sending = q.res.udp.sending) (errors : after.errors = q.res.udp.errors)
    (ephemeral : after.ephemeralBinds =
      Udp.Host.nextEphemeralBinds (Message := Msg) q.res.udp.ephemeralBinds event reply)
    (readCall : (Udp.Host.Ev.step event reply).above = [callOf (ups (projectUdpHistory h)) request])
    (reads : (Udp.Host.Ev.step event reply).below = [])
    (writes : (Udp.Host.Ev.step event reply).down = [])
    (replies : (Udp.Host.Ev.step event reply).up = [.result reply]) :
    UdpConfiguredStable mem c₀ facts₀ n next
      (l ++ [.pull (.base (.ordinary (.step event reply)))])
      (h ++ [.above (.call (.inl request)), .up (.answer (.inl answer))])
      { q with res := { q.res with udp := after } } tagged := by
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp (.step event reply) after :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by subst event; cases readCall
        unreachable := fun _ _ _ eq => by subst event; cases readCall
        step := effect.step
        sending := sending.trans (Udp.Host.sending_after_eq_self noEnd _).symm
        errors := errors
        ephemeral_binds := ephemeral }
  have agrees : ({ q.res with udp := after } : Udp.Host.RunWithResolution).agrees :=
    st.body.agrees.trans sending.symm
  have step : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.ordinary (.step event reply)) { q.res with udp := after } :=
    ⟨st.body.agrees, agrees, fact, ordinary, (Udp.Host.pending_after_eq_self noEnd _).symm⟩
  have run' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary (.step event reply))))
      { q with res := { q.res with udp := after } } from ⟨rfl, step⟩)
  have kept' := kept_append_cfg_base_events
    (events := [.ordinary (.step event reply)])
    (step := [.above (.call (.inl request)), .up (.answer (.inl answer))])
    st.kept ⟨_, run'⟩
    (by change (Udp.Host.Ev.step event reply).below.map Sum.inl ++ [] = []; rw [reads]; rfl)
    (by
      change ((Udp.Host.Ev.step event reply).above ++ []).map Sum.inl =
        [udpPullReading.above (ups h) (.call (.inl request))]
      rw [List.append_nil, readCall, List.map_singleton, udpPullReading_above_call_inl])
    (by
      change List.Forall₂ udpPullReading.up [.answer (.inl answer)]
        (((Udp.Host.Ev.step event reply).up ++ []).map Sum.inl)
      rw [replies, List.append_nil, List.map_singleton]
      exact .cons ((udpReading_up_iff (.answer answer) (.result reply)).2 effect.answer) .nil)
    (by change List.Forall₂ udpPullReading.down [] ((Udp.Host.Ev.step event reply).down ++ []); rw [writes]; exact .nil)
  refine st.same_send_queues queues rfl run' kept' ?_ agrees rfl
    (st.slotSound.ordinary step (fun _ h => by cases h))
  rw [projectUdpHistory_append, ups_append]
  exact effect.sim

end ConfiguredStableCore

#print axioms layerFactsOf_effective
#print axioms factsMatchesBase_of_layerFactsOf
#print axioms UdpConfiguredStable.toConfiguredRel
#print axioms UdpConfiguredStable.count_eq
#print axioms UdpConfiguredStable.clear_too_big
#print axioms UdpConfiguredStableRel.kept
#print axioms UdpConfiguredStableRel.clear_too_big
#print axioms UdpConfiguredStableRel.of_udpReportPullRel
#print axioms UdpConfiguredStable.of_synced
#print axioms UdpConfiguredStableRel.of_sync_exit
#print axioms udpConfiguredForm_latest
#print axioms udpConfiguredForm_at
#print axioms UdpConfiguredStable.recoverable
#print axioms UdpConfiguredStable.onTime
#print axioms kept_append_cfg_base_events
#print axioms kept_append_cfg_addressed_pull
#print axioms UdpConfiguredStable.same_send_queues
#print axioms UdpConfiguredStable.selected
#print axioms UdpConfiguredStable.upper_refusal
#print axioms udpPullReading_above_call_inl
#print axioms UdpConfiguredStable.host_call

end StackGlue.Poll
