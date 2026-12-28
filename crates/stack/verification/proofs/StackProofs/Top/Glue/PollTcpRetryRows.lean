import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_waiting_for_v6
import StackProofs.Top.Glue.PollTcpEmitRows
import TcpLayer.Effect.Tcp.LayerDeferred
import TcpLayer.Effect.Tcp.LayerUnsent
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.TooLargeChosen

/-! TCP refusal and deferral keep the actual writebacks of related tables. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}
local notation "Host" => Tcp M B G C O
local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem finish_chosen_rows {host next : Host} {rows other : C} {index : Usize}
    (same : RowsAgree rowOps rows other)
    (run : (do
      let cursor ← index + 1#usize
      let count ← (rowOps).count rows
      if cursor < count then
        ok ({ host with rows, turn := cursor, prepared := .Nothing } : Host)
      else ok { host with rows, turn := 0#usize, prepared := .Nothing }) = ok next) :
    (do
      let cursor ← index + 1#usize
      let count ← (rowOps).count other
      if cursor < count then
        ok ({ host with rows := other, turn := cursor, prepared := .Nothing } : Host)
      else ok { host with rows := other, turn := 0#usize, prepared := .Nothing }) =
      ok ({ next with rows := other } : Host) ∧ RowsAgree rowOps next.rows other := by
  obtain ⟨cursor, advanced, run⟩ := Library.bind_ok_inv run
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  by_cases inside : cursor < count
  · rw [ite_eq_left inside] at run
    cases Library.ok_inj run
    exact ⟨by simp only [advanced, ← same.count, counted, Std.bind_ok, inside, ↓reduceIte], same⟩
  · rw [ite_eq_right inside] at run
    cases Library.ok_inj run
    exact ⟨by simp only [advanced, ← same.count, counted, Std.bind_ok, inside, ↓reduceIte], same⟩

private theorem unsent_chosen_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    (run : Tcp.unsent_chosen tcp host now = ok next) :
    ∃ written, Tcp.unsent_chosen tcp { host with rows := other } now =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  let clock := TcpLayerStepClock.effNow host now
  let stepped : Host := { host with clock }
  have clockSame : TcpLayerStepClock.effNow ({ host with rows := other } : Host) now = clock := rfl
  simp only [TcpEffect.Tcp.unsent_chosen_eq, TcpLayerStepClock.step_clock_eq,
    TcpLayerStepClock.stepped_eq, clockSame, Std.bind_ok, uncurry_apply_pair] at run ⊢
  cases prepared : host.prepared with
  | Nothing =>
    rw [prepared] at run
    dsimp only at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | Reset =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨⟨owed, rest⟩, took, returns⟩ := Library.bind_ok_inv run
    have replay := TcpEffect.Tcp.take_owed_rows other took
    dsimp only at replay
    have kept := TcpLayerTopTimersBurst.take_owed_rows tcp _ took
    cases Library.ok_inj returns
    exact ⟨other, by rw [replay, Std.bind_ok, uncurry_apply_pair], kept ▸ same⟩
  | Row index =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨row, put, putOther, read, readOther, back⟩ := same.borrow law index
    simp only [read, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readOther, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨written, wrote, finish⟩ := Library.bind_ok_inv run
    cases row with
    | none =>
      cases Library.ok_inj wrote
      simp only [Std.bind_ok]
      exact ⟨_, finish_chosen_rows (host := stepped) (index := index) back finish⟩
    | some conn =>
      dsimp only
      obtain ⟨_, readClock, wrote⟩ := Library.bind_ok_inv wrote
      obtain ⟨_, sent, wrote⟩ := Library.bind_ok_inv wrote
      obtain ⟨changed, refused, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      simp only [clock, readClock, sent, refused, Std.bind_ok]
      exact ⟨_, finish_chosen_rows (host := stepped) (index := index) (back changed) finish⟩

/-- The deferred reservation updates the same observable row and advances
the same turn, retaining the table returned by each borrow. -/
theorem tcp_deferred_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred tcp host now =
      ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
      tcp { host with rows := other } now = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  let clock := TcpLayerStepClock.effNow host now
  let stepped : Host := { host with clock }
  have clockSame : TcpLayerStepClock.effNow ({ host with rows := other } : Host) now = clock := rfl
  simp only [TcpEffect.Tcp.layer_deferred_eq, TcpEffect.Tcp.deferred_chosen_eq,
    TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq, clockSame, Std.bind_ok,
    uncurry_apply_pair] at run ⊢
  cases prepared : host.prepared with
  | Nothing =>
    rw [prepared] at run
    dsimp only at run ⊢
    cases Library.ok_inj run
    exact ⟨other, rfl, same⟩
  | Reset =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨limit, read, finish⟩ := Library.bind_ok_inv run
    rw [read, Std.bind_ok]
    by_cases early : clock < limit
    · have nativeEarly : TcpLayerStepClock.effNow host now < limit := early
      rw [ite_eq_left nativeEarly] at finish
      rw [ite_eq_left early]
      simp only [TcpEffect.Tcp.chosen_owed_eq, lift, Std.bind_ok] at finish ⊢
      cases Library.ok_inj finish
      exact ⟨other, rfl, same⟩
    · have nativeLate : ¬ TcpLayerStepClock.effNow host now < limit := early
      rw [ite_eq_right nativeLate] at finish
      rw [ite_eq_right early]
      obtain ⟨⟨owed, rest⟩, took, returns⟩ := Library.bind_ok_inv finish
      have replay := TcpEffect.Tcp.take_owed_rows other took
      dsimp only at replay
      have kept := TcpLayerTopTimersBurst.take_owed_rows tcp _ took
      cases Library.ok_inj returns
      exact ⟨other, by rw [replay, Std.bind_ok, uncurry_apply_pair], kept ▸ same⟩
  | Row index =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨row, put, putOther, read, readOther, back⟩ := same.borrow law index
    simp only [read, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readOther, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨⟨written, built⟩, wrote, finish⟩ := Library.bind_ok_inv run
    let armed : Host := { stepped with
      built := built
      deferred_mask := host.deferred_mask ||| DEFERRED_ROWS
      deferred_at := clock }
    cases row with
    | none =>
      cases Library.ok_inj wrote
      simp only [Std.bind_ok, uncurry_apply_pair, lift]
      simp only [Std.bind_ok, uncurry_apply_pair, lift] at finish
      exact ⟨_, finish_chosen_rows (host := armed) (index := index) back finish⟩
    | some conn =>
      dsimp only
      obtain ⟨updated, deferred, wrote⟩ := Library.bind_ok_inv wrote
      obtain ⟨started, wait, wrote⟩ := Library.bind_ok_inv wrote
      obtain ⟨waiting, marked, wrote⟩ := Library.bind_ok_inv wrote
      cases Library.ok_inj wrote
      simp only [clock, deferred, wait, marked, lift, Std.bind_ok, uncurry_apply_pair]
      simp only [Std.bind_ok, uncurry_apply_pair, lift] at finish
      exact ⟨_, finish_chosen_rows (host := armed) (index := index) (back _) finish⟩

private theorem too_large_chosen_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    {limit : icmp.Limit} (run : Tcp.too_large_chosen tcp host now limit = ok next) :
    ∃ written, Tcp.too_large_chosen tcp { host with rows := other } now limit =
      ok { next with rows := written } ∧ RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.too_large_chosen_eq] at run ⊢
  cases prepared : host.prepared with
  | Nothing | Reset =>
    rw [prepared] at run
    dsimp only at run ⊢
    simpa only [prepared] using
      (unsent_chosen_rows law same (now := now) (next := next) (by simpa only [prepared] using run))
  | Row index =>
    rw [prepared] at run
    dsimp only at run ⊢
    obtain ⟨row, put, putOther, read, readOther, back⟩ := same.borrow law index
    simp only [read, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readOther, Std.bind_ok, uncurry_apply_pair]
    cases row with
    | none =>
      dsimp only at run ⊢
      exact unsent_chosen_rows law (host := { host with rows := put none, prepared := .Row index }) back run
    | some conn =>
      dsimp only
      obtain ⟨limited, cap, run⟩ := Library.bind_ok_inv run
      rw [cap, Std.bind_ok]
      by_cases lowered : limited.incarnation.agreed.send_mss < conn.incarnation.agreed.send_mss
      · rw [ite_eq_left lowered] at run ⊢
        simp only [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq,
          Std.bind_ok, uncurry_apply_pair] at run ⊢
        cases Library.ok_inj run
        exact ⟨_, rfl, back limited⟩
      · rw [ite_eq_right lowered] at run ⊢
        exact unsent_chosen_rows law (host := { host with rows := put (some limited), prepared := .Row index }) (back limited) run

/-- All carrier refusals preserve agreement, including path MTU changes
and the IPv6 resolution failure that can produce a socket report. -/
theorem tcp_unsent_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent tcp host now why =
      ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
      tcp { host with rows := other } now why = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  rw [TcpEffect.Tcp.layer_unsent_eq] at run ⊢
  cases why with
  | TooLarge _ => exact too_large_chosen_rows law same run
  | LocalNetwork => exact unsent_chosen_rows law same run
  | Arguments | NoRoute =>
    cases chosen : host.prepared with
    | Nothing | Reset =>
      rw [chosen] at run
      simpa only [chosen] using unsent_chosen_rows law same run
    | Row _ =>
      rw [chosen] at run
      simpa only [chosen, TcpEffect.Tcp.layer_deferred_eq] using tcp_deferred_rows law same (next := next) run
  | AddressUnreachable6 =>
    cases prepared : host.prepared with
    | Nothing =>
      rw [prepared] at run
      simp only [Std.bind_ok, uncurry_apply_pair] at run ⊢
      exact unsent_chosen_rows law (host := { host with prepared := .Nothing }) same run
    | Reset =>
      rw [prepared] at run
      simp only [Std.bind_ok, uncurry_apply_pair] at run ⊢
      exact unsent_chosen_rows law (host := { host with prepared := .Reset }) same run
    | Row index =>
      rw [prepared] at run
      dsimp only at run ⊢
      obtain ⟨row, put, putOther, read, readOther, back⟩ := same.borrow law index
      simp only [read, Std.bind_ok, uncurry_apply_pair] at run
      simp only [readOther, Std.bind_ok, uncurry_apply_pair]
      cases row with
      | none =>
        simp only [Std.bind_ok, uncurry_apply_pair] at run ⊢
        exact unsent_chosen_rows law (host := { host with rows := put none, prepared := .Row index }) back run
      | some conn =>
        simp only [Std.bind_assoc] at run ⊢
        obtain ⟨failed, failedCall, run⟩ := Library.bind_ok_inv run
        simp only [failedCall, Std.bind_ok, uncurry_apply_pair]
        simp only [Std.bind_ok, uncurry_apply_pair] at run
        exact unsent_chosen_rows law
          (host := { host with
            rows := put (some failed)
            prepared := .Row index
            reports_owed := host.reports_owed || failed.reports.pending }) (back failed) run

/-- Recording the resolution token updates the same visible row. -/
theorem tcp_waiting_for_v6_rows (law : Machines.Storage.RowsLawful rowOps)
    {host next : Host} {other : C} (same : RowsAgree rowOps host.rows other) {hop : U128}
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      tcp host hop = ok next) :
    ∃ written, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
      tcp { host with rows := other } hop = ok { next with rows := written } ∧
      RowsAgree rowOps next.rows written := by
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 at run ⊢
  cases prepared : host.prepared with
  | Nothing | Reset =>
    rw [prepared] at run
    cases Library.ok_inj run
    exact ⟨other, by simp only [prepared], same⟩
  | Row index =>
    rw [prepared] at run
    dsimp only
    obtain ⟨slot, _, _, read, readOther, back⟩ := same.borrow law index
    simp only [read, Std.bind_ok, uncurry_apply_pair] at run
    simp only [readOther, Std.bind_ok, uncurry_apply_pair]
    cases slot with
    | none =>
      cases Library.ok_inj run
      exact ⟨_, rfl, back⟩
    | some row =>
      cases Library.ok_inj run
      exact ⟨_, rfl, back _⟩

#print axioms tcp_waiting_for_v6_rows
#print axioms tcp_unsent_rows
#print axioms tcp_deferred_rows

end StackGlue.Poll
