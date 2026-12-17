import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailed

/-! # Native UDP `failed_v6` while cold wildcards wait

The call marks every row that waits for the token, a wildcard's or an ordinary
packet's. If no SEND error is owed it then takes the first failed first entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLookup.fail_ne_none {token : U64} {l : ColdWildcardLookup} :
    l.fail token ≠ .none ↔ l ≠ .none := by
  cases l with
  | none => exact Iff.rfl
  | failed _ => exact Iff.rfl
  | resolving hop => by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, eq]

theorem ColdWildcardLookup.fail_hop (token : U64) (l : ColdWildcardLookup) : (l.fail token).hop? = l.hop? := by
  cases l with
  | none | failed _ => rfl
  | resolving hop => by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, ColdWildcardLookup.hop?, eq]

section ResolvingFailed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The native marking loop on the table and on the table without its lookups. -/
theorem UdpLookupsCleared.failed {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
    {s p : UdpState} {token : U64} {after afterP : Rows} (rows : RowsOk (uRowsFl mem))
    (cleared : UdpLookupsCleared mem lookups s p)
    (all : UdpEverySocket mem (markResolutionFailed token) s.rows after)
    (allP : UdpEverySocket mem (markResolutionFailed token) p.rows afterP) :
    UdpLookupsCleared mem (fun i => (lookups i).fail token) { s with rows := after }
      { p with rows := afterP } := by
  have frame := cleared.frame
  refine ⟨by conv_lhs => rw [frame], allP.count.trans (cleared.count.trans all.count.symm), fun i => ?_,
    fun i sock some_ read => ?_⟩
  · change (uRowsFl mem).row afterP i = do
      let place ← (uRowsFl mem).row after i
      ok (place.map ((lookups i).fail token).clear)
    obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
    rw [allP.row, cleared.row, all.row, acc.row]
    cases o with
    | none => simp
    | some sock =>
      simp only [Std.bind_ok, Option.map_some]
      cases l : lookups i with
      | none => rfl
      | failed _ => rfl
      | resolving hop =>
        by_cases eq : hop = token <;>
          simp [ColdWildcardLookup.fail, ColdWildcardLookup.clear, markResolutionFailed, eq]
  · obtain ⟨old, here, rfl⟩ := all.back read
    have wait := cleared.waits i old (ColdWildcardLookup.fail_ne_none.mp some_) here
    unfold markResolutionFailed
    dsimp only
    rw [wait]
    cases l : lookups i with
    | none => rfl
    | failed _ => rfl
    | resolving hop =>
      by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, ColdWildcardLookup.native, eq]

/-- Native UDP `failed_v6` for `token`. -/
theorem ColdWildcardManyResolvingState.failed_v6 {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s next : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} {tick token : U64}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n s l h q tagged tracked lookups refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem s tick token = ok next) :
    ColdWildcardResolvingFailed mem c₀ facts₀ n s next token l h q tagged tracked lookups refusal := by
  have rows := udpRowsOkOfLawful law
  obtain ⟨after, all, scan⟩ := udp_failed_v6_marks (now := tick) rows st.body.count run
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  obtain ⟨afterP, allP⟩ : ∃ afterP, UdpEverySocket mem (markResolutionFailed token) p.rows afterP := by
    have countP := stP.body.count
    obtain ⟨afterP, read, count', _⟩ := failed_resolution_effect mem rows p tick token n countP
    refine ⟨afterP, count'.trans countP.symm, fun i => ?_⟩
    by_cases inside : i.val < n.val
    · exact read i inside
    · have out := Nat.le_of_not_gt inside
      rw [rows.past afterP n i count' out, rows.past p.rows n i countP out, Std.bind_ok, Option.map_none]
  have cleared' := cleared.failed rows all allP
  let marked : RunWithConfig := { q with res := { q.res with
    pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
  have step := Udp.Host.ResolutionStep.failed q.res.pending token.val
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.notice (.failed token.val)) marked.res :=
    ⟨st.body.agrees, step.keeps_taken.trans st.body.agrees, rfl, step⟩
  have ran := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (retainedFailedV6 token) marked from ⟨rfl, committed⟩)
  have kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [retainedFailedV6 token])
      (h ++ [.failed token.val]) := kept_append_retained_base_events (events := [.notice (.failed token.val)])
    (step := [.failed token.val]) st.kept ⟨marked, ran⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.failed token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have bodyP : ColdWildcardManyBody mem (cfgWithLive c₀ marked.live) { p with rows := afterP }
      marked.res (ups (projectUdpHistory (h ++ [.failed token.val]))) n
      (tagged.map (pendingAfterFailedV6 token)) tracked refusal :=
    (stP.body.mark_failed allP).with_ups fun _ => by rw [sameUp]
  have heads : ∀ i, (lookups i).fail token ≠ .none → _ := fun i some_ =>
    st.body.lookupHead i (ColdWildcardLookup.fail_ne_none.mp some_)
  by_cases free : s.send_error = none
  swap
  · have stays : Udp.queue_failed_v6 mem { s with rows := after } = ok { s with rows := after } := by
      cases slot : s.send_error with
      | none => exact (free slot).elim
      | some _ => simp [Udp.queue_failed_v6, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    exact .owed free rfl all ⟨ran, kept, st.notUnfit, bodyP.of_ready rows cleared' heads,
      fun empty => (free empty).elim, fun empty => (free empty).elim⟩
  obtain rfl : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := st.body.report.1; rw [free] at this; cases this
  have body := bodyP.settled.of_ready rows cleared'
    ((ColdWildcardHeadsKept.settled tracked (fun i => (lookups i).fail token)).lookupHead heads)
  have same_ : ({ s with rows := after, send_error := none } : UdpState) = { s with rows := after } := by
    rw [← free]
  refine .free free rfl after all (ColdWildcardManyResolvingBody.refill rows (fun t member => ?_) ran kept
    (by dsimp only; rw [same_]; exact body) (by dsimp only; rw [same_]; exact scan))
  obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
  have phase := st.body.queuedPhase old here
  unfold ColdWildcardTracked.QueuedPhase at phase
  unfold ColdWildcardTracked.settled
  cases at_ : old.phase with
  | unchecked => exact .inl rfl
  | syncedHeld | prepared _ => exact .inr rfl
  | pendingUnsentRefusal _ => rw [at_] at phase; exact phase.elim

end ResolvingFailed

#print axioms ColdWildcardManyResolvingState.failed_v6

end StackGlue.Poll
