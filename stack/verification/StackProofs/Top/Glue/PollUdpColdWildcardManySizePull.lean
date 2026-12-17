import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFailed

/-! # The pull that empties the `send_error` slot, with queued cold UDP wildcards

`ColdWildcardManySizeMode.pull_report` is one native `Udp.pull` with a report
owed. An ordinary packet's report enters the retained history; a wildcard's
refusal is answered by native code and is no event of the ordinary run. Then
native code looks for the next entry to refuse: after a `DoesNotFit` report for
one that does not fit, and after either report for a failed IPv6 lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizePull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsSizePl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- After a `DoesNotFit` report: `drop_unfit`, then `queue_failed_v6`, which does
nothing once the slot is filled. -/
theorem ColdWildcardManyBody.refill_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u mid u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    (rows : RowsOk (uRowsSizePl mem))
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (free : u.send_error = none)
    (b : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n
      tagged tracked none)
    (unfit : Udp.drop_unfit mem u = ok mid) (failed : Udp.queue_failed_v6 mem mid = ok u')
    (full : mid.send_error ≠ none → u' = mid) :
    ColdWildcardManyRefilled mem c₀ facts₀ n u u' l h q tagged tracked := by
  obtain ⟨drops, tracked', refusal', outcome, mode⟩ := b.drop_unfit_step rows free unfit
  cases outcome with
  | occupied taken _ => exact (taken free).elim
  | allFit _ _ frame =>
    obtain rfl : mid = u := frame
    exact b.queue_failed_step rows phases ran kept free failed
  | dropped d _ lim _ inside _ gone report frame =>
    have hErr : mid.send_error = some (.TooLarge lim) := by rw [frame]
    have hAt : mid.send_error_at = UNFIT := by rw [frame]
    obtain rfl := full (by rw [hErr]; simp)
    refine ⟨[], q, tagged, _, _, [d], rfl, by simpa using ran, by simpa using kept,
      .cons gone (.nil _ _), ?_, ?_, mode, (fun h0 => by rw [hErr] at h0; cases h0),
      fun _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [hErr, hAt]; exact frame
    · simp only [coldWildcardOwed, hErr, hAt, ↓reduceIte, List.map_cons, List.map_nil, report]
      cases d.occ <;> rfl

theorem ColdWildcardManySizeMode.pull_report {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (rows : RowsOk (uRowsSizePl mem)) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (mode : ColdWildcardManySizeMode mem (cfgWithLive c₀ q.live) u q.res
      (ups (projectUdpHistory h)) n tagged tracked refusal)
    (owed : u.send_error = some why)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    ∃ report es q₁ tagged₁,
      p = .Up report ∧ coldWildcardOwed u refusal = [(report, refusal.map Prod.fst)] ∧
      q₁.live = q.live ∧ (refusal.isSome → es = [] ∧ q₁ = q ∧ tagged₁ = tagged) ∧
      ColdWildcardManyRefilled mem c₀ facts₀ n { u with send_error := none } u' (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u refusal)))
        q₁ tagged₁ tracked := by
  have sameHandles : ∀ report i,
      handlePort (ups (projectUdpHistory (h ++ pullHistoryOfReports [report]))) i =
        handlePort (ups (projectUdpHistory h)) i := fun report i => by
    have : ups (projectUdpHistory (h ++ pullHistoryOfReports [report])) =
        ups (projectUdpHistory h) ++ [.record report] := by
      simp only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]
      rfl
    rw [this, handlePort_append]
  -- A wildcard's refusal leaves the run and the history alone.
  have wildcardOwed : ∀ {w report}, coldWildcardOwed u (some w) = [(report, some w.1)] →
      h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u (some w))) = h := by
    intro w report hOwed
    rw [hOwed]; simp [coldWildcardOrdinaryReports, pullHistoryOfReports]
  have ordinaryOwed : ∀ {report}, coldWildcardOwed u none = [(report, none)] →
      coldWildcardOrdinaryReports (coldWildcardOwed u none) = [report] := by
    intro report hOwed
    rw [hOwed]; rfl
  cases mode with
  | normal notUnfit body =>
    have atRow : u.send_error_at ≠ UNFIT := notUnfit.resolve_left (by rw [owed]; simp)
    let report : Ab := .IpResult (some u.send_error_at) (.Refused why)
    have hOwed : coldWildcardOwed u refusal = [(report, refusal.map Prod.fst)] := by
      simp [coldWildcardOwed, owed, atRow, report]
    rw [pull_ip_refusal_effect mem u now owed atRow] at run
    obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    cases refusal with
    | some w =>
      obtain ⟨_, _, noErrors, _⟩ := body.report
      refine ⟨report, [], q, tagged, rfl, hOwed, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
      rw [wildcardOwed hOwed, List.append_nil]
      have cleared := body.with_report_taken phases q.res.udp.host.sent
      rw [← noErrors] at cleared
      exact cleared.queue_failed_step rows phases ran kept rfl failed
    | none =>
      have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
        have := body.report; rw [ColdWildcardManyReport, owed] at this; exact this
      have sentPos : 0 < q.res.udp.host.sent := by
        have := body.sentBound; rw [errors, List.length_singleton] at this; omega
      let cleared : Udp.Host.RunWithResolution :=
        { q.res with udp := { q.res.udp with
            host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } }
      have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
          (.deliverError (ipSendRefusalOf why)) cleared.udp :=
        Udp.Host.runStep_deliverError_iff.mpr
          { held := ⟨[], [], errors, rfl⟩, step := ⟨sentPos, rfl, rfl⟩, sending := rfl,
            ephemeral_binds := rfl }
      let q₁ : RunWithConfig := { res := cleared, live := q.live }
      let deliver : Udp.Host.ResolutionEvent Msg := .ordinary (.deliverError (ipSendRefusalOf why))
      let events : List RetainedUdpEvent :=
        [.configured (.pull (.reportPull none)), .configured (.pull (.base deliver))]
      have ran₁ : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events) q₁ := by
        simpa only [events, List.append_assoc, List.singleton_append] using
          Rfc.Runs.snoc (Rfc.Runs.snoc ran
            (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
            (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base deliver))) q₁ from
              ⟨rfl, body.agrees, body.agrees, trivial, delivered, rfl⟩)
      have reads : udpPullReading.up (.answer (.inr (.Up report)))
          (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
      have kept₁ : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events)
          (h ++ pullHistoryOfReports [report]) :=
        kept_append_retained_events kept ⟨_, ran₁⟩ rfl rfl (.cons reads .nil) .nil
      refine ⟨report, events, q₁, tagged, rfl, hOwed, rfl, (fun h0 => by cases h0), ?_⟩
      rw [ordinaryOwed hOwed]
      exact ((body.with_report_taken phases _).with_ups (sameHandles report)).queue_failed_step
        rows phases ran₁ kept₁ rfl failed
  | unfitOrdinary st _ atUnfit _ agrees queueMap body =>
    have hOwed : coldWildcardOwed u none = [(.Sent (.Refused .DoesNotFit), none)] := by
      simp [coldWildcardOwed, owed, atUnfit]
    obtain ⟨rfl, _, unfit, _, failed, full⟩ := pull_unfit_exact mem owed atUnfit body.count run
    obtain ⟨ran₁, kept₁, _, _⟩ :=
      retained_history_of_staged_size_report hSendFacts st queueMap.symm agrees ran kept
    have out := (body.with_ups (sameHandles _)).refill_step (q := { res := st.poppedRun, live := q.live })
      rows phases ran₁ kept₁ rfl unfit failed full
    rw [← ordinaryOwed hOwed] at out
    exact ⟨_, _, { res := st.poppedRun, live := q.live }, _, rfl, hOwed, rfl, (fun h0 => by cases h0), out⟩
  | unfitWildcard occ lim _ atUnfit body =>
    have hOwed : coldWildcardOwed u (some (occ, .TooLarge lim)) =
        [(.Sent (.Refused .DoesNotFit), some occ)] := by
      simp [coldWildcardOwed, owed, atUnfit]
    obtain ⟨rfl, _, unfit, _, failed, full⟩ := pull_unfit_exact mem owed atUnfit body.count run
    refine ⟨_, [], q, tagged, rfl, hOwed, rfl, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [wildcardOwed hOwed, List.append_nil]
    exact body.refill_step rows phases ran kept rfl unfit failed full

end ColdWildcardManySizePull

#print axioms ColdWildcardManyBody.refill_step
#print axioms ColdWildcardManySizeMode.pull_report

end StackGlue.Poll
