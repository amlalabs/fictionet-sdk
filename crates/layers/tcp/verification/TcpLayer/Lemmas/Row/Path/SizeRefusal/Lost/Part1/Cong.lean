import TcpLayer.Lemmas.Row.Path.SizeRefusal.Cong
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Next
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Step.Record
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Lost.Write
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry

/-! # The congestion fields of a row against IP's refusal and the reduction alone

A size refusal whose limit keeps the send MSS leaves the row's congestion
state as it was, and its log gains IP's refusal and the reduction with no
congestion record yet (`sizeNext inc t L none`). Neither entry is a send,
an arrival, a congestion record or a timeout, so the row's `cong_sync` and
`cubic_sync` read the same. `stream_closed` holds: the reduction asks for a
congestion record only when it leaves the sender unable to send a segment of
the recorded SMSS (RFC 1191 section 6.4, RFC 5681 section 2), and the
limit, less the TCP header and the options, still fits the SMSS. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowPath
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

/-- The entries of the log after IP's refusal and the reduction alone. -/
theorem sizeNext_none_entries (inc : Inc Msg) (t L : Nat) :
    entries (sizeNext inc t L none).log =
      entries inc.log ++ [.sizeRefusal t L, .wire (.pathMtuReduced t L)] := by
  rw [sizeNext_entries]
  rfl

private theorem bare_split {M : Type} (tr : List (Entry M)) (t L : Nat) :
    tr ++ [.sizeRefusal t L, .wire (.pathMtuReduced t L)] =
      (tr ++ [.sizeRefusal t L]) ++ [.wire (.pathMtuReduced t L)] := by
  simp

theorem congestionNow_bare {M : Type} (tr : List (Entry M)) (t L : Nat) :
    congestionNow (tr ++ [.sizeRefusal t L, .wire (.pathMtuReduced t L)]) = congestionNow tr := by
  rw [bare_split,
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h),
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ (by intro _ _ h; cases h)
      (by intro _ _ h; cases h)]

private theorem bare_loss_episode {M : Type} (a : Agreed) (tr : List (Entry M)) (t L : Nat) :
    lossEpisode a (tr ++ [.sizeRefusal t L, .wire (.pathMtuReduced t L)]) = lossEpisode a tr := by
  rw [bare_split]
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
    TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  rfl

private theorem bare_counters {M : Type} (a : Agreed) (tr : List (Entry M)) (t L : Nat) :
    let after := tr ++ [.sizeRefusal t L, .wire (.pathMtuReduced t L)]
    dupAcks a after = dupAcks a tr ∧
      inRecovery a after = inRecovery a tr ∧
      rtoRecoveryPoint a after = rtoRecoveryPoint a tr := by
  dsimp only
  rw [bare_split]
  refine ⟨?_, ?_, ?_⟩
  · unfold dupAcks
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · unfold inRecovery
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl
  · unfold rtoRecoveryPoint
    rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append,
      TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
    rfl

/-- The congestion history of a row against IP's refusal and the reduction alone. -/
theorem bare_congestion_history {B E : Type} {row : conn.Conn B E} {old next : Inc Msg}
    {t limit : Nat}
    (history : rowCongestionHistory row old)
    (log : entries next.log = entries old.log ++
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)])
    (agreement : next.agreed = old.agreed) :
    rowCongestionHistory row next := by
  obtain ⟨oldLoss, avoidance, repair⟩ := history
  let suffix : List (Entry Msg) := [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]
  let trace := entries old.log
  refine ⟨?_, ?_, ?_⟩
  · unfold rowPreviousLoss
    rw [agreement, log, bare_loss_episode]
    exact oldLoss
  · unfold rowAvoidanceHistory at avoidance ⊢
    simp only [agreement, log, ← show suffix =
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)] from rfl]
    intro i tx more _ sent stream y lower upper occupied hstay
    have oldIndex : i < trace.length := by
      by_contra outside
      change ¬ i < (entries old.log).length at outside
      rw [List.getElem?_append_right (by omega)] at sent
      have mem := List.mem_of_getElem? sent
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h <;> cases h
    rw [List.getElem?_append_left oldIndex] at sent
    rw [List.take_append_of_le_length (Nat.le_of_lt oldIndex)] at stream
    have bound := avoidance i tx more oldIndex sent stream y lower upper occupied
      (stay_of_prefix (by simp) hstay)
    dsimp only at bound ⊢
    constructor <;> intro h
    all_goals
      first
      | refine Eq.trans ?_ (bound.1 h)
      | refine Nat.le_trans ?_ ((bound.2 h).trans
          (TcpLayerTopTimersTickRtoRmiLog.maxSmssInRange_append_ge trace suffix i))
        apply Nat.le_of_eq
      simp only [List.length_append]
      apply repairHist_sum_append
      · intro k before
        rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
      · intro k lower upper
        change trace.length ≤ k at lower
        change k < trace.length + suffix.length at upper
        rw [List.getElem?_append_right lower]
        have short : suffix.length = 2 := rfl
        have index : k - trace.length = 0 ∨ k - trace.length = 1 := by omega
        rcases index with first | second
        · rw [first]
          rfl
        · rw [second]
          rfl
  · refine rowRepairHistory_append suffix repair log agreement (Nat.le_refl _) (Nat.le_refl _)
      (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id ?_ ?_
    · intro j x m found
      have mem := List.mem_of_getElem? found
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h <;> cases h
    · intro j time cv pc found _
      have mem := List.mem_of_getElem? found
      simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h <;> cases h

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `cong_sync` of a row against IP's refusal and the reduction alone. -/
theorem bare_cong_sync (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg} {t limit : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    TcpLayerTopFrame.Fld.holds deviceMtu lwB lwE l' nm row (sizeNext inc t limit none) .cong_sync := by
  let next := sizeNext inc t limit none
  change HasFourTuple row.state → established next.agreed next.proto = true → _
  intro four connected
  have log : entries next.log = entries inc.log ++
      [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)] := sizeNext_none_entries inc t limit
  have agreement : next.agreed = inc.agreed := rfl
  have oldConnected : established inc.agreed inc.proto = true := by
    rw [← sizeNext_established inc t limit none]
    exact connected
  obtain ⟨⟨previous, prior, previousWindow, previousThreshold, previousMss⟩, oldFits, oldLimit,
    dupLarge, dupSmall, recovery, recoveryEpisode, episode, rtoPoint, ackWindow, ackValue,
    history⟩ := matched.cong_sync four oldConnected
  let suffix : List (Entry Msg) := [.sizeRefusal t limit, .wire (.pathMtuReduced t limit)]
  have noSent : ∀ e ∈ suffix, ∀ tx more, e ≠ .sent tx more := by
    intro e mem tx more found
    subst e
    simp [suffix] at mem
  have counters := bare_counters inc.agreed (entries inc.log) t limit
  have loss := bare_loss_episode inc.agreed (entries inc.log) t limit
  have currentRead : congestionNow (entries next.log) = some previous := by
    rw [log, congestionNow_bare]
    exact prior
  refine ⟨⟨previous, currentRead, previousWindow, previousThreshold, previousMss⟩, oldFits,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact oldLimit
  · simpa only [sizeNext_agreed, sizeNext_none_entries, counters.1] using dupLarge
  · simpa only [sizeNext_agreed, sizeNext_none_entries, counters.1] using dupSmall
  · simpa only [sizeNext_agreed, sizeNext_none_entries, counters.2.1, loss] using recovery
  · simpa only [sizeNext_agreed, sizeNext_none_entries, counters.2.1, loss] using recoveryEpisode
  · intro ep found
    rw [sizeNext_agreed, sizeNext_none_entries, loss] at found
    obtain ⟨recover, flight, una, maximum, budget, last, count⟩ := episode ep found
    rw [sizeNext_agreed, sizeNext_none_entries]
    exact ⟨recover, flight, una, maximum, budget, round_part_append (es := suffix) noSent
      last count (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  · simpa only [sizeNext_agreed, sizeNext_none_entries, counters.2.2] using rtoPoint
  · simpa only [sizeNext_rxs] using ackWindow
  · simpa only [sizeNext_rxs] using ackValue
  · exact bare_congestion_history history log agreement

/-- `cubic_sync` of a row against IP's refusal and the reduction alone. -/
theorem bare_cubic_sync (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg} {t limit : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    TcpLayerTopFrame.Fld.holds deviceMtu lwB lwE l' nm row (sizeNext inc t limit none) .cubic_sync := by
  intro four notTimeWait active
  have old := matched.cubic_sync four notTimeWait active
  have bounds : cubicCaBounds (sizeNext inc t limit none).agreed
      (entries (sizeNext inc t limit none).log) = cubicCaBounds inc.agreed (entries inc.log) := by
    rw [sizeNext_agreed, sizeNext_none_entries, bare_split,
      cubicCaBounds_snoc_quiet _ _ (.wire (.pathMtuReduced t limit))
        (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun),
      cubicCaBounds_snoc_quiet _ _ (.sizeRefusal t limit)
        (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)]
  rw [sizeNext_established, bounds]
  exact old

/-- `stream_closed` of a row against IP's refusal and the reduction alone, when
the limit less the TCP header and the options fits the send MSS and the SMSS,
and lowers the log's path limit. -/
theorem bare_stream_closed (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg} {t cap : Nat}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (four : HasFourTuple row.state)
    (routes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (pm : U64) (pmVal : pm.val = min row.send_cold.path_mss.val (cap - 20))
    (sendFits : row.agreed.send_mss.val ≤ cap - 20 -
      (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (congFits : row.congestion.mss.val ≤ cap - 20 -
      (match row.agreed.stamps with | .Off => 0 | .On => 12))
    (lowers : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      cap < cfgPath deviceMtu rb key (rowIpVersion row) inc.proto)
    (noCongestion : established inc.agreed inc.proto ≠ true →
      congestionNow (entries (sizeNext inc t cap none).log) = none) :
    TcpLayerTopFrame.Fld.holds deviceMtu lwB lwE l' nm row (sizeNext inc t cap none) .stream_closed := by
  show StreamClosed deviceMtu (network (sizeNext inc t cap none).pair) (sizeNext inc t cap none).agreed
    (entries (sizeNext inc t cap none).log)
  let suffix : List (Entry Msg) := [.sizeRefusal t cap, .wire (.pathMtuReduced t cap)]
  have noRx : ∀ entry ∈ suffix, ∀ r, entry.event? = some (.received r) →
      r.d.action ≠ .process := by
    intro entry member r hr
    simp only [suffix, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [Entry.event?] at hr
  rw [sizeNext_none_entries, sizeNext_agreed, sizeNext_pair]
  refine matched.stream_closed.append_ok ?_
    (TcpLayerTopStreamClosed.twLive_append _ _ _ noRx)
  intro j entry hj
  have refusedNow : congestionNow ((entries inc.log ++ suffix).take ((entries inc.log).length + 1)) =
      congestionNow (entries inc.log) := by
    rw [show (entries inc.log ++ suffix).take ((entries inc.log).length + 1) =
        entries inc.log ++ [.sizeRefusal t cap] by rw [List.take_append]; simp [suffix]]
    exact congestionNow_snoc_input _ t cap
  match j, hj with
  | 0, hj =>
    -- IP's refusal is no trigger
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact Or.inr (Or.inl trivial)
  | 1, hj =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    by_cases connected : established inc.agreed inc.proto = true
    · -- the reduction leaves room for a segment of the recorded SMSS
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, cap, rfl, ?_⟩))))
      intro pc seen net rb key netRead capped
      exfalso
      obtain ⟨⟨previous, prior, _, _, previousMss⟩, _⟩ := matched.cong_sync four connected
      have samePc : pc = previous := by
        rw [refusedNow, prior] at seen
        exact (Option.some.inj seen).symm
      subst samePc
      have whole : (entries inc.log ++ suffix).take ((entries inc.log).length + 1 + 1) =
          (entries inc.log ++ [.sizeRefusal t cap]) ++ [.wire (.pathMtuReduced t cap)] := by
        rw [List.take_of_length_le (l := entries inc.log ++ suffix)
          (i := (entries inc.log).length + 1 + 1) (by simp [suffix])]
        simp [suffix]
      rw [whole] at capped
      have write : SegmentLimitWrite row (TcpLayerSentFrame.setPath pm row) cap
          (match row.agreed.stamps with | .Off => 0 | .On => 12) :=
        SegmentLimitWrite.of_setPath pmVal sendFits congFits
      have fits := size_cut_smssCap matched routes four connected rb key net netRead write
        (lowers rb key) t
      change row.congestion.mss.val ≤ _ at fits
      omega
    · have none' : congestionNow ((entries inc.log ++ suffix).take ((entries inc.log).length + 1)) =
          none := by
        rw [refusedNow]
        have after := noCongestion connected
        rw [sizeNext_none_entries, congestionNow_bare] at after
        exact after
      exact Or.inl ⟨none', fun _ h => by cases h⟩
  | k + 2, hj => simp at hj

end TcpLayerSizeRefusal
