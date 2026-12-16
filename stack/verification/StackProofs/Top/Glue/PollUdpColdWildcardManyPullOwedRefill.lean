import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedFirst

/-! # The next report after a SEND error is handed up

One `Udp.queue_failed_v6` pass on the emptied slot, with cold wildcards queued:
the events, the packet, its row, and the state, all read off the native return. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- When no tracked wildcard is the first entry of row `i`, dropping that entry
keeps every tracker. -/
theorem coldWildcardAfterDrops_behind {tracked : List ColdWildcardTracked} {i : Usize}
    (behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos) :
    coldWildcardAfterDrops (coldWildcardOneGone i) tracked =
      tracked.map fun t => if t.occ.slot = i then { t with pos := t.pos - 1 } else t := by
  unfold coldWildcardAfterDrops
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun t ht => ?_
  by_cases h : t.occ.slot = i
  · have := behind t ht h
    simp [coldWildcardOneGone, h, Nat.pos_iff_ne_zero.mp this]
  · simp [coldWildcardOneGone, h]

section ColdWildcardManyPullOwedRefill

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOwedRf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem ColdWildcardManyBody.owed_refill {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    (rows : RowsOk (uRowsOwedRf mem)) (wcLog : List ColdWildcardEvent)
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (b : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) { u with send_error := none } q.res
      (ups (projectUdpHistory h)) n tagged tracked none)
    (run : Udp.queue_failed_v6 mem { u with send_error := none } = ok u') :
    ColdWildcardOwedRefill mem c₀ facts₀ n u u' l h q tagged tracked wcLog := by
  have readback := queue_failed_resolution_readback mem _ u' n b.count run
  have first := queue_failed_first mem rfl run
  have noErrors : q.res.udp.errors = [] := b.report
  cases readback.1 with
  | unchanged =>
    have noneFailed := readback.2 rfl
    exact .empty noneFailed rfl ⟨ran, kept, .inl rfl, b, b.slotSound noneFailed⟩
  | @queued i sock popped inside hRow failed hLen refuse =>
    obtain ⟨m, es, met, pay, queue⟩ := b.head_queue inside hRow hLen
    obtain ⟨tx', taken⟩ := refuse_takes_head rows hRow queue.view refuse
    have untracked : coldWildcardAt tracked i 0 = false := by
      rw [← Bool.not_eq_true]
      intro top
      have head := b.heads i sock inside hRow hLen
      rw [ite_eq_left top, failed] at head
      cases head
    have behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos := fun t ht hSlot =>
      Nat.pos_of_ne_zero fun hPos => by
        have := coldWildcardAt_iff.mpr ⟨t, ht, hSlot, hPos⟩
        rw [untracked] at this; cases this
    obtain ⟨earlier, packet, later, split, noEarlier, status, sent, body⟩ :=
      b.pop_ordinary inside hRow queue untracked taken (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (.inr (ne_unfit inside))
        (.inr phases)
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    rw [coldWildcardAfterDrops_behind behind] at body
    have pendingEq : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have step : RetainedUdpEvent.step facts₀ c₀ q coldWildcardRefillEvent
        (coldWildcardLookupRefused q (earlier ++ later)) := by
      refine ⟨rfl, b.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError q.res.udp q.res.pending _ _
      rw [pendingEq]
      have sends : q.res.udp.sending =
          (earlier.map Prod.snd ++ packet :: later.map Prod.snd).map Udp.Host.PendingSend.taken := by
        rw [← b.agrees, pendingEq]
      simpa only [coldWildcardLookupRefused, coldWildcardRunWith, List.map_append] using
        Udp.Host.QueueResolutionError.queue q.res.udp packet (earlier.map Prod.snd)
          (later.map Prod.snd) token debt noErrors sends
    have ran' := Rfc.Runs.snoc ran step
    have kept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [coldWildcardRefillEvent]) h := by
      simpa only [List.append_nil] using
        kept_append_retained_events (step := []) kept ⟨_, ran'⟩ rfl rfl .nil .nil
    have hOcc : coldWildcardOccAt tracked i 0 = none :=
      Option.not_isSome_iff_eq_none.mp (by rw [← coldWildcardAt_eq_isSome, untracked]; simp)
    refine .lookupFailed ⟨i, m, none, .IpResult (some i) (.Refused .AddressUnreachable6)⟩ packet token
      earlier later inside (first (by simp)) ?_ rfl rfl behind split noEarlier debt
      ⟨sock, es, met, pay, hRow, queue.view, sent⟩ ?_
      ⟨ran', kept', .inr (ne_unfit inside), body, fun h0 => by cases h0⟩
    · exact ⟨⟨sock, tx', es, met, pay, hRow, taken.rowAt, .unresolved failed rfl rfl, queue.view, taken.view,
        fun _ h => by cases h⟩, taken.rowOther, taken.count, hOcc.symm,
        (coldWildcardAfterDrops_behind behind).symm⟩
    · conv_lhs => rw [taken.frame]

end ColdWildcardManyPullOwedRefill

#print axioms ColdWildcardManyBody.owed_refill

end StackGlue.Poll
