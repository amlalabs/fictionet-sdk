import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedRefill

/-! # Native `queue_failed_v6` with wildcards whose lookup failed

With the SEND error slot empty the native scan takes the first row whose lookup
failed. Its first entry may be an ordinary packet or a tracked wildcard. The
wildcard's refusal does not enter the ordinary run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem ColdWildcardLookups.set_none_idle {lookups : ColdWildcardLookups} {i : Usize}
    (idle : lookups i = .none) : lookups.set i .none = lookups := by
  unfold ColdWildcardLookups.set; rw [← idle]; exact Function.update_eq_self ..

theorem ColdWildcardLookup.native_failed {l : ColdWildcardLookup} (failed : l.native = .Failed) :
    ∃ hop, l = .failed hop := by
  cases l with
  | failed hop => exact ⟨hop, rfl⟩
  | none | resolving _ => cases failed

section ResolvingRefill

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The report slot is not part of the rows. -/
theorem UdpLookupsCleared.with_report {mem : memory.Memory UM U P Rows Addr} {lookups : ColdWildcardLookups}
    {s p : UdpState} (cleared : UdpLookupsCleared mem lookups s p)
    (err : Option fictionet_interface_datagrams.SendRefusal) (at_ : Usize) :
    UdpLookupsCleared mem lookups { s with send_error := err, send_error_at := at_ }
      { p with send_error := err, send_error_at := at_ } :=
  ⟨by conv_lhs => rw [cleared.frame], cleared.count, cleared.row, cleared.waits⟩

theorem ColdWildcardManyResolvingBody.refill {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups} (rows : RowsOk (uRowsRf mem))
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (b : ColdWildcardManyResolvingBody mem (cfgWithLive c₀ q.live) { u with send_error := none } q.res
      (ups (projectUdpHistory h)) n tagged tracked lookups none)
    (run : Udp.queue_failed_v6 mem { u with send_error := none } = ok u') :
    ColdWildcardResolvingRefill mem c₀ facts₀ n u u' l h q tagged tracked lookups := by
  obtain ⟨p, cleared⟩ := UdpLookupsCleared.exists_ rows b.count (lookups := lookups) fun i sock => b.waiting
  have bp := b.ready rows cleared
  have readback := queue_failed_resolution_readback mem _ u' n b.count run
  have first := queue_failed_first mem rfl run
  have noErrors : q.res.udp.errors = [] := b.report
  -- The row of a wildcard that waits holds that wildcard.
  have populated : ∀ {i sock}, lookups i ≠ .none → (uRowsRf mem).row u.rows i = ok (some sock) →
      i.val < n.val ∧ sock.tx.len ≠ 0#usize := by
    intro i sock some_ read
    obtain ⟨t, ht, rfl, pos, _⟩ := b.lookupHead i some_
    have inside := (b.present t ht).1
    obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock inside read).tx
    obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
    refine ⟨inside, fun empty => ?_⟩
    have len := tx.view.len
    rw [pos] at at_
    rw [empty] at len
    cases es with
    | nil => cases at_
    | cons _ _ => simp at len
  cases readback.1 with
  | unchanged =>
    have noneFailed := readback.2 rfl
    refine .empty noneFailed rfl ⟨ran, kept, .inl rfl, b, fun _ => bp.slotSound fun i sock inside read nonempty failed => ?_,
      fun _ i hop failed => ?_⟩
    · obtain ⟨old, here, rfl⟩ := cleared.back read
      cases l : lookups i with
      | none =>
        rw [l] at failed nonempty
        exact noneFailed i old inside here nonempty failed
      | resolving _ | failed _ => rw [l] at failed; cases failed
    · have some_ : lookups i ≠ .none := by rw [failed]; intro h; cases h
      obtain ⟨t, ht, rfl, _⟩ := b.lookupHead i some_
      obtain ⟨_, sock, read⟩ := b.present t ht
      obtain ⟨inside, nonempty⟩ := populated some_ read
      exact noneFailed _ sock inside read nonempty (by rw [b.waiting some_ read, failed]; rfl)
  | @queued i sock popped inside hRow failed hLen refuse =>
    obtain ⟨handle, rx, es0, met, pay, queue⟩ := b.fifo i sock inside hRow
    obtain ⟨m, es, rfl⟩ : ∃ m es, es0 = m :: es := by
      cases es0 with
      | nil => exact (hLen (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
      | cons m es => exact ⟨m, es, rfl⟩
    obtain ⟨tx', taken⟩ := refuse_takes_head rows hRow queue.view refuse
    obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { u with send_error := none, rows := rowsP } := ⟨_, cleared.frame⟩
    obtain ⟨_, rows', refuseP, cleared'⟩ := udp_refuse_cleared rows cleared refuse
    have rowP := cleared.fwd hRow
    have queueP : ColdWildcardManyTxQueue mem (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap
        tracked i ((lookups i).clear sock).tx (pendingAtRow i tagged) (m :: es) met pay := by
      rw [ColdWildcardLookup.clear_tx]; exact queue
    obtain ⟨txP, takenP⟩ := refuse_takes_head rows rowP queueP.view refuseP
    have last := cleared'.with_report (some .AddressUnreachable6) i
    have frame : popped = { u with send_error := none, rows := popped.rows } := taken.frame
    have firstBelow := first (by simp)
    by_cases top : coldWildcardAt tracked i 0 = true
    · obtain ⟨⟨occ, pos, phase⟩, member, slot, pos0⟩ := coldWildcardAt_iff.mp top
      dsimp only at slot pos0
      subst pos0 slot
      obtain ⟨before, after, split_⟩ := List.append_of_mem member
      have head := b.heads _ sock inside hRow hLen
      rw [ite_eq_left top, failed] at head
      obtain ⟨hop, was⟩ := ColdWildcardLookup.native_failed head.symm
      obtain ⟨m', check, at_, _, entry⟩ := queue.wildcards _ member rfl
      obtain rfl := Option.some.inj at_
      have ordered := b.ordered
      rw [split_] at ordered
      have body := bp.pop_wildcard inside rowP queueP top takenP rfl u.send_error_at
      rw [split_, coldWildcardAfterDrops_head (t := ⟨occ, 0, phase⟩) ordered rfl] at body
      have phases' : ∀ t ∈ (before ++ after).map (·.behindHead occ.slot),
          t.phase = .unchecked ∨ t.phase = .syncedHeld := by
        intro t ht
        obtain ⟨old, here, rfl⟩ := List.mem_map.mp ht
        have keep : old ∈ tracked := by
          rw [split_]
          rcases List.mem_append.mp here with h | h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have same_ : (old.behindHead occ.slot).phase = old.phase := by
          unfold ColdWildcardTracked.behindHead; split <;> rfl
        rw [same_]; exact phases old keep
      have owed := body.with_refusal (occ := occ) (why := .AddressUnreachable6) rfl inside ⟨_, takenP.rowAt⟩ (by
        intro t ht
        have old := body.queuedPhase t ht
        unfold ColdWildcardTracked.QueuedPhase at old ⊢
        rcases phases' t ht with h | h <;> rw [h] at old ⊢ <;> exact old)
      have kept_ := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
        lookups id fun _ => ⟨rfl, rfl⟩
      rw [← split_] at kept_
      refine .wildcard before after occ phase hop split_ was firstBelow
        ⟨taken.count, ⟨sock, tx', m, es, met, check, pay, hRow, taken.rowAt, queue.view, entry, taken.view⟩,
          taken.rowOther⟩ (by conv_lhs => rw [frame]) ?_
      refine ColdWildcardManyOwingState.of_ready rows ⟨ran, kept, .inr (ne_unfit inside), owed, fun h0 => by cases h0⟩
        last (kept_.lookupHead fun j some_ => b.lookupHead j ((ColdWildcardLookups.set_none_some some_).2 ▸ some_))
        fun h0 => by cases h0
    · have untracked : coldWildcardAt tracked i 0 = false := Bool.eq_false_iff.mpr top
      have idle : lookups i = .none := by
        by_contra some_
        obtain ⟨t, ht, slot, pos, _⟩ := b.lookupHead i some_
        exact top (coldWildcardAt_iff.mpr ⟨t, ht, slot, pos⟩)
      rw [ColdWildcardLookups.set_none_idle idle] at last
      have behind : ∀ t ∈ tracked, t.occ.slot = i → 0 < t.pos := fun t ht hSlot =>
        Nat.pos_of_ne_zero fun hPos => top (coldWildcardAt_iff.mpr ⟨t, ht, hSlot, hPos⟩)
      obtain ⟨earlier, packet, later, split, noEarlier, status, sent, body⟩ :=
        bp.pop_ordinary inside rowP queueP untracked takenP (some .AddressUnreachable6) i
          (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (.inr (ne_unfit inside))
          (.inr phases)
      rw [idle] at status
      change HeadResolution sock.wait_v6 _ at status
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
      have keptHeads : ColdWildcardHeadsKept tracked (tracked.map (·.behindHead i)) lookups := by
        intro j some_ t ht slot pos
        refine ⟨_, List.mem_map_of_mem ht, ColdWildcardTracked.behindHead_slot i t, ?_⟩
        unfold ColdWildcardTracked.behindHead
        rw [ite_eq_right fun h => some_ (by rw [← slot, h]; exact idle)]
        exact pos
      refine .ordinary i packet token earlier later inside firstBelow untracked split noEarlier debt taken.rowOther
        (by conv_lhs => rw [frame]) ?_
      exact ColdWildcardManyOwingState.of_ready rows
        ⟨ran', kept', .inr (ne_unfit inside), body, fun h0 => by cases h0⟩
        last (keptHeads.lookupHead b.lookupHead) fun h0 => by cases h0

end ResolvingRefill

#print axioms ColdWildcardManyResolvingBody.refill

end StackGlue.Poll
