import TcpLayer.Lemmas.Row.Recovery
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
/-! # The deferred first-handoff record across received segments and closes

Log facts for `DeferredOriginRowInv.syn_prefix_sync` (TcpLayerTopRowRecovery) at
the entries that are not quiet: a received segment keeps `synAcked` unless it
moves the oldest outstanding position, which also clears the deferred origin,
and a close clears the deferred origin.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowRecovery

set_option autoImplicit false

namespace TcpLayerTopRowDeferredOriginRx

theorem deferredRtoOrigin_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseCause) :
    deferredRtoOrigin a (tr ++ [.wire (.closed t c)]) = none := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lt32_ne {s t : UInt32} (h : lt32 s t = true) : s ≠ t := by
  intro heq
  subst heq
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at h
  simp [TcpProtoSpec.Before.lt32] at h

private theorem sndStep_received_synAcked_unchanged_of_earliest_same
    (a : Agreed) (tr : List (Entry Msg)) (rx : Rx) (rm : RecvMore) :
    let q := proj tr
    let qAfter := proj (tr ++ [.received rx rm])
    (earliestOutstanding a q).isSome = false ∨ earliestOutstanding a qAfter = earliestOutstanding a q →
    (sndState a qAfter).synAcked = (sndState a q).synAcked := by
  dsimp only
  intro stable
  have projection : proj (tr ++ [.received rx rm]) = proj tr ++ [.received rx] := by
    rw [TcpLayerTopDataRfc.proj_append]
    rfl
  rw [projection] at stable ⊢
  let st := sndState a (proj tr)
  let ack := rx.seg.header.ack
  by_cases gate : (rx.d.action == .process && rx.seg.header.flags.ack && st.iss.isSome) = true
  · have active : (rx.d.action = .process ∧ rx.seg.header.flags.ack = true) ∧ st.iss.isSome = true := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using gate
    have stateAfter := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack
      a (proj tr) rx active.1.1 active.1.2 active.2
    by_cases advances : (lt32 st.una ack && le32 ack st.nxt) = true
    · exfalso
      obtain ⟨ahead, bounded⟩ := Bool.and_eq_true_iff.mp advances
      have outstanding : st.una ≠ st.nxt := by
        intro equal
        have behind := TcpProtoSpec.SendStream.lt32_of_le32 bounded
        rw [← equal, ahead] at behind
        cases behind
      have before : earliestOutstanding a (proj tr) = some st.una := by
        unfold earliestOutstanding
        change (if st.iss.isSome && st.una != st.nxt then some st.una else none) = _
        simp [active.2, outstanding]
      rcases stable with none | same
      · rw [before] at none
        cases none
      · have after : earliestOutstanding a (proj tr ++ [.received rx]) =
            (if ack != st.nxt then some ack else none) := by
          unfold earliestOutstanding
          rw [stateAfter]
          change (if st.iss.isSome && (if lt32 st.una ack && le32 ack st.nxt then ack else st.una) != st.nxt
            then some (if lt32 st.una ack && le32 ack st.nxt then ack else st.una) else none) = _
          simp only [active.2, advances, Bool.true_and, ↓reduceIte]
        rw [before, after] at same
        split at same
        · exact lt32_ne ahead (Option.some.inj same).symm
        · cases same
    · have stopped : (lt32 st.una ack && le32 ack st.nxt) = false := Bool.eq_false_of_not_eq_true advances
      rw [stateAfter]
      change (st.synAcked || (st.iss == some st.una && (lt32 st.una ack && le32 ack st.nxt))) = st.synAcked
      simp [stopped]
  · rw [TcpProtoSpec.ZeroWindow.sndState_append]
    change (sndStep a st (proj tr, .received rx)).synAcked = st.synAcked
    unfold sndStep
    dsimp only
    rw [ite_eq_right gate]
    split <;> rfl

/-- The deferred origin after a received segment: cleared when the segment
moves the oldest outstanding position, restarted at the segment's time with no
probe clock when it is a processed ACK in the zero-window regime, otherwise
kept. -/
theorem deferredRtoOrigin_snoc_received_eq (a : Agreed) (tr : List (Entry Msg))
    (rx : Rx) (rm : RecvMore) :
    let q := proj tr
    let qAfter := proj (tr ++ [.received rx rm])
    let before := earliestOutstanding a q
    deferredRtoOrigin a (tr ++ [.received rx rm]) =
      (if before.isSome && earliestOutstanding a qAfter != before then none
       else if rx.seg.header.flags.ack && rx.d.action == .process &&
           (zeroWindowRegime a q || zeroWindowRegime a qAfter) then
         if before.isSome then none
         else (deferredRtoOrigin a tr).map fun origin => { origin with time := rx.t, probe := none }
       else deferredRtoOrigin a tr) := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem syn_prefix_sync_snoc_received (a : Agreed) (tr : List (Entry Msg))
    (rx : Rx) (rm : RecvMore)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.received rx rm] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_cases hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_received_eq] at ho
    split at ho
    · cases ho
    · rename_i unchanged
      have stays : (earliestOutstanding a (proj tr)).isSome = false ∨
          earliestOutstanding a (proj (tr ++ [.received rx rm])) = earliestOutstanding a (proj tr) := by
        cases live : (earliestOutstanding a (proj tr)).isSome with
        | false => exact Or.inl rfl
        | true =>
          right
          simpa only [live, Bool.true_and, bne_eq_false_iff_eq, Bool.not_eq_true] using unchanged
      have old := sndStep_received_synAcked_unchanged_of_earliest_same a tr rx rm stays
      split at ho
      · split at ho
        · cases ho
        · obtain ⟨origin, observed, rfl⟩ := Option.map_eq_some_iff.mp ho
          rw [old]
          exact hsync tr (List.prefix_refl _) origin observed
      · rw [old]
        exact hsync tr (List.prefix_refl _) o ho

theorem syn_prefix_sync_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseCause)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.wire (.closed t c)] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_cases hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_closed] at ho; cases ho

/-- `syn_prefix_sync` over a run of quiet entries, received segments and closes. -/
theorem syn_prefix_sync_append_rx (a : Agreed) (es base : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hes : ∀ e ∈ es, Quiet e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c))) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hstep : ∀ pre, pre <+: base ++ [e] → ∀ o, deferredRtoOrigin a pre = some o →
        o.syn = !(sndState a (proj pre)).synAcked := by
      rcases hes e List.mem_cons_self with hq | ⟨rx, rm, rfl⟩ | ⟨t, c, rfl⟩
      · exact syn_prefix_sync_append_quiet a base [e]
          (fun e0 he0 => by simp only [List.mem_singleton] at he0; subst he0; exact hq) hsync
      · exact syn_prefix_sync_snoc_received a base rx rm hsync
      · exact syn_prefix_sync_snoc_closed a base t c hsync
    intro pre hpre o ho
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp] at hpre
    exact ih (base ++ [e]) hstep (fun x hx => hes x (List.mem_cons_of_mem e hx)) pre hpre o ho

/-- **The frame of the deferred first-handoff record.** A step that keeps the row fields the
record reads and the deferred origin of the log keeps it, given `syn_prefix_sync` for the new
log. -/
theorem _root_.TcpLayerTopRowRecovery.DeferredOriginRowInv.of_origin {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : DeferredOriginRowInv row inc)
    (state : row'.state = row.state)
    (send : row'.send = row.send)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (probe : row'.retrans.probe_since = row.retrans.probe_since)
    (sync : ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
      o.syn = !(sndState inc'.agreed (proj pre)).synAcked)
    (origin : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log)) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
    rw [handoff]; rw [state] at h1 h2 h3; rw [send] at h4; rw [retransmit] at h5
    rw [hold] at h6
    exact h.unheld_deferred h1 h2 h3 h4 h5 h6
  flight_no_handoff := fun hfl => by
    rw [send] at hfl; rw [handoff]; exact h.flight_no_handoff hfl
  non_live_no_handoff := fun hnl => by
    rw [state] at hnl; rw [handoff]; exact h.non_live_no_handoff hnl
  fin_acked_no_handoff := fun hfw => by
    rw [state] at hfw; rw [handoff]; exact h.fin_acked_no_handoff hfw
  syn_prefix_sync := sync
  idle_probe_sync := fun h4 huna hdef o ho => by
    rw [origin] at ho
    rw [state] at h4; rw [send] at huna ⊢; rw [handoff] at hdef; rw [probe, retransmit]
    exact h.idle_probe_sync h4 huna hdef o ho
  idle_probe_far := h.idle_probe_far.of_send (fun f => state ▸ f) send handoff probe

/-- **A received segment that keeps the deferred origin and the row fields the
record reads** (a dropped or unprocessed segment, an ACK that moves nothing). -/
theorem _root_.TcpLayerTopRowRecovery.DeferredOriginRowInv.snoc_received {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (h : DeferredOriginRowInv row inc)
    (state : row'.state = row.state)
    (send : row'.send = row.send)
    (retransmit : row'.timers.retransmit = row.timers.retransmit)
    (hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (probe : row'.retrans.probe_since = row.retrans.probe_since)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ [.received x m])
    (origin : deferredRtoOrigin inc.agreed (entries inc.log ++ [.received x m]) =
      deferredRtoOrigin inc.agreed (entries inc.log)) :
    DeferredOriginRowInv row' inc' :=
  h.of_origin state send retransmit hold handoff probe
    (by
      rw [agreed, log]
      exact syn_prefix_sync_snoc_received inc.agreed (entries inc.log) x m h.syn_prefix_sync)
    (by rw [agreed, log, origin])

/-- `syn_prefix_sync` across one entry after which there is no deferred origin. -/
theorem syn_prefix_sync_snoc_none (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hnone : deferredRtoOrigin a (tr ++ [e]) = none) :
    ∀ pre, pre <+: tr ++ [e] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_cases hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [hnone] at ho; cases ho

/-- `syn_prefix_sync` across entries that keep a cleared deferred origin cleared. -/
theorem syn_prefix_sync_append_none (a : Agreed) (base es : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hnone : deferredRtoOrigin a base = none)
    (hkeep : ∀ tr e, e ∈ es → deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hnone' : deferredRtoOrigin a (base ++ [e]) = none := by
      rw [hkeep base e List.mem_cons_self, hnone]
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp]
    exact ih (base ++ [e]) (syn_prefix_sync_snoc_none a base e hsync hnone') hnone'
      (fun tr e' he' => hkeep tr e' (List.mem_cons_of_mem e he'))

/-- The deferred first-handoff record of a TIME-WAIT row with no hand-off pending. -/
theorem _root_.TcpLayerTopRowRecovery.DeferredOriginRowInv.of_timeWait {Bf Rn : Type}
    {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hst : row.state = .TimeWait) (hfh : row.retrans.first_handoff = .None)
    (hsync : ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked)
    (probeFar : TcpLayerTopRowRecovery.IdleProbeFar row) :
    DeferredOriginRowInv row inc where
  unheld_deferred := fun _ _ htw _ _ _ => absurd hst htw
  flight_no_handoff := fun _ => hfh
  non_live_no_handoff := fun _ => hfh
  fin_acked_no_handoff := fun _ => hfh
  syn_prefix_sync := hsync
  idle_probe_sync := fun _ _ hd => by rw [hfh] at hd; cases hd
  idle_probe_far := probeFar

end TcpLayerTopRowDeferredOriginRx

#print axioms TcpLayerTopRowDeferredOriginRx.deferredRtoOrigin_snoc_received_eq
#print axioms TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_received
#print axioms TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_append_rx
