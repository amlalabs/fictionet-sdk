import StackProofs.Top.Glue.PollUdpRetainedBundleShadow

/-! Recovery and upper refusals for live retained UDP histories. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

local notation "UdpState" => Udp UM U P Rows Addr

/-- From every retained state UDP can send or refuse all it has queued and hand up every error it
owes, by steps of its own that change no setting. -/
theorem RetainedUdpBundleState.drains {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ es q', (Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst) ∧
      (∀ e ∈ es, (retainedUdpForm facts₀ c₀).Own e) ∧ q'.res.pending = [] ∧ q'.res.udp.errors = [] := by
  let r := retainedUdpForm facts₀ c₀
  let Drains (from_ : RunWithConfig) := ∃ es q',
    (Rfc.Runs (· = from_) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst) ∧
      (∀ e ∈ es, r.Own e) ∧ q'.res.pending = [] ∧ q'.res.udp.errors = []
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  let ports0 := q.res.udp.host.ports
  let boots0 := q.res.udp.host.bootstrap
  let measure (state : Udp.Host.RunWithResolution) := 2 * state.pending.length + state.udp.errors.length
  let admissible (packet : Udp.Host.PendingSend) :=
    ∃ src : Udp.Host.Address,
      packet.reportedSource = some src ∧
      ((packet.ended = false ∧ ∃ out,
          RetainedSendAllowed (sendFactsOf c ports0 boots0 packet.request)
            packet.taken (.sent out (some src))) ∨
       (∃ reason, (reason = .doesNotFit ∨
            Udp.Host.SendFits (sendFactsOf c ports0 boots0 packet.request) packet.request) ∧
          RetainedSendAllowed (sendFactsOf c ports0 boots0 packet.request)
            packet.taken (.refused reason)))
  have finish : ∀ (count : Nat) (state : Udp.Host.RunWithResolution),
      measure state = count →
      state.udp.host.ports = ports0 →
      state.udp.host.bootstrap = boots0 →
      state.agrees → state.udp.errors.length ≤ state.udp.host.sent →
      (∀ packet ∈ state.pending, admissible packet) → Drains { res := state, live := q.live } := by
    intro count
    induction count using Nat.strong_induction_on with
    | _ count ih =>
      intro state measured hPorts hBoots agrees enough canSend
      have extend (ev : RetainedUdpEvent) (next : Udp.Host.RunWithResolution)
          (step : RetainedUdpEvent.step facts₀ c₀ { res := state, live := q.live } ev { res := next, live := q.live })
          (hP' : next.udp.host.ports = ports0) (hB' : next.udp.host.bootstrap = boots0)
          (first : ev.SizeFirst) (agrees' : next.agrees) (own : r.Own ev) (shorter : measure next < count)
          (bound : next.udp.errors.length ≤ next.udp.host.sent)
          (remains : ∀ packet ∈ next.pending, admissible packet) : Drains { res := state, live := q.live } := by
        obtain ⟨events, last, went, theirs, sent, told⟩ :=
          ih (measure next) shorter next rfl hP' hB' agrees' bound remains
        refine ⟨[ev] ++ events, last,
          RetainedUdpEvent.went_append (RetainedUdpEvent.went_one step first) went, ?_, sent, told⟩
        intro e mem'; rcases List.mem_cons.mp mem' with rfl | later
        · exact own
        · exact theirs e later
      cases errors : state.udp.errors with
      | cons reason rest =>
        let next : Udp.Host.RunWithResolution :=
          { state with udp := { state.udp with host := { state.udp.host with sent := state.udp.host.sent - 1 }, errors := rest } }
        have positive : 0 < state.udp.host.sent := by rw [errors] at enough; simp only [List.length_cons] at enough; omega
        have delivery : Udp.Host.RunStep (Message := Msg) state.udp (.deliverError reason) next.udp :=
          Udp.Host.runStep_deliverError_iff.mpr ⟨⟨[], rest, errors, rfl⟩, ⟨positive, rfl, rfl⟩, rfl, rfl⟩
        apply extend (.configured (.pull (.base (.ordinary (.deliverError reason))))) next
          ⟨rfl, agrees, agrees, trivial, delivery, rfl⟩ hPorts hBoots trivial agrees ⟨rfl, rfl⟩
        · simp only [measure, next, ← measured, errors, List.length_cons]; omega
        · simp only [next]; rw [errors, List.length_cons] at enough; omega
        · exact canSend
      | nil =>
        cases pending : state.pending with
        | nil => exact ⟨[], _, RetainedUdpEvent.went_none _, by simp, pending, errors⟩
        | cons packet rest =>
          have first : state.udp.sending = packet.taken :: rest.map Udp.Host.PendingSend.taken := by
            rw [← agrees, pending, List.map_cons]
          have later : ∀ queued ∈ rest, admissible queued :=
            fun queued hm => canSend queued (by rw [pending]; exact List.mem_cons_of_mem _ hm)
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
            apply extend (.configured (.pull (.base .refill))) next
              ⟨rfl, agrees, rfl, refill⟩ hPorts hBoots trivial rfl ⟨rfl, rfl⟩
            · simp only [measure, next, ← measured, pending, errors, List.length_cons, List.length_nil]; omega
            · simp [next]
            · exact later
          · have sendable : packet.resolution.isFailed = false := by
              cases status : packet.resolution with
              | ready => rfl
              | waiting _ => rfl
              | failed token => exact (failed ⟨token, status⟩).elim
            obtain ⟨src, hRep, hDrain⟩ := canSend packet (by rw [pending]; exact List.mem_cons_self)
            let sf := sendFactsOf c ports0 boots0 packet.request
            have hSfEq : sf = fLive.sendFacts state.udp.host.ports state.udp.host.bootstrap packet.request := by
              rw [hSf, hPorts, hBoots]
            rcases hDrain with ⟨hEnd, out, hAllow⟩ | ⟨reason, sizeFirst, hAllow⟩
            · let next : Udp.Host.RunWithResolution :=
                { udp := { state.udp with
                    host := { state.udp.host with sent := state.udp.host.sent + 1 },
                    sending := rest.map Udp.Host.PendingSend.taken },
                  pending := rest }
              have hStep : RetainedUdpEvent.step facts₀ c₀ { res := state, live := q.live }
                  (.retainedSend sf packet.request src out) { res := next, live := q.live } :=
                ⟨rfl, agrees, rfl, hSfEq, [], packet, rest, pending,
                  by simp [Udp.Host.PendingSend.requestAndSource, hRep], hEnd, sendable, hAllow, rfl, rfl⟩
              apply extend (.retainedSend sf packet.request src out) next hStep hPorts hBoots trivial rfl ⟨rfl, rfl⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]; omega
              · exact Nat.le_trans enough (Nat.le_succ _)
              · exact later
            · let next : Udp.Host.RunWithResolution :=
                { udp := { state.udp with sending := rest.map Udp.Host.PendingSend.taken }, pending := rest }
              have hStep : RetainedUdpEvent.step facts₀ c₀ { res := state, live := q.live }
                  (.retainedRefuse sf packet.request (some src) packet.ended reason) { res := next, live := q.live } :=
                ⟨rfl, agrees, rfl, hSfEq, [], packet, rest, pending,
                  by simp [Udp.Host.PendingSend.requestAndSource, hRep], rfl, sendable, hAllow, rfl, rfl⟩
              apply extend (.retainedRefuse sf packet.request (some src) packet.ended reason) next
                hStep hPorts hBoots sizeFirst rfl ⟨rfl, rfl⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]; omega
              · exact enough
              · exact later
  refine finish (measure q.res) q.res rfl rfl rfl
    st.body.agrees st.body.sentBound ?_
  intro packet present
  rw [← st.body.queueMap] at present
  obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp present
  obtain ⟨hLt, sock, hRow⟩ := st.body.tagPresent e heMem
  have hInRow : e.2 ∈ pendingAtRow e.1 tagged := List.mem_filterMap.mpr ⟨e, heMem, by simp⟩
  obtain ⟨es, met, pay, hTx⟩ := (st.body.fifo e.1 sock hLt hRow).tx
  obtain ⟨k, hk2, hGet⟩ := List.getElem_of_mem hInRow
  have hk1 : k < es.length := by rw [List.Forall₂.length_eq hTx.sends]; exact hk2
  have hSendK := (List.forall₂_iff_get.mp hTx.sends).2 k hk1 hk2
  change RetainedSendOf _ _ _ _ (es[k]'hk1) ((pendingAtRow e.1 tagged)[k]'hk2) at hSendK
  rw [hGet] at hSendK
  exact ⟨toAddress (es[k]'hk1).local, hSendK.reported, hSendK.exists_retained_drain⟩

/-- Every `RetainedUdpBundleState` is unconditionally `Recoverable` in `retainedUdpForm` at any time. -/
theorem RetainedUdpBundleState.recoverable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : Nat) :
    (retainedUdpForm facts₀ c₀).Recoverable l now := by
  obtain ⟨es, q', went, own, sent, told⟩ := st.drains hSendFacts
  exact ⟨es, own, (fun _ _ _ ht => nomatch ht), q', RetainedUdpEvent.went_after st.run went.1, sent, told⟩

/-- Immediate `OnTime` discharge from post-step `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.onTime {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s' : UdpState}
    {l es : List RetainedUdpEvent} {h' : List UdpPullHistoryItem}
    {q' : RunWithConfig} {tagged' : List (Usize × Udp.Host.PendingSend)}
    (st' : RetainedUdpBundleState mem c₀ facts₀ n s' (l ++ es) h' q' tagged')
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (t0 t1 : Nat) :
    OnTime (retainedUdpForm facts₀ c₀) l es t0 t1 :=
  fun _ => st'.recoverable hSendFacts t0

/-- Record an upper-layer refusal (`.above (.refusal reason)`) on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.upper_refusal {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) (reason : Ur) :
    RetainedUdpBundleState mem c₀ facts₀ n s
      (l ++ [.configured (.pull (.base (.ordinary .upperRefusal)))])
      (h ++ [.above (.refusal reason)]) q tagged ∧
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [.configured (.pull (.base (.ordinary .upperRefusal)))] q ∧
    ∀ e ∈ [RetainedUdpEvent.configured (.pull (.base (.ordinary .upperRefusal)))], e.Plain := by
  have step : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.ordinary .upperRefusal) q.res :=
    ⟨st.body.agrees, st.body.agrees, trivial, rfl, rfl⟩
  have run' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary .upperRefusal)))) q
      from ⟨rfl, step⟩)
  have kept' := kept_append_retained_base_events (events := [.ordinary .upperRefusal])
    (step := [.above (.refusal reason)]) st.kept ⟨q, run'⟩ rfl rfl .nil .nil
  refine ⟨⟨run', kept', ?_, st.slotSound⟩, RetainedUdpEvent.went_one ⟨rfl, step⟩ trivial⟩
  exact st.body.with_ups fun i => by
    rw [projectUdpHistory_append, ups_append]
    have empty : ups (projectUdpHistory [.above (.refusal reason)]) = [] := rfl
    rw [empty, List.append_nil]

#print axioms RetainedUdpBundleState.drains
#print axioms RetainedUdpBundleState.recoverable
#print axioms RetainedUdpBundleState.onTime
#print axioms RetainedUdpBundleState.upper_refusal

end StackGlue.Poll
