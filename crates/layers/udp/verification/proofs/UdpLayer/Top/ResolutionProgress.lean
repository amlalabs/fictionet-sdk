import UdpLayer.Inv.CallRel
import UdpLayer.Step.Recoverable

/-! A UDP run with recorded resolution debt can still finish by its own events. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

/-- UDP can send or refuse all it holds and report every failure, by its own steps alone. -/
theorem ResolutionCallRel.settles {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ (es : List (ResolutionEvent Msg)) (after : RunWithResolution), (∀ e ∈ es, e.below = [] ∧ e.above = []) ∧
      Rfc.Runs (· = q) (ResolutionEvent.step facts) es after ∧ after.pending = [] ∧ after.udp.errors = [] := by
  let measure (state : RunWithResolution) := 2 * state.pending.length + state.udp.errors.length
  let admissible (packet : PendingSend) :=
    ∀ host : Udp.Host.State,
      (packet.ended = false ∧ ∃ out, SendAllowed (sendFactsOf c host.ports host.bootstrap packet.request)
        packet.request (.sent out packet.reportedSource)) ∨
      ∃ reason, SendAllowed (heldFacts (sendFactsOf c host.ports host.bootstrap packet.request)
        packet.ended) packet.request (.refused reason)
  have finish : ∀ (count : Nat) (state : RunWithResolution), measure state = count →
      state.agrees → state.udp.errors.length ≤ state.udp.host.sent →
      (∀ packet ∈ state.pending, admissible packet) →
      ∃ (es : List (ResolutionEvent Msg)) (after : RunWithResolution), (∀ e ∈ es, e.below = [] ∧ e.above = []) ∧
        Rfc.Runs (· = state) (ResolutionEvent.step facts) es after ∧ after.pending = [] ∧ after.udp.errors = [] := by
    intro count
    induction count using Nat.strong_induction_on with
    | _ count ih =>
      intro state measured agrees enough canSend
      have extend (event : ResolutionEvent Msg) (next : RunWithResolution)
          (step : ResolutionEvent.step facts state event next)
          (own : event.below = [] ∧ event.above = []) (shorter : measure next < count)
          (bound : next.udp.errors.length ≤ next.udp.host.sent)
          (remains : ∀ packet ∈ next.pending, admissible packet) :
          ∃ (es : List (ResolutionEvent Msg)) (after : RunWithResolution), (∀ e ∈ es, e.below = [] ∧ e.above = []) ∧
            Rfc.Runs (· = state) (ResolutionEvent.step facts) es after ∧ after.pending = [] ∧ after.udp.errors = [] := by
        obtain ⟨events, after, theirs, run, done⟩ := ih (measure next) shorter next rfl step.2.1 bound remains
        exact ⟨event :: events, after, List.forall_mem_cons.2 ⟨own, theirs⟩,
          runs_append (runs_one step) run, done⟩
      cases errors : state.udp.errors with
      | cons reason rest =>
        let next : RunWithResolution :=
          { state with udp :=
            { state.udp with host := { state.udp.host with sent := state.udp.host.sent - 1 }
                             , errors := rest } }
        have positive : 0 < state.udp.host.sent := by rw [errors] at enough; simp only [List.length_cons] at enough; omega
        have delivery : RunStep (Message := Msg) state.udp (.deliverError reason) next.udp :=
          runStep_deliverError_iff.mpr
            ⟨⟨[], rest, errors, rfl⟩, ⟨positive, rfl, rfl⟩, rfl, rfl, rfl⟩
        apply extend (.ordinary (.deliverError reason)) next
          ⟨agrees, agrees, trivial, delivery, rfl⟩ ⟨rfl, rfl⟩
        · simp only [measure, next, ← measured, errors, List.length_cons]
          omega
        · simp only [next]
          rw [errors, List.length_cons] at enough
          omega
        · exact canSend
      | nil =>
        cases pending : state.pending with
        | nil =>
          exact ⟨[], state, by simp, .nil rfl, pending, errors⟩
        | cons packet rest =>
          have first : state.udp.sending = packet.taken :: rest.map PendingSend.taken := by
            rw [← agrees, pending, List.map_cons]
          have later : ∀ queued ∈ rest, admissible queued := by
            intro queued member
            exact canSend queued (by rw [pending]; exact List.mem_cons_of_mem _ member)
          by_cases failed : ∃ token, packet.resolution = .failed token
          · obtain ⟨token, debt⟩ := failed
            let next : RunWithResolution :=
              { udp := { state.udp with
                  host := { state.udp.host with sent := state.udp.host.sent + 1 }
                  errors := [.addressUnreachable6]
                  sending := rest.map PendingSend.taken }
                pending := rest }
            have refill : QueueResolutionError state.udp state.pending next.udp next.pending := by
              rw [pending]
              exact QueueResolutionError.queue state.udp packet [] rest token debt errors first
            apply extend .refill next ⟨agrees, rfl, refill⟩ ⟨rfl, rfl⟩
            · simp only [measure, next, ← measured, pending, errors, List.length_cons,
                List.length_nil]
              omega
            · simp [next]
            · exact later
          · have sendable : packet.resolution.isFailed = false := by
              cases status : packet.resolution with
              | ready => rfl
              | waiting _ => rfl
              | failed token => exact (failed ⟨token, status⟩).elim
            have available := canSend packet (by rw [pending]; exact List.mem_cons_self) state.udp.host
            let f := sendFactsOf c state.udp.host.ports state.udp.host.bootstrap packet.request
            rcases available with ⟨hend, out, allowed⟩ | ⟨reason, allowed⟩
            · have first' : state.udp.sending =
                  ⟨packet.request, packet.reportedSource, packet.slot, false⟩ :: rest.map PendingSend.taken := by
                rw [first, PendingSend.taken, hend]
              let event : Ev Msg := .send f packet.request packet.reportedSource out
              let next : RunWithResolution :=
                { udp := { state.udp with host := { state.udp.host with sent := state.udp.host.sent + 1 }
                                          , sending := rest.map PendingSend.taken }
                  pending := rest }
              have factual : event.Factual facts state.udp := by
                change f = facts.sendFacts _ _ _
                rw [sendFacts]
              have sent : RunStep state.udp event next.udp :=
                runStep_send_iff.mpr ⟨⟨[], _, _, first', rfl⟩, ⟨allowed, rfl⟩, rfl, rfl, rfl⟩
              apply extend (.ordinary event) next
                ⟨agrees, rfl, factual, sent, [], packet, rest, pending, rfl, hend, sendable, rfl⟩ ⟨rfl, rfl⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]
                omega
              · exact Nat.le_trans enough (Nat.le_succ _)
              · exact later
            · let event : Ev Msg := refuseEv f packet.request packet.reportedSource packet.ended reason
              let next : RunWithResolution :=
                { udp := { state.udp with sending := rest.map PendingSend.taken }, pending := rest }
              have factual : event.Factual facts state.udp := refuseEv_factual (by rw [sendFacts])
              have refused : RunStep state.udp event next.udp := refuseEv_step (pre := []) first allowed
              have occurrences : pendingSendsStep state.udp.host event state.pending next.pending := by
                rw [pending]
                exact refuseEv_pending (earlier := []) rfl rfl sendable
              apply extend (.ordinary event) next
                ⟨agrees, rfl, factual, refused, occurrences⟩
                ⟨show (refuseEv f packet.request packet.reportedSource packet.ended reason).below.map
                    Sum.inl = [] by
                    rw [(refuseEv_below f packet.request packet.reportedSource packet.ended reason)]
                    rfl,
                  (refuseEv_above f packet.request packet.reportedSource packet.ended reason)⟩
              · simp only [measure, next, ← measured, pending, List.length_cons]
                omega
              · exact enough
              · exact later
  refine finish (measure q) q rfl related.agrees related.sim.sentBound ?_
  intro packet present
  have fromQueue : packet.taken ∈ q.udp.sending := by
    rw [← related.agrees]
    exact List.mem_map.mpr ⟨packet, present, rfl⟩
  exact send_allowed_in_sim rows related.sim packet.taken fromQueue

/-- So the log of a host from its start can be finished at any time. -/
theorem ResolutionCallRel.recoverable {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c (.new facts) n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sendFacts : facts.sendFacts = sendFactsOf c) (now : Nat) :
    (formWithResolution Msg facts).Recoverable l now :=
  have ⟨es, _, own, run, done⟩ := related.settles rows sendFacts
  ⟨es, own, fun _ _ _ timed => (nomatch timed), _, runs_append related.held.1 run, done⟩

#print axioms ResolutionCallRel.recoverable

end UdpLayerTop
