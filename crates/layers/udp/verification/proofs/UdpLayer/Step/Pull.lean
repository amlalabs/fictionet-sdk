import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.NextSend
import UdpLayer.Lemmas.Sim.Refill
import UdpLayer.Lemmas.Sim.Rel

/-! # Pull keeps `Sim`

`pull_sim`: `Takes.pull` hands up a waiting IP SEND refusal under `rfc/udp`'s
`deliverError` rule (RFC 1122 3.4, 4.1.4), then takes a datagram whose
neighbour lookup failed into the free slot; or it refuses up a queued send that
may no longer go under its `failSend` rule (RFC 1191 6.2; RFC 8201 5.2),
checking its socket's sources again. It keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The application-visible event of a pull, with any transfer after it of a
send whose lookup failed into the SEND-result slot. -/
inductive PullRun (q : Udp.Host.Run) : List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  /-- No event. -/
  | none : PullRun q [] q
  /-- One run step. -/
  | one (e : Udp.Host.Ev Msg) (q' : Udp.Host.Run) (step : Udp.Host.RunStep (Message := Msg) q e q') :
      PullRun q [e] q'
  /-- Handing up an IP error frees the slot for an owed resolution result. -/
  | refill (reason : StackBoundary.SendRefusal) (cleared : Udp.Host.Run) (earlier later : List Udp.Host.Taken)
      (taken : Udp.Host.Taken) (delivered : Udp.Host.RunStep (Message := Msg) q (.deliverError reason) cleared)
      (removed : cleared.sending = earlier ++ taken :: later) :
      PullRun q [.deliverError reason]
        { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                       sending := earlier ++ later
                       errors := [.addressUnreachable6] }

/-- The events `es` a pull answered with `p` is, from run `q` to `q'`: each
factual, with a possible silent refill, nothing from below, from above or down,
what `p` hands up handed up, `Sim` after it, and nothing taken. -/
structure PullSteps (facts : Udp.Host.Facts) (q : Udp.Host.Run) (p : fictionet_core.layer.Pulled Ab)
    (c : Cfg) (s : Udp X M P R AD) (now : U64) (s' : Udp X M P R AD) (ups : List Up') (n : Usize)
    (es : List (Udp.Host.Ev Msg)) (q' : Udp.Host.Run) : Prop where
  /-- Each event is factual under `facts`. -/
  factual : ∀ e ∈ es, e.Factual facts q
  /-- The visible event and any report refill. -/
  steps : PullRun q es q'
  /-- The events take nothing from below. -/
  below : es.flatMap Udp.Host.Ev.below = []
  /-- The events take nothing from above. -/
  above : es.flatMap Udp.Host.Ev.above = []
  /-- What `p` hands up is the events' up. -/
  up : List.Forall₂ upRel (match (generalizing := false) p with | .Up x => [.record x] | _ => []) (es.flatMap Udp.Host.Ev.up)
  /-- The events give nothing down. -/
  down : es.flatMap Udp.Host.Ev.down = []
  /-- `Sim` after the pull, what `p` hands up handed up. -/
  sim : Sim mem c s' q' (ups ++ (match (generalizing := false) p with | .Up x => [.record x] | _ => [])) n
  /-- The pull takes nothing. -/
  not_taken : p ≠ .Taken
  /-- A record handed up takes a waiting error, or a send taken, off the run. -/
  shrinks : ∀ x, p = .Up x →
    2 * q'.sending.length + q'.errors.length < 2 * q.sending.length + q.errors.length
  /-- Nothing handed up: datagrams deferred at another time are retried. -/
  nothing : p = .Nothing → Retried mem s n now s'
  /-- A quiet pull has no RFC event. -/
  nothingRun : p = .Nothing → es = [] ∧ q' = q

/-- A pull that hands a record up while no IP error waits takes the send of
some socket that would go next, and refuses it up. -/
def PullDequeue (c : Cfg) (s next : Udp X M P R AD) (q after : Udp.Host.Run) (history : List Up')
    (now : U64) (n : Usize) (g : Nat → List Udp.Host.Taken)
    (events : List (Udp.Host.Ev Msg)) (p : fictionet_core.layer.Pulled Ab) : Prop :=
  s.send_error = none → ∀ x, p = .Up x →
    ∃ mid taken reason at_ old new, Retried mem s n now mid ∧
      events = [refuseEv (sendFactsOf c q.host.ports q.host.bootstrap taken.req) taken.req taken.source taken.ended reason] ∧
      Sim mem c next after history n ∧
      ConsumedSend mem c mid next q after history n g taken at_ old.waiting.val old new

/-- `Takes.pull` returns, and does what `PullSteps` and `PullDequeue` say; `g`
are the sends of each row before it. -/
theorem pull_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ p s', Returns ((Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now) (p, s')
      (∃ es q', PullSteps mem facts q p c s now s' ups n es q' ∧
        PullDequeue mem c s s' q q' ups now n g es p) := by
  cases free : s.send_error with
  | some why =>
    obtain ⟨delivered, sim⟩ := deliver_pending_ip_refusal_sim mem hs free
    have view : RowsWithSends mem c { s with send_error := none }
        { q with host := { q.host with sent := q.host.sent - 1 }, errors := [] }
        (ups ++ [.record (.IpResult (some s.send_error_at) (.Refused why))]) n g :=
      RowsWithSends.congr rowView rfl rfl fun handle => handlePort_append ups _ handle
    obtain ⟨s', q', refill, refilled, sim'⟩ := queue_failed_v6_sim mem hM hP hRows sim view
    have errors : q.errors = [ipSendRefusalOf why] := by rw [hs.errs, free]
    obtain ⟨steps, shorter⟩ : PullRun q [.deliverError (ipSendRefusalOf why)] q' ∧
        2 * q'.sending.length + q'.errors.length < 2 * q.sending.length + q.errors.length := by
      cases refilled with
      | full owed => exact (owed rfl).elim
      | clean => exact ⟨.one _ _ delivered, by simp [errors]⟩
      | taken _ _ consumed =>
        obtain ⟨earlier, later, split, rfl⟩ := consumed.split
        have sending : q.sending = earlier ++ _ :: later := split
        exact ⟨.refill _ _ earlier later _ delivered split, by rw [sending, errors]; simp⟩
    refine ⟨.Up (.IpResult (some s.send_error_at) (.Refused why)), s', pull_of_pulls mem (.owed free refill), _, q', {
      factual := fun _ member => by obtain rfl := List.mem_singleton.1 member; trivial
      steps, below := rfl, above := rfl, up := .cons rfl .nil, down := rfl, sim := sim'
      not_taken := (fun h => nomatch h), shrinks := fun _ _ => shorter, nothing := fun h => nomatch h
      nothingRun := fun h => nomatch h }, fun none_ => nomatch free.symm.trans none_⟩
  | none =>
    obtain ⟨turn, s1, next, retried, _, found⟩ := next_turn hRows hs now
    have sim := retried.sim hRows hs
    have quiet (run : Pulls mem s now .Nothing s1) : ∃ p s', Returns _ (p, s')
        (∃ es q', PullSteps mem facts q p c s now s' ups n es q' ∧ PullDequeue mem c s s' q q' ups now n g es p) :=
      ⟨.Nothing, s1, pull_of_pulls mem run, [], q, {
        factual := (fun _ member => nomatch member), steps := .none, below := rfl, above := rfl, up := .nil, down := rfl
        sim := (List.append_nil ups).symm ▸ sim, not_taken := (fun h => nomatch h), shrinks := fun _ h => nomatch h
        nothing := fun _ => retried, nothingRun := fun _ => ⟨rfl, rfl⟩ }, fun _ _ h => nomatch h⟩
    cases turn with
    | none => exact quiet (.idle free next)
    | some at_ =>
      have view := (retried.rewaits hRows).rewaits_sends rowView
      obtain ⟨sock, es, met, pay, m, taken, sends⟩ := next_send found view
      obtain ⟨can, goes, _, no⟩ := sends.can_go hRows sim
      cases can with
      | true => exact quiet (.ready free next sends.first goes)
      | false =>
        obtain ⟨notLocal, verdict, allowed⟩ := no rfl
        obtain ⟨s', sending, new, run, consumed, after⟩ := sends.refused hM hP hRows sim view verdict
        obtain ⟨earlier, later, split, rfl⟩ := consumed.split
        refine ⟨.Up (.Unsent at_ (if notLocal then .SourceNotLocal else .DoesNotFit) m.remote), s',
          pull_of_pulls mem (.judged free next sends.first goes (unsendable_to_run mem run)), _, _, {
            factual := fun _ member => by
              obtain rfl := List.mem_singleton.1 member
              exact refuseEv_factual (by rw [hsendFacts])
            steps := .one _ _ (refuseEv_step split allowed)
            below := by rw [List.flatMap_singleton, refuseEv_below]
            above := by rw [List.flatMap_singleton, refuseEv_above]
            up := by rw [List.flatMap_singleton, refuseEv_up]; exact .cons (by cases notLocal <;> rfl) .nil
            down := by rw [List.flatMap_singleton, refuseEv_down]
            sim := sim_ups after fun handle => handlePort_append ups _ handle
            not_taken := (fun h => nomatch h), shrinks := fun _ _ => by simp [split]
            nothing := (fun h => nomatch h), nothingRun := fun h => nomatch h },
          fun _ _ _ => ⟨s1, taken, _, at_, sock, new, retried, rfl, after, consumed⟩⟩

/-- `Takes.pull` returns, and does what `PullSteps` says. -/
theorem pull_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ p s', Returns ((Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now) (p, s')
      (∃ es q', PullSteps mem facts q p c s now s' ups n es q') := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨p, next, called⟩ :=
    pull_sim_from_rows mem hM hP hRows hs now facts view hsendFacts
  obtain ⟨events, after, steps, _⟩ := called.after
  exact ⟨p, next, called.returns, events, after, steps⟩

end UdpLayerSim
