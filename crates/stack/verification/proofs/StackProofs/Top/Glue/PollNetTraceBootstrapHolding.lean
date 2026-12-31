import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollNetTraceBootstrapPermission

/-! # Who holds the permission to send from 0.0.0.0, read from the RFC run

The ports with the permission are a function of the events of the run (`udpHolding`). Only a
permission given adds one, and only its end and a close take one away. So where the log shows no permission
call, no port holds the permission after it that did not before (`held_before`); and where it shows no end and no
close, every port that did holds it still (`held_after`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ports that hold the permission after the event `e`, where `held` did before it. -/
def udpHoldingAfter (held : List Udp.Host.ReceivePort) (e : RetainedUdpEvent) : List Udp.Host.ReceivePort :=
  match e with
  | .configured (.pull (.base (.ordinary (.step (.permitBootstrap p) (.bootstrap .permitted))))) =>
    p :: held.filter (fun q => q != p)
  | .configured (.pull (.base (.ordinary (.step (.endBootstrap p) _))))
  | .configured (.pull (.base (.ordinary (.step (.close p) _)))) => held.filter (fun q => q != p)
  | _ => held

/-- The ports that hold the permission after the run `l` of a new host. -/
def udpHolding (l : List RetainedUdpEvent) : List Udp.Host.ReceivePort := l.foldl udpHoldingAfter []

/-- The host rules of `rfc/udp` change the ports with the permission as `udpHoldingAfter` says. -/
private theorem holding_host {st st' : Udp.Host.State} {e : Udp.Host.Event Msg} {r : Udp.Host.Result Msg}
    (step : Udp.Host.Step st e r st') : st'.bootstrap =
      udpHoldingAfter st.bootstrap (.configured (.pull (.base (.ordinary (.step e r))))) := by
  unfold Udp.Host.Step at step
  split at step
  case h_1 => obtain ⟨_, rfl⟩ := step; unfold Udp.Host.State.afterArrival; split <;> rfl
  case h_2 => obtain ⟨_, rfl⟩ := step; unfold Udp.Host.State.afterArrival; split <;> rfl
  case h_4 => obtain ⟨_, rfl⟩ := step; split <;> rfl
  case h_8 => obtain ⟨_, _, rfl⟩ := step; rfl
  all_goals first
    | exact step.elim
    | (subst step; rfl)
    | (obtain ⟨_, rfl⟩ := step; rfl)
    | (obtain ⟨_, _, rfl⟩ := step; rfl)

theorem udpHoldingAfter_step {facts : Udp.Host.Facts} {c : Cfg} {q next : RunWithConfig} {e : RetainedUdpEvent}
    (step : RetainedUdpEvent.step facts c q e next) :
    next.res.udp.host.bootstrap = udpHoldingAfter q.res.udp.host.bootstrap e := by
  cases e with
  | refresh live => obtain rfl := step; rfl
  | retainedSend => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, same_⟩ := step; rw [same_]; rfl
  | retainedRefuse => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, same_⟩ := step; rw [same_]; rfl
  | configured e =>
    cases e with
    | configure live => obtain rfl := step; rfl
    | grow => obtain rfl := step; rfl
    | refit => obtain ⟨_, _, rfl⟩ := step; rfl
    | pull e =>
      cases e with
      | reportPull => obtain rfl := step; rfl
      | base e =>
        obtain ⟨_, _, _, core⟩ := step
        cases e with
        | notice => rw [core.1]; rfl
        | refill =>
          generalize q.res.udp = u, q.res.pending = pending, next.res.udp = u', next.res.pending = pending' at core
          cases core; rfl
        | ordinary e =>
          obtain ⟨_, run, _⟩ := core
          cases e with
          | step e r => exact holding_host (Udp.Host.runStep_step_iff.mp run).step
          | bound => exact holding_host (Udp.Host.runStep_bound_iff.mp run).step
          | take => rw [(Udp.Host.runStep_take_iff.mp run).host]; rfl
          | send => exact holding_host run.2.1
          | failSend => exact holding_host run.2.1
          | failEnded => exact holding_host run.2.1
          | takeError => rw [run.2.1]; rfl
          | deliverError => exact holding_host run.2.1
          | upperRefusal => rw [show next.res.udp = q.res.udp from run]; rfl

/-- Along a whole run. -/
theorem udpHolding_run {facts : Udp.Host.Facts} {c : Cfg} {l : List RetainedUdpEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts c) l q) :
    q.res.udp.host.bootstrap = udpHolding l := by
  induction run with
  | nil made => rw [made.2]; rfl
  | snoc _ step ih =>
    rw [udpHoldingAfter_step step, ih, udpHolding, udpHolding, List.foldl_append]; rfl

/-- The event gives a port the permission. -/
def UdpPermits (e : RetainedUdpEvent) : Prop :=
  ∃ p, e = .configured (.pull (.base (.ordinary (.step (.permitBootstrap p) (.bootstrap .permitted)))))

theorem udpHoldingAfter_subset {e : RetainedUdpEvent} (no : ¬ UdpPermits e) (held : List Udp.Host.ReceivePort) :
    ∀ p ∈ udpHoldingAfter held e, p ∈ held := by
  intro p here
  unfold udpHoldingAfter at here
  split at here
  · exact (no ⟨_, rfl⟩).elim
  · exact List.mem_of_mem_filter here
  · exact List.mem_of_mem_filter here
  · exact here

/-- Events that give no permission leave no new holder. -/
theorem udpHolding_append_subset {l more : List RetainedUdpEvent} (no : ∀ e ∈ more, ¬ UdpPermits e) :
    ∀ p ∈ udpHolding (l ++ more), p ∈ udpHolding l := by
  unfold udpHolding
  rw [List.foldl_append]
  generalize l.foldl udpHoldingAfter [] = held
  induction more generalizing held with
  | nil => exact fun _ here => here
  | cons e rest ih =>
    intro p here
    exact udpHoldingAfter_subset (no e (List.mem_cons_self ..)) held p
      (ih (fun e here => no e (List.mem_cons_of_mem _ here)) _ p here)

/-- The event ends the permission of a port. -/
def UdpEnds (e : RetainedUdpEvent) : Prop :=
  ∃ p r, e = .configured (.pull (.base (.ordinary (.step (.endBootstrap p) r)))) ∨
    e = .configured (.pull (.base (.ordinary (.step (.close p) r))))

/-- Events that end none leave every holder. -/
theorem udpHolding_append_keeps {l more : List RetainedUdpEvent} (no : ∀ e ∈ more, ¬ UdpEnds e)
    {q : Udp.Host.ReceivePort} (held : q ∈ udpHolding l) : q ∈ udpHolding (l ++ more) := by
  unfold udpHolding
  rw [List.foldl_append]
  refine List.foldlRecOn more udpHoldingAfter (motive := (q ∈ ·)) held fun held here e there => ?_
  unfold udpHoldingAfter
  split
  · by_cases is_ : q = ‹_› <;> simp [is_, here]
  · exact (no _ there ⟨_, _, .inl rfl⟩).elim
  · exact (no _ there ⟨_, _, .inr rfl⟩).elim
  · exact here

/-- What an event of the run took from above is read off an item of the log. -/
private theorem read_above {facts : Udp.Host.Facts} {c : Cfg} {l more : List RetainedUdpEvent}
    {h items : List PublicUdpHistoryItem} (before : Kept (retainedUdpForm facts c) publicUdpReading l h)
    (after : Kept (retainedUdpForm facts c) publicUdpReading (l ++ more) (h ++ items)) {e : RetainedUdpEvent}
    (here : e ∈ more) {w} (took : w ∈ (retainedUdpForm facts c).above e) :
    ∃ asked, .above asked ∈ items ∧ ∃ past, w = publicUdpReading.above past asked := by
  have both := after.above
  rw [List.flatMap_append, tookAbove_append, before.above, List.append_right_inj] at both
  rcases mem_tookAbove (both ▸ List.mem_flatMap.mpr ⟨e, here, took⟩) with ⟨asked, there, past, is_⟩ | free
  · exact ⟨asked, mem_aboves.mp there, past, is_⟩
  · cases free

/-- Only the permission call is read as one. -/
private theorem reads_permit {past} {asked : Asked layer.NoUnit Ur PublicUdpQuestion} {p : Udp.Host.ReceivePort}
    (reads : .inl (.permitBootstrap p) = publicUdpReading.above past asked) : ¬ NoPermitItem (.above asked) := by
  intro no
  cases asked with
  | unit rq _ => exact nomatch rq
  | request rq => exact nomatch rq
  | refusal why => cases reads
  | call q =>
    rcases q with ((⟨call, out⟩ | ⟨⟩) | request)
    · cases call with
      | PermitBootstrap => exact no
      | Query query => cases query <;> cases reads
      | _ => cases reads
    · cases reads
    · cases reads

/-- Only an end of a permission and a close are read as one. -/
private theorem reads_end {past} {asked : Asked layer.NoUnit Ur PublicUdpQuestion} {p : Udp.Host.ReceivePort}
    (reads : .inl (.endBootstrap p) = publicUdpReading.above past asked ∨
      .inl (.close p) = publicUdpReading.above past asked) : ¬ NoEndItem (.above asked) := by
  intro no
  cases asked with
  | unit rq _ => exact nomatch rq
  | request rq => exact nomatch rq
  | refusal why => rcases reads with reads | reads <;> cases reads
  | call q =>
    rcases q with ((⟨call, out⟩ | ⟨⟩) | request)
    · cases call with
      | EndBootstrap | Close => exact no
      | Query query => cases query <;> rcases reads with reads | reads <;> cases reads
      | _ => rcases reads with reads | reads <;> cases reads
    · rcases reads with reads | reads <;> cases reads
    · rcases reads with reads | reads <;> cases reads

/-- Where the log shows no permission call, the run has no event that gives one. -/
theorem udpPermits_none {facts : Udp.Host.Facts} {c : Cfg} {l more : List RetainedUdpEvent}
    {h items : List PublicUdpHistoryItem} (before : Kept (retainedUdpForm facts c) publicUdpReading l h)
    (after : Kept (retainedUdpForm facts c) publicUdpReading (l ++ more) (h ++ items))
    (no : ∀ item ∈ items, NoPermitItem item) : ∀ e ∈ more, ¬ UdpPermits e := by
  rintro _ here ⟨p, rfl⟩
  obtain ⟨_, there, _, reads⟩ := read_above before after here (List.mem_singleton_self _)
  exact reads_permit reads (no _ there)

/-- Where it shows no end of a permission and no close, the run has no event of one. -/
theorem udpEnds_none {facts : Udp.Host.Facts} {c : Cfg} {l more : List RetainedUdpEvent}
    {h items : List PublicUdpHistoryItem} (before : Kept (retainedUdpForm facts c) publicUdpReading l h)
    (after : Kept (retainedUdpForm facts c) publicUdpReading (l ++ more) (h ++ items))
    (no : ∀ item ∈ items, NoEndItem item) : ∀ e ∈ more, ¬ UdpEnds e := by
  rintro _ here ⟨p, _, rfl | rfl⟩ <;>
    obtain ⟨_, there, _, reads⟩ := read_above before after here (List.mem_singleton_self _)
  · exact reads_end (.inl reads) (no _ there)
  · exact reads_end (.inr reads) (no _ there)

section State

variable {p : PublicProfile} {state after : p.State} {m next : PublicModel p}

/-- The row `i` of UDP holds the permission on `port`. -/
abbrev PublicHolds (p : PublicProfile) (sockets : p.Sockets) (port : U16) (i : Usize) : Prop :=
  UdpHolds p.udp.fictionet_layer_udpmemoryMemoryInst sockets.udp.udp port i

/-- The datagram accepted as number `id` waits to go from 0.0.0.0, and may. -/
abbrev UdpGoes (p : PublicProfile) (sockets : p.Sockets) (accepted : List PublicUdpOrdinalEntry) (id : Nat) : Prop :=
  UdpMayGo p.udp.fictionet_layer_udpmemoryMemoryInst sockets.udp.udp accepted id

/-- A row that holds the permission stands for a port of the run that does. -/
theorem PublicReached.holding (reached : PublicReached p state m) {port : U16} {i : Usize}
    (holds : PublicHolds p state.sockets port i) : ∃ q ∈ udpHolding m.udp.ordinary, q.port = port.val := by
  obtain ⟨q, tagged, st, _⟩ := reached.udp.aligned
  obtain ⟨row, read, port_, boot⟩ := holds
  have inside : i.val < m.udpRows.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (p.storage.udpLayer.rows.2.2.1 _ _ i st.body.count (Nat.le_of_not_lt past)))
  have sock := st.body.boot.acquiring i row inside read boot
  rw [← udpHolding_run st.run]
  exact ⟨portOfSock row, (st.body.boot.ports _).mpr
    ⟨i, row, ⟨inside, read, sock.port_ne, boot, (st.checks i row read).1 boot⟩, rfl⟩, by rw [← port_]; rfl⟩

/-- And the other way round. -/
theorem PublicReached.holder (reached : PublicReached p state m) {port : U16} {q : Udp.Host.ReceivePort}
    (held : q ∈ udpHolding m.udp.ordinary) (port_ : q.port = port.val) : ∃ i, PublicHolds p state.sockets port i := by
  obtain ⟨run, tagged, st, _⟩ := reached.udp.aligned
  rw [← udpHolding_run st.run] at held
  obtain ⟨i, row, at_, rfl⟩ := (st.body.boot.ports q).mp held
  exact ⟨i, row, at_.row, UScalar.eq_of_val_eq port_, at_.acquiring⟩

/-- **No permission call, no new holder.** Between two reached states where the log shows no such call, a
port that some row holds the permission on after had one that did before. -/
theorem PublicReached.held_before (reached : PublicReached p state m) (there : PublicReached p after next)
    {seen : List (PublicObservation p)} (follows : m.Follows seen next)
    (no : ∀ item ∈ (PublicObservation.udps seen).model, NoPermitItem item) {port : U16} {i : Usize}
    (holds : PublicHolds p after.sockets port i) : ∃ j, PublicHolds p state.sockets port j := by
  obtain ⟨q, here, port_⟩ := there.holding holds
  have kept := there.crossed.udp
  rw [follows.base, follows.udpRun, follows.udpLog, PublicUdpLog.model_append] at kept
  rw [follows.udpRun] at here
  exact reached.holder (udpHolding_append_subset (udpPermits_none reached.crossed.udp kept no) q here) port_

/-- **No end and no close, no holder lost.** Between two reached states where the log shows neither, a port that
some row held the permission on before has one that does after. -/
theorem PublicReached.held_after (reached : PublicReached p state m) (there : PublicReached p after next)
    {seen : List (PublicObservation p)} (follows : m.Follows seen next)
    (no : ∀ item ∈ (PublicObservation.udps seen).model, NoEndItem item) {port : U16} {i : Usize}
    (holds : PublicHolds p state.sockets port i) : ∃ j, PublicHolds p after.sockets port j := by
  obtain ⟨q, here, port_⟩ := reached.holding holds
  have kept := there.crossed.udp
  rw [follows.base, follows.udpRun, follows.udpLog, PublicUdpLog.model_append] at kept
  refine there.holder ?_ port_
  rw [follows.udpRun]
  exact udpHolding_append_keeps (udpEnds_none reached.crossed.udp kept no) here

end State

#print axioms PublicReached.held_before
#print axioms PublicReached.held_after

end StackGlue.Poll
