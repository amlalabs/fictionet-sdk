import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollNativeUnifiedIpTimeoutSet

/-! # The call that sets the reassembly timeout

It is one event of IP's log and one native call in the book, which sends nothing. Link, the
transports and what passed between the layers stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem PublicLowerReached.timeout_set {before : p.Iface} {m : PublicModel p} (at_ : PublicLowerReached p before m)
    {out : Stack p.R p.MB} {ms : U64} (run : Stack.set_reassembly_timeout_ms before.stack ms = ok out) :
    ∃ ip owed, IpOwedCalls [⟨.setReassembly ms, before.stack.last_now, before.stack.ip, out.ip⟩]
        m.owed.ip m.owed.book owed.ip owed.book ∧
      PublicLowerReached p { before with stack := out } (m.configured m.applied m.linkTarget [] ip owed) := by
  have next := ipNativeUnifiedRel_timeout (before := before.stack) at_.lower.ip run
  obtain ⟨owed, calls, book⟩ := at_.owed.called (more := [.timed (.set ms)]) (.setReassembly run)
    (.setReassembly run) rfl
  refine ⟨[.timed (.set ms)], owed, calls, ?_⟩
  obtain rfl := stack_set_reassembly_timeout run
  refine ⟨?_, ⟨at_.ready.linkDue, at_.ready.linkClock, at_.ready.ipClock⟩, at_.sources.of_cache_eq rfl rfl, at_.anyIpCopied, at_.medium,
    at_.marked, at_.deviceMtu, at_.maxTime, at_.timeRead, ?_, book⟩
  · simp only [PublicModel.configured, List.append_nil]
    rcases at_.lower with staged | aligned
    · exact .inl ⟨staged.link, staged.targetTime, next, staged.clock⟩
    · exact .inr ⟨aligned.link, next, aligned.clock⟩
  · have installed := at_.installed
    unfold InstalledRoutesFrom InstalledContextRoutes at installed ⊢
    simp only [PublicModel.configured] at installed ⊢
    exact installed

theorem PublicReached.timeout_set {before : p.State} {m : PublicModel p} (reached : PublicReached p before m)
    {out : Stack p.R p.MB} {ms : U64} (run : Stack.set_reassembly_timeout_ms before.ifaceState.stack ms = ok out)
    {made : PublicCall p before (before.withStack out)} (device : made.DeviceCalls [])
    (one : made.IpSteps [⟨.own, [stackCall (.setReassembly ms) before.ifaceState.stack out]⟩]) : made.Steps m := by
  obtain ⟨ip, owed, calls, lower⟩ := reached.lower.timeout_set run
  have linked : LinkedRecords (m.linkEvents) (m.ipEvents) := reached.crossed.lower.linked
  have joined := lower.joined linked
  obtain ⟨quiet, read, over, frames⟩ := configurationSeen_quiet (p := p) [] ip
  exact ⟨_, configurationSeen [] ip, {
    follows := m.configured_follows _ _ [] ip ⟨_, calls⟩
    device := quiet ▸ device, frames := frames
    ipSteps := ⟨[⟨⟨.own, [_]⟩, m, m⟩], one,
      .own (m.configured_follows _ _ [] ip ⟨_, calls⟩) calls (by exact nofun) rfl rfl rfl List.prefix_rfl⟩
    bypass := fun _ here => by simp [configurationSeen] at here
    read := fun _ here => by rw [read] at here; cases here
    overLimit := fun _ here => by rw [over] at here; cases here }, {
    lower, tcp := reached.tcp
    udp := ⟨reached.udp.carrier, reached.udp.aligned, reached.udp.ledger, reached.udp.rooms⟩
    crossed := { lower := joined, ip := joined.upper, tcp := reached.crossed.tcp, udp := reached.crossed.udp
                 upper := reached.crossed.upper }
    synced := reached.synced }⟩

#print axioms PublicLowerReached.timeout_set
#print axioms PublicReached.timeout_set

end StackGlue.Poll
