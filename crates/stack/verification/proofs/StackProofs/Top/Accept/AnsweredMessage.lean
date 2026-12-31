import IpLayer.Top.PutOffReady
import StackProofs.Top.Accept.QuietAtMade
import StackProofs.Top.Accept.ResolvedBegun
import StackProofs.Top.Control.PublicRecord

/-! # What IP owed a neighbor went before Link gave up its place

Where the rounds of a poll first stop, no lookup has taken the place of a neighbor that Link knew when
the sending began. There IP's first message waits for no such neighbor (`StoppedAt.first_message`), and Link gives up a
place in a poll only of one that it knew then (`CallRan.resolved_begun`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop LinkLayerState LinkLayerTop StackGlue.Poll StackAcceptJoin

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- Before the lookups put off have their turn, IP's first message waits for no neighbor known when the loop began. -/
private theorem _root_.StackGlue.Poll.StoppedAt.first_message {begun mid : p.State} {mb mm : PublicModel p}
    {received quiet rest : List (PublicObservation p)}
    (at_ : StoppedAt m next seen begun mid mb mm received quiet rest)
    {hop : U128} (known : Resolved6 begun.ifaceState.stack.link hop) :
    ∃ st,
      ControlRun mm.base.ipCfg (ipEvolvedStart mm.base.ipCfg [] [] [] publicInitialSix mm.base.ipStart) mm.ipLog st ∧
      ∀ f more, st.q.owed = f :: more → f.nextHop ≠ bytes16 hop := by
  obtain ⟨_, _, _, _, _, st, recorded⟩ := at_.reached.ipRel.1
  have clock := at_.reached.lower.ready.ipClock
  have small := at_.lower.2.small
  refine ⟨st, (recorded.control.reasons at_.reached.covered).control, fun f more first is => ?_⟩
  have put : PutOff mid.ifaceState.stack.ip 0#u64 f.nextHop :=
    (at_.message.message recorded.reports (put_off_of_not_ready recorded.reports recorded.inv.owed
      (StackEffect.of_owes_nothing at_.owes).1 at_.message.named (by rw [Machines.callNow_val]; omega) (Nat.zero_le _))).2 f more first
  rw [is, ← sixteen_octets, ← (IpLayerWire.addrOf_v6 hop).2] at put
  exact at_.nonePutOff _ _ put (by rwa [AddressOctets.u128_from_to])

/-- **`answeredMessage`**, for a poll that sends and whose frames the device all took. -/
theorem CallRan.answeredMessage (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (took : step.refused = []) (a : _root_.Link.Nd.Ip6)
    (gaveUp : GaveUp s r (recordsSeen seen items) a) : ∃ part, part <+: (recordsSeen seen items).ipLog ∧
      IpNow s { r with ipLog := r.ipLog ++ part } fun st => ∀ f rest, st.q.owed = f :: rest → f.nextHop ≠ a.toList := by
  obtain ⟨_, _, _, mm, received, quiet, rest, at_⟩ := c.stopped_at sending took
  obtain ⟨hop, is, known⟩ := c.resolved_begun at_ gaveUp
  obtain ⟨st, run, waits⟩ := at_.first_message known
  have base : mm.base = m.base := at_.quiet.base.trans at_.received.base
  refine ⟨PublicObservation.ipSteps (received ++ quiet), ⟨PublicObservation.ipSteps rest, ?_⟩, st, ?_, is ▸ waits⟩
  · rw [← PublicObservation.ipSteps_append, List.append_assoc, ← at_.parts]
    rfl
  · rw [c.stood.with_.records.ipLog, PublicObservation.ipSteps_append, ← List.append_assoc,
      ← at_.received.ipLog, ← at_.quiet.ipLog]
    exact c.stood.with_.holds.control (base ▸ run)

end StackAccept
