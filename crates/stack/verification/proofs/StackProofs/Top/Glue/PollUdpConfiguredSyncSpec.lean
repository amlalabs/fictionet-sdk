import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import UdpLayer.Lemmas.Sim.HostAddress
import UdpLayer.Top.Form.Configured
import UdpLayer.Top.Form.PullProjection
import UdpLayer.Top.Form.RetainedProjects

/-! Over the evolving UDP configuration form (`UdpLayerTop.udpConfiguredForm`): minimal
native-vs-RFC counterexamples, the relation whose addresses are checked or still
to be checked (`UdpConfiguredRel`), and bidirectional `UdpReportPullRel` / `UdpSizeStateRel`
embeddings.

`FittingQueueSourcesCompatible` is what a sync asks of the queued sends.
Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvingConfigAndCounterexamples

/-- Minimal counterexample to static `Udp.Host.Facts` across a source-address change. -/
theorem static_facts_blocks_source_change
    (hPre hPost : Udp.Host.HostView) (qry : Udp.Host.Query)
    (rPre rPost : Udp.Host.Result Msg) (qPre qPost : Udp.Host.Run)
    (hDiff : hPre.addresses ≠ hPost.addresses) (facts : Udp.Host.Facts)
    (h1 : Udp.Host.Ev.Factual (Message := Msg) facts qPre (.step (.query hPre qry) rPre))
    (h2 : Udp.Host.Ev.Factual (Message := Msg) facts qPost (.step (.query hPost qry) rPost)) :
    False := by
  change hPre = facts.host at h1; change hPost = facts.host at h2
  exact hDiff (by rw [h1, h2])

/-- Minimal counterexample to emitting `DoesNotFit` for a fitting queued send
whose local source was removed (`crates/layers/udp/src/lib.rs:2018, 2040-2043`
`Udp::unsendable` vs `rfc/udp` `RefusalAllowed`). -/
theorem unsendable_removed_source_doesNotFit_conflict
    (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest)
    (hFits : Udp.Host.SendFits f req)
    (hAllowed : Udp.Host.SendAllowed f req (.refused .doesNotFit)) : False :=
  hAllowed hFits

/-- Minimal counterexample to primary-source drift on a queued unspecified-source
send (`UdpLayer/Inv/Sim.lean:404` and `rfc/udp` `SendAllowed`). -/
theorem primary_source_change_blocks_unspecified_queued_send
    (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest) (a b : Udp.Host.Address)
    (o : Udp.Host.IpSend) (hNone : req.source = none)
    (hChosen : f.chosenSource = some b) (hNe : b ≠ a)
    (hAllowed : Udp.Host.SendAllowed f req (.sent o (some a))) : False := by
  obtain ⟨src, _, _, _, _, _, _, _, _, hSrc, hRep, _, _, _, _⟩ := hAllowed
  simp only [Udp.Host.sendSource, hNone, hChosen, Option.some.injEq] at hSrc
  exact hNe (hSrc.trans (hRep a rfl).symm)

end EvolvingConfigAndCounterexamples

section OrthogonalRelationAndEmbeddings

/-- Compatibility of every currently queued send in `q.sending` with target live `c'`. -/
def QueueSourcesCompatible (c' : Cfg) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending,
    ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a))

theorem queueSourcesCompatible_nil (c' : Cfg) (q : Udp.Host.Run) (hNil : q.sending = []) :
    QueueSourcesCompatible c' q := by
  intro p hp; rw [hNil] at hp; cases hp

theorem queueSourcesCompatible_of_subset {c' : Cfg} {q q' : Udp.Host.Run}
    (hSub : ∀ p, p ∈ q'.sending → p ∈ q.sending) (hCompat : QueueSourcesCompatible c' q) :
    QueueSourcesCompatible c' q' :=
  fun p hp => hCompat p (hSub p hp)

/-- `QueueSourcesCompatible`, asked only of the queued sends that fit under `c'`: one that does not fit
is refused for its size when its turn comes, whatever its source.

Not covered: the link takes 1500 octets and the host has 10.0.0.1; a socket queues 1,400
octets; the link takes 1279 and the host has 10.0.0.9 instead; the link takes 1500 again. The
datagram stays queued, fits again, and its source is no longer one the settings give. -/
def FittingQueueSourcesCompatible (c' : Cfg) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending, Udp.Host.SendFits (sendFactsOf c' [] [] p.req) p.req →
    ∃ a, p.source = some a ∧
      ((p.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
       (a ∈ hostAddressesOf c' ∧ Udp.Host.sendSource (sendFactsOf c' [] [] p.req) p.req = some a))

theorem QueueSourcesCompatible.fitting {c' : Cfg} {q : Udp.Host.Run}
    (compatible : QueueSourcesCompatible c' q) : FittingQueueSourcesCompatible c' q :=
  fun p queued _ => compatible p queued

/-- It gives what the configured run asks of the sources. -/
theorem FittingQueueSourcesCompatible.suit {c' : Cfg} {q : Udp.Host.Run}
    (compatible : FittingQueueSourcesCompatible c' q) : FittingSourcesSuit c' q.sending := by
  intro p queued fits src reported
  obtain ⟨a, told, suits⟩ := compatible p queued fits
  obtain rfl := Option.some.inj (told.symm.trans reported)
  exact suits

end OrthogonalRelationAndEmbeddings

#print axioms static_facts_blocks_source_change
#print axioms unsendable_removed_source_doesNotFit_conflict
#print axioms primary_source_change_blocks_unspecified_queued_send
#print axioms queueSourcesCompatible_nil
#print axioms queueSourcesCompatible_of_subset
end StackGlue.Poll
