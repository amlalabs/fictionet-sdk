import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # What native `pull` did with no SEND error owed

The chosen head stays, waits for a source, or is dropped and reported. A drop
takes one entry of one row, whose later sources are checked again. An ordinary
packet's refusal is the run's. A wildcard's is the log's `refuseWildcard`. A named
entry's is `PublicNamedPull`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Pulled

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The answer of `pull` on `u`, whose host is `c`, and the history after it. -/
inductive PublicSourcePulled (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (c : Cfg) (history : PublicSourceHistory)
    (u : UdpState) : layer.Pulled Ab → PublicSourceHistory → Prop
  /-- No row is chosen, or the chosen head, ordinary or a wildcard, stays for
  `prepare`. -/
  | stays : PublicSourcePulled c₀ facts₀ c history u .Nothing
      (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups)
  /-- The host has no source in the family of the wildcard `t`, first on its row. -/
  | waits {t : ColdWildcardTracked} (queued : .wildcard t ∈ history.entries) (head : t.pos = 0)
      (unchecked : t.phase = .unchecked) (noSource : coldWildcardNoSource t.occ.family u.source4 u.source6) :
      PublicSourcePulled c₀ facts₀ c history u .Nothing
        (history.next [] [] (history.entries.map (·.settled)) history.refusal history.lookups)
  | wildcard {t : ColdWildcardTracked} (queued : .wildcard t ∈ history.entries) (head : t.pos = 0)
      (unfit : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family t.occ.remote len u.size4_max u.size6_max = ok false) :
      PublicSourcePulled c₀ facts₀ c history u (.Up (.Unsent t.occ.slot .DoesNotFit t.occ.remote))
        (history.next [] (.source (.refuseWildcard t.occ t.pos .DoesNotFit) ::
            publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot))
          (publicSourceDropped c history.entries t.occ.slot) history.refusal
          (history.lookups.set t.occ.slot .none))
  | ordinary {i : Usize} {q : RunWithConfig} {earlier later : List (Usize × Udp.Host.PendingSend)}
      {packet : Udp.Host.PendingSend} {why : Udp.Host.SendRefusal} {p : layer.Pulled Ab}
      {destination : addresses.Address}
      (ordinary : publicSourceAt history.entries i 0 = false)
      (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) history.ordinary q)
      (pending : q.res.pending = (earlier ++ (i, packet) :: later).map Prod.snd)
      (first : pendingAtRow i earlier = []) (idle : history.lookups i = .none)
      (to_ : toAddress destination = packet.request.destination)
      (answer : (p = .Up (.Unsent i .DoesNotFit destination) ∧ why = .doesNotFit) ∨
        (p = .Up (.Unsent i .SourceNotLocal destination) ∧ why = .sourceNotLocal)) :
      PublicSourcePulled c₀ facts₀ c history u p
        (history.next [coldWildcardOrdinaryRefusal c₀ q packet why]
          (publicLayerLog (pulled p) ++ publicSourceRechecks c 1 (publicSourceBehind history.entries i))
          (publicSourceDropped c history.entries i) history.refusal history.lookups)
  | named {t : ExplicitUdpTracked} {p : layer.Pulled Ab} {after : PublicSourceHistory}
      (queued : .named t ∈ history.entries) (head : t.pos = 0) (pull : PublicNamedPull c history t p after) :
      PublicSourcePulled c₀ facts₀ c history u p after

  /-- A datagram from 0.0.0.0 left: it does not fit, or it may not go (its permission has
  ended or was given anew, or its remote is not 255.255.255.255). -/
  | bootstrap {t : BootstrapUdpTracked} {fits : Bool}
      (queued : .bootstrap t ∈ history.entries) (head : t.pos = 0)
      (size : ∀ len : Usize, len.val = t.occ.payload.length →
        fits_family (.V4 t.occ.remote) len u.size4_max u.size6_max = ok fits) :
      PublicSourcePulled c₀ facts₀ c history u 
        (.Up (.Unsent t.occ.slot (if fits then .SourceNotLocal else .DoesNotFit) (.V4 t.occ.remote)))
        (history.next [] (.source (.bootstrap (.refuse t.occ (if fits then .SourceNotLocal else .DoesNotFit))) ::
            publicSourceRechecks c 1 (publicSourceBehind history.entries t.occ.slot))
          (publicSourceDropped c history.entries t.occ.slot) history.refusal
          (history.lookups.set t.occ.slot .none))

end Pulled

end StackGlue.Poll
