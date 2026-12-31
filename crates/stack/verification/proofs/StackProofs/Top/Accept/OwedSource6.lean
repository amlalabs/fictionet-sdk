import LinkLayer.Top.WaitsOnRecord6
import StackProofs.Top.Accept.AssignedStand
import StackProofs.Top.Accept.NoAnycast
import StackProofs.Top.Control.AnsweredLog
import StackProofs.Top.Control.OwnHops

/-! # An IPv6 message that IP owes to one station has a source at Link

The host holds an IPv6 address when it owes a message to an IPv6 station that is no group (`Unheld6`), and an address it
holds is assigned at Link (`AssignedStand`). So Link has an address to ask for that station from. -/

open Aeneas.Std fictionet_layer_ip
open FictionetSpec.Ip IpLayerTop IpLayerHost LinkLayerTop

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {st : IpEvolvedState} {f : StackBoundary.Frame}

theorem AssignedStand.owed_source6 (stand : AssignedStand state m) (reached : PublicReached p state m)
    (ethernet : m.base.medium = .Ethernet) (sets : ∀ e ∈ m.linkLog, SetsNoAnycast e)
    (run : AccountedLog m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st)
    (owed : f ∈ st.q.owed) (six : f.nextHop.length = 16) (single : Host.multicast6 f.nextHop = false) :
    ¬ NoneAssigned6 state.ifaceState.stack.link := by
  have own := run.own_hops fun start => .start start fun _ no => by cases no
  have unheld := run.unheld6 (fun start => .start start fun _ no => by cases no) fun start => start.2.2.2.2.2.2.1.2.1
  obtain ⟨packet, goes⟩ := (own.owed f owed).resolve_left fun four => by have := four.hop; omega
  have runs : IpNativeRoutedRuns m.base.ipCfg [] [] [] publicInitialSix m.ipLog st :=
    runs_any_start run.runs
  obtain ⟨_, _, _, _, _, _, at_⟩ := reached_ip reached
  obtain ⟨-, -, -, -, -, -, same⟩ := ipNativeRoutedRuns_det runs at_.runsInit
  cases held : st.q.six.held with
  | nil =>
    have group := unheld held f owed packet.1 packet.2
    rw [goes.group rfl group] at single
    cases single.symm.trans group
  | cons cidr more =>
    have here : cidr ∈ st.q.six.held := held ▸ .head _
    rw [same, at_.inv.six.held] at here
    obtain ⟨entry, -, is⟩ := List.mem_map.mp here
    obtain ⟨_, given, _, assigned⟩ := stand.of_own6 (a := entry.address) reached runs
      (List.any_eq_true.mpr ⟨cidr, held ▸ .head _, by rw [← is]; exact beq_self_eq_true _⟩)
    exact fun none_ => none_ _ given ⟨assigned, own_unicast_of_reached reached ethernet sets _ given (by simp [assigned])⟩

end StackAcceptJoin
