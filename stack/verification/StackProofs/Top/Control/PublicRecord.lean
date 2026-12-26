import StackProofs.Top.Control.AnyStart
import StackProofs.Top.Glue.PollDeadlineIp
import StackProofs.Top.Glue.PollNetTrace
import StackProofs.Top.Glue.PollNetTraceLinkIpv6

/-! # The record of IP behind any public calls

`public_calls_controlled`: after any sequence of public calls from the state the constructors made, every
event of IP's record is explained, its message goes by its own path, and what is said of an arrival holds of
it. `PublicReached.controlled` says so of any state that public calls reach, and what IP waits for there.
`PublicReached.ip_left`: every packet IP left alone is one the text lets it leave.

Every event is covered (`CoveredEvent`): IP has an event about an IPv6 packet only on a link with an MTU of 1280
or more (`ipv6_events_only_from_1280`). -/

open Aeneas.Std Result fictionet_layer_ip
open FictionetSpec.Ip.Host IpLayerHost IpLayerAcceptance.Runs
open IpLayerTop StackAccept
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- At a state that public calls reach, every event of IP's record is covered. -/
theorem PublicReached.covered {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) : ∀ e ∈ m.ipLog, CoveredEvent m.base.ipCfg e := by
  rintro e logged ev p known - ⟨group, rfl | ⟨k, rfl⟩⟩ small <;>
    exact absurd (ipv6_events_only_from_1280 reached logged known rfl) (Nat.not_le.mpr small)

/-- At a state that public calls reach the record of IP is a run in which every event is accounted for. When the run
ends owing a message and IP's wake is later than `t`, IP waits at `t` with the first one it owes, or was told to wait and
not for which hop. -/
theorem PublicReached.controlled {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    ∃ st, AccountedLog m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart) m.ipLog st ∧
      ∀ f more t wake, st.q.owed = f :: more →
        Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake (ipMem p.R p.MB)
          state.ifaceState.stack.ip = ok wake →
        t < wake → PutOff state.ifaceState.stack.ip t f.nextHop ∨ PutOffUnnamed state.ifaceState.stack.ip :=
  have ⟨_, _, _, _, _, st, at_⟩ := reached.ipRel.1
  ⟨st, at_.control reached.covered, fun _ _ _ _ first run later => wake_put_off (first ▸ at_.inv.owed) run later⟩

/-- Every packet IP left alone is one the text lets it leave, at a state that public calls reach. -/
theorem PublicReached.ip_left {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) :
    LeftOnly (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
      (IpBusy m.base.ipCfg (ipEvolvedStart m.base.ipCfg [] [] [] publicInitialSix fun _ => True))
      m.ipLog m.ipEvents := by
  intro before b after same
  obtain ⟨done, later, log, kept, control, busy⟩ := reached.ipRel.1.left_only reached.covered before b after same
  exact ⟨done, later, log, kept, control, busy.any_start⟩

/-- **The record of IP is explained after any public calls.** The record is the one
`public_net_trace_correspondence` gives. -/
theorem public_calls_controlled (p : PublicProfile) {initial final : p.State}
    (start : PublicNetStart p initial) (calls : PublicTrace p initial final) :
    ∃ initialModel finalModel events,
      p.InitialModel start initialModel ∧ PublicReplay p calls initialModel finalModel events ∧
      PublicReached p final finalModel ∧
      ∃ st, ControlRun finalModel.base.ipCfg
        (ipEvolvedStart finalModel.base.ipCfg [] [] [] publicInitialSix finalModel.base.ipStart)
        finalModel.ipLog st := by
  obtain ⟨initialModel, finalModel, events, _, _, made, -, replay, reached, -⟩ :=
    public_net_trace_correspondence p start calls
  exact ⟨initialModel, finalModel, events, made, replay, reached,
    reached.controlled.imp fun _ => (·.1.control)⟩

end StackGlue.Poll
