import StackProofs.Top.Glue.PollEntryIpSettingEvents
import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import StackProofs.Top.Glue.PollEntryIpReconfigView
import IpLayer.Top.Rfc.Hosts
import IpLayer.Top.Form.EvolvedStep

/-! The evolved IP host's RFC form `ipEvolvedRfc` over IP's events and step rule
(`IpLayer.Top.Form.EvolvedStep`), and the first hop with no static route. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedHostAndRoutes

theorem firstHopWithStatic_nil_iff (cfg : HostConfig) (st : HostPaths) (now : Nat)
    (k : PathKey) (hop : List UInt8) :
    FirstHopWithStatic cfg [] [] st now k hop ↔ FirstHop cfg st k hop := by
  constructor
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 gw _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      rcases matched with ⟨r, hr, _⟩; cases hr
    | static6 gw _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute6] at matched
      rcases matched with ⟨r, hr, _⟩; cases hr
    | byDefault _ remote noEntry _ listed usable legal =>
      exact .byDefault hop remote noEntry listed usable legal
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | byDefault _ remote noEntry listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
      cases k.ipv6 <;>
        simp [LongestPrefixRoute4, LongestPrefixRoute6]

end EvolvedHostAndRoutes

section EvolvedSpec

abbrev IpEvolvedRuns (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (l : List IpEvolvedEv) (st : IpEvolvedState) : Prop :=
  Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True)) (IpEvolvedStep c₀) l st

def EvolvedOnTimeLog (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (log : List IpEvolvedEv) : Prop :=
  ∀ pre e post st t, log = pre ++ e :: post →
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ pre st →
    ipEvolvedTime c₀ e = some t → ¬ st.q.Overdue t

/-- The evolved IP host RFC over `RfcFormIpReading.ipReading`. -/
def ipEvolvedRfc (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) :
    Machines.Rfc IpEvolvedEv Whole.Below Whole.Up Whole.FromTransport Whole.Down :=
  let base := Machines.Rfc.ofSteps
    (ipEvolvedStart c₀ e4₀ g4 g6 six₀ (fun _ => True))
    (IpEvolvedStep c₀)
    (fun st => st.q.owed = [] ∧ st.q.reasm = [] ∧ st.q.held = none)
    (ipEvolvedBelow c₀) (ipEvolvedAbove c₀) (ipEvolvedUp c₀) (ipEvolvedDown c₀) (ipEvolvedTime c₀)
  { base with
    Finished := fun log => base.Finished log ∧ EvolvedOnTimeLog c₀ e4₀ g4 g6 six₀ log
    controlOnly := fun log b => ∀ st, IpEvolvedRuns c₀ e4₀ g4 g6 six₀ log st →
      Whole.controlOnly (st.hostConfig c₀) [] b }

end EvolvedSpec

#print axioms firstHopWithStatic_nil_iff

end StackGlue.Poll
