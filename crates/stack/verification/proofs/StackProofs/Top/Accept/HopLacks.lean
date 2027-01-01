import LinkLayer.Top.AssignedAsks
import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.RecordHop
import StackProofs.Top.Glue.QuietAt

/-! # A hop with no link address where the poll had nothing more to send had none when the sending began

`HopLacks`: Link has no link address for the hop, and the host has an IPv6 address. That one is assigned at Link
(`AssignedStand.carried`), so Link can ask from it, and then each neighbor it knew has its place (`QuietAt.places`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop LinkLayerForm LinkLayerState LinkLayerTop StackGlue.Poll StackAcceptJoin
open FictionetSpec.Ip (natBytes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- Link has no link address for the neighbor `a`, and the host has an IPv6 address to send to it from. -/
def HopLacks {im : IpMemory} (stack : stackOn! lm im) (a : _root_.Link.Nd.Ip6) : Prop :=
  ∃ view source hop, IpReads (ipMem im) stack.ip view ∧ view.holds6 source = true ∧ bytes16 hop = a.toList ∧
    Unresolved6 stack.link hop

variable {p : PublicProfile} {s : Settings} {n : Nat} {before begun mid after : p.State}
  {call : PublicCall p before after} {m mb mm next : PublicModel p}
  {seen received quiet rest : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- A poll asks Link for no address, and takes none back. -/
private theorem CallRan.spares (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (x : _root_.Link.Nd.Ip6) :
    ∀ e ∈ PublicObservation.linkSteps seen, Spares x e := by
  have follows := c.ordered.valid.follows
  intro e here asked is
  cases e with
  | normal own => exact nomatch (request6_of_normal c.there follows here ⟨own, rfl⟩).symm.trans is
  | directRequest6 =>
    obtain ⟨⟨_, set⟩, -⟩ := address_event_given c.there follows c.saw here trivial
    rw [c.ran.shown.said, set] at sending
    cases sending
  | _ => cases is

/-- **Such a hop had no link address** when the sending began. -/
theorem CallRan.unresolved_begun (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (sending : sends step.call = true) (at_ : QuietAt m next seen begun mid after mb mm received quiet rest)
    (ethernet : m.base.medium = .Ethernet) {a : _root_.Link.Nd.Ip6} (lacks : HopLacks mid.ifaceState.stack a) :
    ∃ hop, bytes16 hop = a.toList ∧ ¬ Resolved6 begun.ifaceState.stack.link hop := by
  obtain ⟨_, source, hop, reads, holds, is, lacks⟩ := lacks
  refine ⟨hop, is, fun known => (at_.places.known hop known).elim lacks.2 ?_⟩
  have reached := at_.reached
  have follows := at_.received.trans at_.quiet
  obtain ⟨_, -, runs, recorded⟩ := reached.record_hop6 reads
  have marked := marked_of_own6 reached runs ((recorded source).1.trans holds)
  rw [follows.base, follows.ipLog] at runs
  obtain ⟨own, given, -, assigned⟩ := (c.stood.assigned ethernet).carried c.stood.with_.reached reached follows ethernet
    (List.append_nil _).symm runs marked fun e here => c.spares sending _ e (by
      rw [at_.parts, ← List.append_assoc, PublicObservation.linkSteps_append]
      exact List.mem_append_left _ here)
  obtain ⟨_, -, held⟩ := reached.link_log_held
  have related : LinkRelated mm.base _ := ⟨_, _, mm.base.linkRel ▸ held⟩
  have noAny : ∀ e ∈ mm.linkLog, SetsNoAnycast e := fun e here => by
    rw [follows.linkLog] at here
    rcases List.mem_append.mp here with old | added
    · exact c.stood.link.noAnycast e old
    · exact sets_no_anycast_of_shown c.low e (by
        rw [at_.parts, ← List.append_assoc, PublicObservation.linkSteps_append]
        exact List.mem_append_left _ added)
  have asks := (related.ethernet (follows.base ▸ ethernet)).assigned_asks (own := own)
  simp only [givenOwn, LinkLayerTop.limited_nd] at asks
  exact asks given assigned
    (own_unicast_of_reached reached (follows.base ▸ ethernet) noAny _ given (by simp [assigned]))

end StackAccept
