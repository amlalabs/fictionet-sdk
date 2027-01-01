import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEntryConfig
import StackProofs.Lemmas.IpToldRecorded
import StackProofs.Top.Driven.Seams
import LayerJoin.ReachRecorded

/-! Record a native acquisition setting as one input to IP. The IP form
emits no answer for this input. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack IpLayerHost IpLayerSend Machines.Calls
open FictionetSpec.Ip.Host RfcFormIpReading
open StackDriven (ToIp IpUp IpReq Unreachable LinkReq Refusal)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

inductive IpControlCall where
  | host (request : IpCall)
  | acquiring (enabled : Bool)

abbrev IpControlEv := StackDriven.IpEv IpControlCall IpAnswer

/-- An acquisition command comes from the interface. All other inputs
and outputs retain the IP layer's reading. -/
noncomputable def ipControlReading :
    Machines.Reading Whole.Below Whole.Up Whole.FromTransport Whole.Down
      (Took ToIp Refusal) (Told IpUp IpAnswer Refusal)
      (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) IpControlCall)
      (Item LinkReq fictionet_interface_packets.Taken) where
  below := ipReading.below
  above done
    | .unit r bytes => ipReading.above done (.unit r bytes)
    | .request r => ipReading.above done (.request r)
    | .refusal why => ipReading.above done (.refusal why)
    | .call (.host q) => ipReading.above done (.call q)
    | .call (.acquiring b) => .setAcquiring4 b
  up := ipReading.up
  down := ipReading.down
  released := ipReading.released
  deferred := ipReading.deferred
  failed := ipReading.failed
  waiting := ipReading.waiting

def ipHostEvent : IpLayerTop.IpEv → IpControlEv :=
  Ev.lift id id id id .host id

private theorem host_outputs (calls : List IpLayerTop.IpEv) :
    ups (calls.map ipHostEvent) = ups calls ∧ downs (calls.map ipHostEvent) = downs calls := by
  induction calls with
  | nil => exact ⟨rfl, rfl⟩
  | cons e calls ih =>
    rw [List.map_cons, ups_cons, downs_cons, ups_cons, downs_cons, ih.1, ih.2]
    cases e
    case up item => cases item <;> exact ⟨rfl, rfl⟩
    case down item => cases item <;> exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩

private theorem host_inputs (before calls : List IpLayerTop.IpEv) :
    tookBelow ipControlReading (before.map ipHostEvent) (calls.map ipHostEvent) =
      tookBelow ipReading before calls ∧
    tookAbove ipControlReading (before.map ipHostEvent) (calls.map ipHostEvent) =
      tookAbove ipReading before calls := by
  induction calls generalizing before with
  | nil => exact ⟨rfl, rfl⟩
  | cons e calls ih =>
    have rest := ih (before ++ [e])
    rw [List.map_append, List.map_singleton] at rest
    rw [List.map_cons]
    simp only [tookBelow, tookAbove, rest.1, rest.2]
    cases e
    case above item => cases item <;> exact ⟨rfl, rfl⟩
    all_goals exact ⟨rfl, rfl⟩

/-- Existing IP histories embed with the very same RFC log. -/
theorem ip_control_of_kept
    {hosts : Whole.Hosts} {log : List Whole.Ev} {calls : List IpLayerTop.IpEv}
    (kept : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipReading log calls) :
    Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log (calls.map ipHostEvent) where
  allowed := kept.allowed
  below := kept.below.trans (host_inputs [] calls).1.symm
  above := kept.above.trans (host_inputs [] calls).2.symm
  up := by rw [(host_outputs calls).1]; exact kept.up
  down := by rw [(host_outputs calls).2]; exact kept.down

/-- The transport projection removes control inputs and the existing
IP lessons. The full IP history retains the acquisition setting. -/
def ipControlOnly : IpControlCall → Bool
  | .host q => StackIpTold.ipLessonCall q
  | .acquiring _ => true

theorem ip_acquisition_projection (calls : List IpControlEv) (b : Bool) :
    unlesson ipControlOnly StackIpTold.ipLessonAnswer (calls ++ [.above (.call (.acquiring b))]) =
      unlesson ipControlOnly StackIpTold.ipLessonAnswer calls := by
  rw [unlesson_append]
  exact List.append_nil _

/-- Advance the actual IP state and its host log together. The only new
boundary item is the command, including on reset and on bare IP. -/
theorem set_acquiring4_kept
    {im : IpMemory} {s after : stackOn! lm im} {active : Bool}
    {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {v6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {hosts : Whole.Hosts} {log : List Whole.Ev} {q : Whole.State} {calls : List IpControlEv}
    (run : IpLayerRuns.Runs hosts ipChoices log q)
    (inv : IpInv (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q)
    (kept : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log calls)
    (set : Stack.set_acquiring4 lm.mem im.mem s active = ok after) :
    let enabled := match s.link.medium with | .Ethernet => active | .Ip => false
    let log' := log ++ [.setAcquiring4 enabled]
    ∃ q', IpLayerRuns.Runs hosts ipChoices log' q' ∧
      SetAcquiring4Post (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q enabled after.ip q' ∧
      Kept (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading log'
        (calls ++ [.above (.call (.acquiring enabled))]) := by
  intro enabled log'
  obtain ⟨q', run', post⟩ := set_acquiring4_form run inv set
  refine ⟨q', run', post, ⟨⟨q', run'⟩, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [log']
    rw [List.flatMap_append, kept.below, tookBelow_append, List.nil_append]
    rfl
  · dsimp only [log']
    rw [List.flatMap_append, kept.above, tookAbove_append, List.nil_append]
    rfl
  · rw [ups_append]
    change List.Forall₂ _ (ups calls ++ []) (log'.flatMap (Whole.wholeAnyIds4 hosts ipChoices).up)
    rw [List.append_nil, List.flatMap_append]
    change List.Forall₂ _ _ ((Whole.wholeAnyIds4 hosts ipChoices).madeUp log ++ [])
    rw [List.append_nil]
    exact kept.up
  · rw [downs_append]
    change List.Forall₂ _ (downs calls ++ []) (log'.flatMap (Whole.wholeAnyIds4 hosts ipChoices).down)
    rw [List.append_nil, List.flatMap_append]
    change List.Forall₂ _ _ ((Whole.wholeAnyIds4 hosts ipChoices).madeDown log ++ [])
    rw [List.append_nil]
    exact kept.down

section Joined

variable {E₁ B₁ U₁ W₁ D₁ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {Q₁ A₁ Q₃ A₃ Q₄ A₄ : Type}
variable {link : Machines.Rfc E₁ B₁ U₁ W₁ D₁}
variable {tcp : Machines.Rfc E₃ B₃ U₃ W₃ D₃} {udp : Machines.Rfc E₄ B₄ U₄ W₄ D₄}
variable {l₁ : List E₁} {l₃ : List E₃} {l₄ : List E₄}
variable {h₁ : List (StackDriven.LinkEv Q₁ A₁)}
variable {h₃ : List (StackDriven.TcpEv Q₃ A₃)} {h₄ : List (StackDriven.UdpEv Q₄ A₄)}
variable {hosts : Whole.Hosts} {log : List Whole.Ev}

private theorem ip_host_came (calls : List IpLayerTop.IpEv) :
    came (calls.map ipHostEvent) = came calls := by
  induction calls with
  | nil => rfl
  | cons e calls ih =>
    rw [List.map_cons, came_cons, came_cons, ih]
    cases e <;> rfl

private theorem ip_host_projection (calls : List IpLayerTop.IpEv) :
    unlesson ipControlOnly StackIpTold.ipLessonAnswer (calls.map ipHostEvent) =
      (unlesson StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer calls).map ipHostEvent := by
  induction calls with
  | nil => rfl
  | cons e calls ih =>
    have same : lessonEv ipControlOnly StackIpTold.ipLessonAnswer (ipHostEvent e) =
        lessonEv StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer e := by
      cases e
      case above w => cases w <;> rfl
      case up t => cases t <;> rfl
      all_goals rfl
    rw [List.map_cons, unlesson_cons, unlesson_cons, same, ih, List.map_append]
    split <;> rfl

private theorem ip_host_aboves (calls : List IpLayerTop.IpEv) :
    aboves (calls.map ipHostEvent) =
      (aboves calls).map (Asked.lift id id IpControlCall.host) := by
  induction calls with
  | nil => rfl
  | cons e calls ih =>
    rw [List.map_cons, aboves_cons, aboves_cons, ih, List.map_append]
    cases e <;> rfl

/-- The existing IP joins supply initial histories for the control reading.
The change of call type preserves every record passed to another layer. -/
theorem ip_control_of_joined
    {calls : List IpLayerTop.IpEv} {read₁ read₃ read₄ routed n₃ n₄ merged}
    (lower : Machines.Calls.Joined link read₁ (Whole.wholeAnyIds4 hosts ipChoices) ipReading
      l₁ h₁ log calls)
    (upper : JoinedPairRecorded StackIpTold.ipLessonCall StackIpTold.ipLessonAnswer
      (Whole.wholeAnyIds4 hosts ipChoices) ipReading tcp read₃ udp read₄ routed n₃ n₄
      log calls l₃ h₃ l₄ h₄ merged) :
    Machines.Calls.Joined link read₁ (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading
      l₁ h₁ log (calls.map ipHostEvent) ∧
    JoinedPairRecorded ipControlOnly StackIpTold.ipLessonAnswer
      (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading tcp read₃ udp read₄ routed n₃ n₄
      log (calls.map ipHostEvent) l₃ h₃ l₄ h₄ merged := by
  have kept := ip_control_of_kept lower.upper
  refine ⟨⟨lower.lower, kept, ⟨?_, ?_⟩⟩,
    ⟨kept, upper.first, upper.second, ⟨?_, ?_⟩, upper.merge⟩⟩
  · rw [ip_host_came, lower.linked.up]
  · rw [(host_outputs calls).2, lower.linked.down]
  · rw [ip_host_projection, (host_outputs _).1, upper.linked.up]
  · rw [ip_host_projection, ip_host_aboves, upper.linked.down, List.map_map]
    congr 1
    funext item
    cases item <;> rfl

/-- A native setting preserves both joins, with unchanged Link, TCP and
UDP logs and the same merged transport history. -/
theorem set_acquiring4_joined
    {im : IpMemory} {s after : stackOn! lm im} {active : Bool}
    {cfg : fictionet_layer_ip.Config} {v4 : List fictionet_layer_ip.Cidr4}
    {v6 : IpLayerHost.Addresses6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {calls : List IpControlEv} {read₁ read₃ read₄ routed n₃ n₄ merged}
    (run : IpLayerRuns.Runs hosts ipChoices log q)
    (inv : IpInv (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q)
    (lower : Machines.Calls.Joined link read₁ (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading
      l₁ h₁ log calls)
    (upper : JoinedPairRecorded ipControlOnly StackIpTold.ipLessonAnswer
      (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading tcp read₃ udp read₄ routed n₃ n₄
      log calls l₃ h₃ l₄ h₄ merged)
    (set : Stack.set_acquiring4 lm.mem im.mem s active = ok after) :
    let enabled := match s.link.medium with | .Ethernet => active | .Ip => false
    let log' := log ++ [.setAcquiring4 enabled]
    let calls' := calls ++ [.above (.call (.acquiring enabled))]
    ∃ q', IpLayerRuns.Runs hosts ipChoices log' q' ∧
      SetAcquiring4Post (StackEffect.stackMem im) cfg v4 v6 g4 g6 s.ip q enabled after.ip q' ∧
      Machines.Calls.Joined link read₁ (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading
        l₁ h₁ log' calls' ∧
      JoinedPairRecorded ipControlOnly StackIpTold.ipLessonAnswer
        (Whole.wholeAnyIds4 hosts ipChoices) ipControlReading tcp read₃ udp read₄ routed n₃ n₄
        log' calls' l₃ h₃ l₄ h₄ merged := by
  intro enabled log' calls'
  obtain ⟨q', run', post, kept⟩ := set_acquiring4_kept run inv lower.upper set
  refine ⟨q', run', post, ⟨lower.lower, kept, ?_⟩,
    ⟨kept, upper.first, upper.second, ?_, upper.merge⟩⟩
  · exact ⟨by simpa [calls'] using lower.linked.up, by simpa [calls'] using lower.linked.down⟩
  · dsimp only [calls']
    rw [ip_acquisition_projection]
    exact upper.linked

end Joined

#print axioms ip_control_of_kept
#print axioms ip_acquisition_projection
#print axioms set_acquiring4_kept
#print axioms ip_control_of_joined
#print axioms set_acquiring4_joined

end StackGlue.Poll
