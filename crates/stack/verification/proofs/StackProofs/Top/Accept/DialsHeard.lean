import StackProofs.Top.Accept.DialsBefore
import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.Outside
import StackProofs.Top.Accept.RunFrames

/-! # A dial heard no more than the frames that came since it

`DialsHeard s g r`: the segments and the ICMP errors on the record of a dial (`Heard`) are no more than the frames that
the program read since the dial, unless a packet of the other end came inside the host. The start has it (`DialsHeard.start`), and
every call keeps it (`DialsHeard.step`): what TCP hears in a call came in frames that the call read (`heard_in_call`), and a new
dial has nothing on the record before its call (`dial_was_or_new`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open TcpTop (Heard)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- No dial heard more than the frames that came since it, while nothing came for it inside the host. That holds of the segments of
a kind `K` alone, too. -/
def DialsHeard (s : Settings) (g : Program) (r : Records) : Prop :=
  ∀ d ∈ g.dials, ∀ {K : Bytes → Prop} [DecidablePred K], Outside s r d K →
    (recordOf r (tcpNameId d.nm)).countP (Heard ·.ev K) + d.got ≤ g.got.length

theorem DialsHeard.start (s : Settings) : DialsHeard s { limit := s.receiveLimit, now := s.started } {} :=
  fun _ dialled {_} _ => (List.not_mem_nil dialled).elim

/-- A frame came. -/
def Passed.isCame : Passed → Bool
  | .came _ => true
  | .went _ => false

theorem arrivals_le_came (events : List LinkEv) :
    (arrivals events).length ≤ (framesPassed events).countP Passed.isCame := by
  induction events with
  | nil => exact Nat.le_refl _
  | cons e rest ih =>
    have more := List.countP_append (p := Passed.isCame) (l₁ := framesPassed [e]) (l₂ := framesPassed rest)
    rw [framesPassed, framesPassed, ← List.filterMap_append] at more
    rw [framesPassed, ← List.singleton_append, more, arrivals_append, List.length_append]
    refine Nat.add_le_add ?_ ih
    cases e <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}

/-- **The connection of an active OPEN hears no more in a call than the frames that the call read**, unless something came for it
inside the host. -/
theorem heard_in_call {K : Bytes → Prop} [DecidablePred K] {g : Program} {step : Step} {items : List UdpItem}
    (reached : PublicReached p before m)
    (ordered : call.Ordered m next seen entries calls) (there : PublicReached p after next)
    (limit : g.limit = before.ifaceState.stack.link.receive_limit) (ran : RunStepOf call step) {nm t : Nat}
    {ends : Option (Lookup.Pair AddressesRoutes.Address)} {pair : Lookup.Pair AddressesRoutes.Address} {b : Bool}
    {route : Option (List Nat)}
    (opened : .conn nm ⟨ends, some (.active pair.localSocket.port pair.remoteSocket),
      .entry (.user t (.openActive (some pair.localSocket.address) b route))⟩ ∈ toHostLog (project next.tcpLog))
    (outside : ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) pair K) :
    (recordOf (recordsSeen seen items) nm).countP (Heard ·.ev K) ≤ step.read.length := by
  refine (heard_le_frames reached there ordered.valid.follows opened outside).trans ((arrivals_le_came _).trans ?_)
  change (framesPassed (recordsSeen seen items).linkEvents).countP Passed.isCame ≤ _
  rw [run_frames ordered limit ran, List.countP_append]
  have none_ : (step.wrote.map Passed.went).countP Passed.isCame = 0 := by simp [List.countP_eq_zero, Passed.isCame]
  rw [none_, Nat.add_zero]
  exact List.countP_le_length.trans (by simpa using List.length_filter_le ..)

/-- **Every call keeps it.** -/
theorem DialsHeard.step {o : Offsets} {s : Settings} {n : Nat} {g told : Program} {r : Records} {step : Step}
    {items : List UdpItem} (heard : DialsHeard s g r) (records : RecordsOf n m r) (reached : PublicReached p before m)
    (follows : m.Follows seen next) (there : PublicReached p after next)
    (now : ∀ d ∈ told.dials, ∀ {K : Bytes → Prop} [DecidablePred K], Outside s (r.and (recordsSeen seen items)) d K →
      (recordOf (recordsSeen seen items) (tcpNameId d.nm)).countP (Heard ·.ev K) ≤ step.read.length)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step) (tcpNow : Nat) :
    DialsHeard s (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  intro d dialled K _ outside
  have now := now d dialled outside
  rw [recordOf_and, List.countP_append]
  simp only [Program.after, tells.dials.1, List.length_append, List.length_map]
  rcases dial_was_or_new reached there follows records tells dialled with here | ⟨got, -, fresh⟩
  · have := heard d here outside.before
    omega
  · rw [fresh, got, List.countP_nil]
    omega

end StackAccept
