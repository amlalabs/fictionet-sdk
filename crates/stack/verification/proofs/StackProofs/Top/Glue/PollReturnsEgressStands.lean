import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollRankLowerReady
import StackProofs.Top.Glue.PollReturnsLinkCounted
import StackProofs.Top.Glue.PollReturnsLowerStep

/-! # The states of the egress loop, and a step of Link and IP from one of them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- A state of the egress loop between two rounds, at the clock of the stack. -/
structure EgressStands (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) (m : PublicModel p) :
    Prop where
  base : m.base = b
  reached : PublicReached p s m
  synced : PublicSynced p s m
  holds : Holds s.dev
  clock : s.ifaceState.stack.last_now = tick

def InEgress (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) : Prop :=
  ∃ m, EgressStands b Holds tick s m

/-- The same, with Link and IP at the clock of the stack. -/
def AtTurn (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) : Prop :=
  ∃ m, EgressStands b Holds tick s m ∧ PublicTurnReady p s m

/-- What IP owes the host itself is settled, so Link and IP may send. -/
def AtLower (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) : Prop :=
  InEgress b Holds tick s ∧ InsideSettled s.ifaceState.stack

theorem AtTurn.below {s : p.State} (at_ : AtTurn b Holds tick s) : AtLower b Holds tick s :=
  let ⟨m, stands, ready⟩ := at_; ⟨⟨m, stands⟩, ready.settled⟩

theorem AtTurn.between {s : p.State} (at_ : AtTurn b Holds tick s) : InEgress b Holds tick s :=
  let ⟨m, stands, _⟩ := at_; ⟨m, stands⟩

/-- At every reached state IP and the rules agree. -/
theorem PublicLowerReached.ip_reached {s : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p s m) :
    IpReached s.stack.ip s.stack.last_now := by
  have of {ip : StackDriven.IpState p.ip} {now : U64} {c₀ e4₀ g4 g6 six₀ ctor l h}
      (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
          (clock : ip.host.now.val ≤ callTime now) : IpReached ip now :=
    let ⟨_, _, _, _, _, _, at_⟩ := rel
    ⟨⟨_, _, _, at_.routedAt⟩, clock.trans_eq (callNow_val now).symm⟩
  rcases reached.lower with staged | aligned
  exacts [of staged.ip staged.clock, of aligned.ip aligned.clock]

/-- There the clock has not run out. -/
theorem PublicLowerReached.time_small {s : p.Iface} {m : PublicModel p} (reached : PublicLowerReached p s m) :
    s.stack.last_now.val < U64.max := by
  have := reached.maxTime
  have most : U64.max / 1000 < U64.max := by rw [U64.max_eq]; scalar_tac
  scalar_tac

/-- What every call of Link and IP needs. -/
theorem InEgress.ready {s : p.State} (live : InEgress b Holds tick s) :
    LinkLayerTop.LinkCalled .DEFAULT False s.ifaceState.stack.link ∧
      IpReached s.ifaceState.stack.ip s.ifaceState.stack.last_now :=
  let ⟨_, stands⟩ := live; ⟨stands.reached.lower.called, stands.reached.lower.ip_reached⟩

/-- One step of Link and IP. -/
theorem AtLower.lower_step (sends : DeviceSends p.driver Holds b.frameMost) (now : fictionet_core.Time) {s : p.State}
    (live : AtLower b Holds tick s) : ∃ went stack dev,
      iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.ifaceState.stack now s.dev = ok (went, stack, dev) ∧
      AtLower b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ := by
  obtain ⟨⟨m, base, reached, synced, holds, clock⟩, settled⟩ := live
  obtain ⟨went, stack, dev, run, kept⟩ := reached.lower_step_returns (base ▸ sends) holds now
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := public_poll_step_laws p |>.lowerStep run settled m reached
  refine ⟨went, stack, dev, run, ⟨next, follows.base.trans base, there, ?_, kept,
    (lower_step_keeps_last_now run).trans clock⟩, public_poll_step_laws p |>.lower_settled run reached settled⟩
  unfold PublicSynced at synced ⊢
  rw [follows.base]; exact synced

/-- What Link and IP need for a step. -/
theorem AtLower.stands {s : p.State} : AtLower b Holds tick s → LowerStands s.ifaceState.stack :=
  fun ⟨⟨_, stands⟩, _⟩ =>
    ⟨stands.reached.lower.called, stands.reached.lower.ip_reached, stands.reached.lower.ready, stands.reached.lower.time_small⟩

#print axioms AtLower.lower_step

end StackGlue.Poll
