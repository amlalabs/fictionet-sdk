import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollReturnsLinkCounted
import StackProofs.Top.Glue.PollReturnsLowerStep

/-! # The drain of Link and IP returns in the egress loop

Each frame written leaves less to write, so the drain ends: the device has no room, or nothing is
left. Then the state is ready for a turn of the transports. -/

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
theorem PublicReached.ip_reached {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    IpReached s.ifaceState.stack.ip s.ifaceState.stack.last_now := by
  have of {ip : StackDriven.IpState p.ip} {now : U64} {c₀ e4₀ g4 g6 six₀ ctor l h}
      (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h)
          (clock : ip.host.now.val ≤ callTime now) : IpReached ip now :=
    let ⟨_, _, _, _, _, _, at_⟩ := rel
    ⟨⟨_, _, _, at_.routedAt⟩, clock.trans_eq (callNow_val now).symm⟩
  rcases reached.lower.lower with staged | aligned
  exacts [of staged.ip staged.clock, of aligned.ip aligned.clock]

/-- What every call of Link and IP needs. -/
theorem InEgress.ready {s : p.State} (live : InEgress b Holds tick s) :
    LinkLayerTop.LinkCalled .DEFAULT False s.ifaceState.stack.link ∧
      IpReached s.ifaceState.stack.ip s.ifaceState.stack.last_now :=
  let ⟨_, stands⟩ := live; ⟨stands.reached.lower.called, stands.reached.ip_reached⟩

/-- One step of Link and IP. -/
theorem AtLower.lower_step (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant) {s : p.State}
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

theorem EgressStands.tick_small {s : p.State} {m : PublicModel p} (stands : EgressStands b Holds tick s m) :
    s.ifaceState.stack.last_now.val < U64.max := by
  have := stands.reached.lower.maxTime
  have most : facade.MAX_INSTANT_MS.val < U64.max := by simp only [StackTime.max_instant_ms_eq]; scalar_tac
  scalar_tac

/-- What the drain of Link and IP needs of the states between two steps. -/
theorem AtLower.steps (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant) (i : p.Iface) (set : p.Sockets) :
    EveryLowerStep p.driver now fun stack dev => AtLower b Holds tick ⟨{ i with stack }, dev, set⟩ where
  called live := live.1.ready.1
  reached live := live.1.ready.2
  ready := fun ⟨⟨_, stands⟩, _⟩ => stands.reached.lower.ready
  small := fun ⟨⟨_, stands⟩, _⟩ => stands.tick_small
  keeps step live := by
    obtain ⟨_, _, _, again, after⟩ := live.lower_step sends now
    cases Library.ok_inj (again.symm.trans step)
    exact after

/-- All of them, until the device is full or nothing is left. -/
theorem AtLower.drain (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant) (before : Bool)
    {s : p.State} (live : AtLower b Holds tick s) : ∃ stack dev continues changed,
      LowerDrain p.driver now s.ifaceState.stack s.dev before stack dev continues changed ∧
      AtLower b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ ∧
      (continues = true → ∀ set m, PublicReached p ⟨{ s.ifaceState with stack }, dev, set⟩ m →
        PublicTurnReady p ⟨{ s.ifaceState with stack }, dev, set⟩ m) := by
  obtain ⟨stack, dev, continues, changed, run, kept⟩ := lower_drain_of_step_progress p.driver now
    (live := fun stack dev => AtLower b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩)
    (fun _ _ live => live.1.ready)
    (fun _ _ live => live.lower_step sends now) before (s := s.ifaceState.stack) (dev := s.dev) live
  refine ⟨stack, dev, continues, changed, run, kept, ?_⟩
  rintro rfl set m reached
  obtain ⟨⟨_, stands⟩, settled⟩ := live
  exact public_poll_step_laws p |>.drain_ready run stands.reached settled reached

#print axioms AtLower.drain

end StackGlue.Poll
