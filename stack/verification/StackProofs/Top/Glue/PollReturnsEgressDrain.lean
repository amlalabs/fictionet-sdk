import StackProofs.Top.Glue.PollPublicPollJoinLaws
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Top.Glue.PollReturnsLowerStep

/-! # The drain of Link and IP returns in the egress loop

Each frame written leaves less to write, so the drain ends: the device has no room, or nothing is
left. Then the state is ready for a turn of the transports. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- A state of the egress loop between two rounds, at the clock of the stack. -/
structure EgressStands (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) (m : PublicModel p) : Prop where
  base : m.base = b
  reached : PublicReached p s m
  synced : PublicSynced p s m
  holds : Holds s.dev
  clock : s.ifaceState.stack.last_now = tick

def InEgress (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) : Prop := ∃ m, EgressStands b Holds tick s m

/-- The same, with Link and IP at the clock of the stack. -/
def AtTurn (b : PublicBase p) (Holds : p.D → Prop) (tick : U64) (s : p.State) : Prop :=
  ∃ m, EgressStands b Holds tick s m ∧ PublicTurnReady p s m

theorem AtTurn.between {s : p.State} (at_ : AtTurn b Holds tick s) : InEgress b Holds tick s :=
  let ⟨m, stands, _⟩ := at_; ⟨m, stands⟩

private theorem link_retrans_pos {cfg : _root_.Link.Calls.Config} {mtu : U32} {medium : fictionet_layer_link.Medium}
    {s : StackDriven.LinkState} {l h} {ahead : Prop} (rel : configuredLinkLogRelForMedium cfg mtu medium ahead s l h) :
    0 < s.nd.retrans_ms.val := by
  unfold configuredLinkLogRelForMedium at rel
  cases medium with
  | Ip => obtain ⟨⟨_, body⟩, -⟩ := rel; exact body.inv.s_retrans_pos
  | Ethernet =>
    dsimp only at rel
    split at rel
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact body.inv.retrans_bounds.1
    · obtain ⟨⟨_, body⟩, -⟩ := rel; exact body.inv.shadow.retrans_bounds.1

private theorem stage_retrans_pos {R MB : Usize} {cfg : _root_.Link.Calls.Config} {mtu : U32}
    {medium : fictionet_layer_link.Medium} {s : StackDriven.LinkState} {t : U64} {l h} {ahead : Prop}
    (stage : (configuredLinkStagedClockLaws R MB cfg mtu medium ahead).Stage s t l h) : 0 < s.nd.retrans_ms.val := by
  cases medium with
  | Ip => exact link_retrans_pos (mtu := mtu) (medium := .Ip) (ahead := ahead) ⟨stage.1.1, stage.2⟩
  | Ethernet =>
    by_cases wide : 1280 ≤ mtu.val
    · rw [configuredLinkStage_ethernet wide] at stage
      obtain ⟨⟨⟨_, body⟩, _⟩, -⟩ := stage
      exact body.at_target.inv.retrans_bounds.1
    · rw [configuredLinkStage_disabledV6 wide] at stage
      obtain ⟨_, body⟩ := stage.1.1.at_target
      exact body.inv.shadow.retrans_bounds.1

private theorem stage_cast {E : Type} {R MB : Usize} {Rel Rel' : StackDriven.LinkState → List E → List PollLinkEv → Prop}
    (same : Rel = Rel') (laws : LinkStagedClockLaws R MB Rel) : (same ▸ laws).Stage = laws.Stage := by
  subst same; rfl

theorem PublicReached.retrans_pos {s : p.State} {m : PublicModel p} (reached : PublicReached p s m) :
    0 < s.ifaceState.stack.link.nd.retrans_ms.val := by
  change 0 < (unlimitedStack s.ifaceState.stack).link.nd.retrans_ms.val
  rcases reached.lower.lower with staged | aligned
  · have stage := staged.link
    unfold PublicBase.linkClock at stage
    rw [stage_cast] at stage
    exact stage_retrans_pos stage
  · have rel := aligned.link
    rw [m.base.linkRel] at rel
    exact link_retrans_pos rel

theorem InEgress.retrans_pos {s : p.State} (live : InEgress b Holds tick s) :
    0 < s.ifaceState.stack.link.nd.retrans_ms.val :=
  let ⟨_, stands⟩ := live; stands.reached.retrans_pos

/-- One step of Link and IP. -/
theorem InEgress.lower_step (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant) {s : p.State}
    (live : InEgress b Holds tick s) : ∃ went stack dev,
      iface.egress.InterfaceOf.lower_step p.driver s.ifaceState.stack now s.dev = ok (went, stack, dev) ∧
      InEgress b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ := by
  obtain ⟨m, base, reached, synced, holds, clock⟩ := live
  obtain ⟨went, stack, dev, run, kept⟩ := reached.lower_step_returns (base ▸ sends) holds now
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := public_poll_step_laws p |>.lowerStep run m reached
  refine ⟨went, stack, dev, run, next, follows.base.trans base, there, ?_, kept, (lower_step_keeps_last_now _ _ run).1.trans clock⟩
  unfold PublicSynced at synced ⊢
  rw [follows.base]; exact synced

/-- The end of the reassemblies past their deadline. -/
theorem InEgress.expire {s : p.State} (live : InEgress b Holds tick s) : ∃ ip,
    fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.R p.MB) s.ifaceState.stack.ip s.ifaceState.stack.last_now = ok ip ∧
      InEgress b Holds tick (s.withIp ip) := by
  obtain ⟨m, base, reached, synced, holds, clock⟩ := live
  obtain ⟨ip, ended⟩ := reached.expire_returns
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := public_poll_step_laws p |>.expire ended m reached
  refine ⟨ip, ended, next, follows.base.trans base, there, ?_, holds, clock⟩
  unfold PublicSynced at synced ⊢
  rw [follows.base]; exact synced

/-- All of them, until the device is full or nothing is left. -/
theorem InEgress.drain (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant) (before : Bool) {s : p.State}
    (live : InEgress b Holds tick s) : ∃ stack dev continues changed,
      LowerDrain p.driver now s.ifaceState.stack s.dev before stack dev continues changed ∧
      InEgress b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩ ∧
      (continues = true → ∀ set m, PublicReached p ⟨{ s.ifaceState with stack }, dev, set⟩ m →
        PublicTurnReady p ⟨{ s.ifaceState with stack }, dev, set⟩ m) := by
  obtain ⟨stack, dev, continues, changed, run, kept⟩ := lower_drain_of_step_progress p.driver now
    (live := fun stack dev => InEgress b Holds tick ⟨{ s.ifaceState with stack }, dev, s.sockets⟩)
    (fun _ _ ⟨_, stands⟩ => stands.reached.retrans_pos)
    (fun _ _ live => live.lower_step sends now) before (s := s.ifaceState.stack) (dev := s.dev) live
  refine ⟨stack, dev, continues, changed, run, kept, ?_⟩
  rintro rfl set m reached
  obtain ⟨_, stands⟩ := live
  exact public_poll_step_laws p |>.drainReady (before := ⟨s.ifaceState, s.dev, set⟩) stands.reached.lower.ready
    stands.reached.lower.maxTime run reached

#print axioms InEgress.drain

end StackGlue.Poll
