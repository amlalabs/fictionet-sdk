import StackProofs.Top.Glue.PollEntryPrefix
import StackProofs.Top.Glue.PollCachedGuardsCore
import StackProofs.Effect.Stack.ConfigGen

/-! Entry facts carried across clock changes and IPv4 bootstrap refreshes.
The layer invariant may depend on all four joined layers. The socket
scheduler also reads the cached TCP deadline and the UDP table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P D A
local notation "Layers" => Joined R MB TM UM B G C O U P D A

/-- The deadline must justify any legal poll before it expires. Once
expired, the scheduler runs TCP. -/
structure PrefixLive
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P D A)
    (layers : Layers → Prop) (s : iface.InterfaceOf R MB) (ss : Socks)
    (control : Control) (joined : Layers) : Prop where
  related : Related s ss control joined
  invariant : layers joined
  cache : ∀ tick : U64, s.stack.last_now.val ≤ tick.val → tick ≤ facade.MAX_INSTANT_MS →
    TcpDueCacheOk tcp ss.tcp tick
  udpCount : ∃ n, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
    ss.udp.udp.rows = ok n
  udpNoNamed : UdpNoNamedEmpty udp ss.udp

namespace PrefixLive

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {layers : Joined R MB TM UM B G C O U P D A → Prop}

local notation "Live" => PrefixLive tcp udp layers

/-- Moving the clock forward restricts the range of future deadlines. -/
theorem advance {s s' : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (live : Live s ss control joined)
    (mono : s.stack.last_now.val ≤ s'.stack.last_now.val)
    (related : Related s' ss control joined) :
    Live s' ss control joined :=
  ⟨related, live.invariant, fun t later => live.cache t (mono.trans later),
    live.udpCount, live.udpNoNamed⟩

theorem clear_changed {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (live : Live s ss control joined) :
    Live { s with changed := false } ss control joined :=
  live.advance (Nat.le_refl _) live.related

/-- The socket generation is outside the joined layer state and the
scheduler facts. -/
theorem generation {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (live : Live s ss control joined) (g : U64) :
    Live s { ss with config_gen := g } control joined :=
  ⟨live.related, live.invariant, live.cache, live.udpCount, live.udpNoNamed⟩

/-- The TCP table's clock is outside the joined layer state and the
scheduler facts. -/
theorem clocked {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control} {joined : Layers}
    (live : Live s ss control joined) (now : U64) :
    Live s (clockedSockets ss now) control joined :=
  ⟨live.related, live.invariant, live.cache, live.udpCount, live.udpNoNamed⟩

/-- Only a native slow synchronization can change the layers. The final
refresh updates the auxiliary flag and returns exactly the bit it set. -/
theorem prepare_bootstrap {Q X : Type} {api : Api Layers Q X} {initial : Layers}
    {s : iface.InterfaceOf R MB} {ss after : Socks} {active : Bool}
    {control : Control} {joined : Layers}
    (prior : PollReach tcp udp api initial joined)
    (live : Live s ss control joined)
    (sync : ∀ next, iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next →
      PollReach tcp udp api initial (joinedView s next control) ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧
      next.udp.udp.too_big = ss.udp.udp.too_big ∧
      Live s next control (joinedView s next control))
    (run : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, after)) :
    PollReach tcp udp api initial (joinedView s after control) ∧
    after.tcp.host.too_big = ss.tcp.host.too_big ∧
    after.udp.udp.too_big = ss.udp.udp.too_big ∧
    Live s after control (joinedView s after control) ∧
    facade.has_aux_flag after.config_gen = ok active := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at run
  simp only [StackEffect.config_gen_eq] at run
  rw [Std.bind_ok] at run
  obtain ⟨need, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨middle, performed, run⟩ := Library.bind_ok_inv run
  have kept : PollReach tcp udp api initial (joinedView s middle control) ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      Live s middle control (joinedView s middle control) := by
    cases need with
    | true => exact sync middle performed
    | false =>
      cases Library.ok_inj performed
      have same := live.related
      unfold Related at same
      subst joined
      exact ⟨prior, rfl, rfl, live⟩
  obtain ⟨reached, t, u, live'⟩ := kept
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at run
  obtain ⟨bit, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨g, set, flag⟩ := has_aux_flag_aux_gen_set middle.config_gen bit
  rw [set, Std.bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨reached, t, u, live'.generation g, flag⟩

/-- The concrete entry invariant supplies the time, flag and bootstrap
steps of the generic prefix proof. -/
theorem bridge {Q X : Type} {api : Api Layers Q X} {initial : Layers}
    (steps : PrefixSteps tcp udp api initial (PrefixLive tcp udp layers)) :
    PrefixConfigBridge tcp udp api initial (PrefixLive tcp udp layers) where
  toPrefixSteps := steps
  liveAdvanceTime _ s' _ _ _ _ live _ mono rel := (live.advance mono rel).clocked s'.stack.last_now
  liveClearChanged _ _ _ _ _ live := live.clear_changed
  prepareBootstrap s ss after active control joined prior related live run := by
    have sync := fun next performed =>
      steps.syncSocketsSlow s ss next control joined prior related live performed
    obtain ⟨reached, t, u, kept, _⟩ := prepare_bootstrap prior live
      (fun next performed => by
        obtain ⟨reach, ht, hu, _, _, _, kept'⟩ := sync next performed
        exact ⟨reach, ht, hu, kept'⟩) run
    exact ⟨reached, t, u, kept⟩

#print axioms bridge
#print axioms advance
#print axioms clear_changed
#print axioms generation
#print axioms prepare_bootstrap

end PrefixLive

end StackGlue.Poll
