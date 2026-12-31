import StackProofs.Top.Accept.CountsFrom
import StackProofs.Top.Accept.GivenHeld
import StackProofs.Top.Accept.MessagesAt
import StackProofs.Top.Accept.FramesTell
import StackProofs.Top.Accept.MessagesBrought
import StackProofs.Top.Accept.RoutesInForce

/-! # A poll on bare IP begins with nothing to answer

`Rested`: what stands before a call when the last poll left nothing to do and no fragment ever came. Then the first
steps of `poll` and `poll_egress`, up to the sync of the sockets, leave nothing to answer (`Rested.begun`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open IpLayerQueue (Owes)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {g : Program} {most : Nat} {start : p.State} {m : PublicModel p}

structure Rested (g : Program) (most : Nat) (state : p.State) (m : PublicModel p) : Prop where
  reached : PublicReached p state m
  bare : m.base.medium = .Ip
  ring : ∀ q, m.base.ipStart q → 4 ≤ q.ring
  applied : state.ifaceState.changed = false
  given : GivenHeld state.ifaceState.cx g
  came : ∀ frame, .below frame ∈ m.linkEvents → frame.bytes.val ∈ g.got.map (·.2)
  frames : FramesTell (g.got.map (·.2)) state.ifaceState.stack.ip
  whole : ∀ f ∈ g.got, word f.2 6 % 16384 = 0
  limit : most ≤ state.ifaceState.stack.link.receive_limit.val
  ports : ∀ port, NoSocket g port → PortFree p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp.rows port
  silent : state.ifaceState.stack.link.owed_up_len = 0#usize
  owes : Owes (StackEffect.Tx.ipMem p.ip) state.ifaceState.stack.ip.host.icmp []
  quiet : state.ifaceState.stack.ip.host.reports.len = 0#usize

/-- After the clock of the interface moved, IP routes by what the program gave, at that time. -/
private theorem Rested.answering (rest : Rested g most start m) {timestamp eff : time.Instant} {timed : p.Iface}
    {next : PublicModel p} (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed))
    (lower : PublicLowerReached p timed next) :
    timed.stack.link.owed_up_len = 0#usize ∧ Answering g eff.micros.val (heldBy start.ifaceState.cx.addressing false) most
      (g.got.map (·.2)) [] timed.stack start.sockets := by
  obtain ⟨-, -, ip⟩ := advance_time_fields advance
  have link : timed.stack.link = start.ifaceState.stack.link := by cases maintenanceClock_iff.mp ⟨eff, advance⟩ <;> rfl
  have whole : ∀ b ∈ g.got.map (·.2), word b 6 % 16384 = 0 := List.forall_mem_map.mpr rest.whole
  obtain ⟨errors, -⟩ := rest.frames whole
  have before := rest.reached.lower
  obtain ⟨addresses, rows, gateway⟩ := before.routes_in_force rest.applied
  rw [routingOf, rest.given.routes] at rows gateway
  have clock := StackAcceptJoin.last_now_eq_msOf lower.maxTime lower.timeRead
  rw [(advance_time_keeps_ready advance rest.reached.lower.ready).2.2] at clock
  have low : timed.stack.last_now.val ≤ 9223372036854775 := by
    have most : timed.stack.last_now.val ≤ facade.MAX_INSTANT_MS.val := lower.maxTime
    rwa [max_instant_ms_val] at most
  have big : 9223372036854775 < U64.max - 1 := by simp [U64.max, U64.numBits]
  refine ⟨link ▸ rest.silent, by rw [link]; exact rest.limit, ?_, by rw [ip]; exact congrArg netsOf addresses,
    by rw [ip]; exact rest.owes, by rw [ip]; exact rest.quiet, by rw [ip]; exact errors, rest.ports⟩
  rw [ip]
  exact
    { few := by rw [← rest.given.routes]; exact (List.length_take_le' ..).trans_eq (Array.length_eq _)
      sizes := fun e member => Nat.not_lt.mp fun long => before.held.context.valid e (addresses ▸ member) (.inl long)
      soon := by omega
      now := by unfold msOf at clock; omega
      rows := ⟨_, rows, gateway⟩
      redirect := fun r is => by
        obtain ⟨_, member, to_⟩ := PublicReached.redirect_came rest.reached rest.bare rest.came whole is
        obtain ⟨f, inside, rfl⟩ := List.mem_map.mp member
        exact ⟨f, inside, to_⟩ }

/-- The first steps of a poll that sends: the clock, the settings and the sync of the sockets. -/
theorem Rested.begun (rest : Rested g most start m) {timestamp eff : time.Instant} {timed cfg : p.Iface} {synced : p.Sockets}
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed))
    (routes : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg)
    (sync : FirstSocketSync p.tcp p.udp cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)
        synced) :
    ∃ next, AnsweringAt g eff.micros.val (heldBy start.ifaceState.cx.addressing false) most (g.got.map (·.2)) []
      ⟨cfg, start.dev, synced⟩ next := by
  have laws := public_poll_step_laws p
  obtain ⟨_, mid, _, _, seen, -, -⟩ := public_poll_clock_ran laws advance routes rest.reached
  rw [(advance_time_fields advance).2.1, rest.applied] at routes
  cases Library.ok_inj routes
  have there := seen.there
  obtain ⟨silent, answering⟩ := rest.answering advance there.lower
  have first {set : p.Sockets} {n} (ran : PublicQuiet p ((start.withIface timed).withSockets (clockedSockets start.sockets timed.stack.last_now timed.clockMicros)) ⟨timed, start.dev, set⟩ mid n (PublicSynced p ⟨timed, start.dev, set⟩))
      (rows : UdpTableAged p.udp (clockedSockets start.sockets timed.stack.last_now timed.clockMicros).udp set.udp) :
      ∃ next, AnsweringAt g eff.micros.val (heldBy start.ifaceState.cx.addressing false) most (g.got.map (·.2)) []
        ⟨timed, start.dev, set⟩ next := by
    obtain ⟨_, next, _, _, saw, synced, _⟩ := ran
    have base := saw.follows.base.trans seen.follows.base
    exact ⟨next, saw.there, synced, base ▸ rest.bare, base ▸ rest.ring, fun frame there => rest.came frame <|
        ((seen.follows.came seen.frames ((saw.follows.came saw.frames there).resolve_right fun ⟨_, new, _⟩ => by
          rw [saw.device.1] at new; cases new)).resolve_right fun ⟨_, new, _⟩ => by rw [seen.device.1] at new; cases new),
      { answering with ports := fun port none_ => (answering.ports port none_).aged p.storage.udpLayer.rows rows.rows }, silent⟩
  cases sync with
  | matched same => exact first (.still there (there.synced_of_settled (.inr same))) (.refl _)
  | regular _ _ ran => exact first (public_slow_sync_ran laws ran there) (udpSyncSlow_aged p.storage.udpLayer ran)
  | bootstrap _ _ test ran =>
    refine first (public_sync_ran laws test ran there) ?_
    split at ran
    · exact udpSyncSlow_aged p.storage.udpLayer ran
    · cases Library.ok_inj ran; exact .refl _

#print axioms Rested.begun

end StackAccept
