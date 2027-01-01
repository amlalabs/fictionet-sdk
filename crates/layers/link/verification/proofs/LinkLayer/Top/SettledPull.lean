import LinkLayer.Top.BareQuiet
import LinkLayer.Top.Hardware
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.StaysLater

/-! # A pull of a settled link tells IP only of IPv6 addresses

While no lookup ended by its timer, Link's queue to IP is never full and holds only that IPv6 addresses are unreachable. So a
pull hands up nothing else, and queues no report of the router (`LinkSettled.pull`). On the IP medium there is no lookup at all
(`LinkSettled.of_bare`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerForm LinkLayerNdCore LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b c popped : lm.State} {now : U64} {item : OwedUp}

/-- What goes up to IP is that the lookup of an IPv6 address was given up. No router was silent. -/
def GivenUp6 (up : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  ∃ hop packet, up = .Unreachable { next_hop := .V6 hop, reason := .PlaceNeeded, packet }

namespace LinkSettled

/-- The first notice is taken from the queue. -/
private theorem took (kept : LinkSettled now a b) (notice : TookNotice b item popped) : LinkSettled now a popped := by
  obtain ⟨parts, told, ready⟩ := notice
  obtain ⟨start, count, rfl⟩ : ∃ start count, popped = { b with owed_up_start := start, owed_up_len := count } := ⟨_, _, parts⟩
  refine ⟨kept.host.trans ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩, kept.reached, ⟨ready, kept.tests.tested, fun _ _ => trivial⟩,
    ⟨kept.cache.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id, kept.cache.asks,
      fun row member some_ looks => (kept.cache.waits row member some_ looks).of_same looks rfl fun e => e.of_same rfl rfl rfl,
      kept.cache.lives, fun item owed => kept.cache.told item (told ▸ .tail _ owed), ?_,
      kept.cache.failed⟩, ⟨⟨{ kept.arp.table.1 with }, kept.arp.table.2⟩, kept.arp.spent, kept.arp.known, kept.arp.failed⟩,
    kept.learns.trans (.same rfl), kept.start⟩
  have few := kept.cache.few
  rw [told, List.length_cons] at few
  exact (Nat.add_le_add_right (Nat.le_succ _) _).trans few

/-- **A pull keeps it**, and what it hands up is that the lookup of an IPv6 address was given up. -/
theorem pull {answer} (kept : LinkSettled now a b) (run : lm.takes.pull b now = ok (answer, c)) : LinkSettled now a c ∧ ∀ up, answer = .Up up → GivenUp6 up := by
  by_cases quiet : Quiet b now
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    exact ⟨kept, nofun⟩
  replace run := (pull_busy lm.mem quiet).symm.trans run
  cases answer with
  | Up up =>
    obtain ⟨_, mid, item, popped, passes, rfl, notice, -, -, -, -, -, free⟩ := pull_owed_up run
    have kept := (swept_advanced keeper kept passes).holds
    have notice := notice kept.ready
    obtain ⟨address, rfl⟩ := kept.cache.told item (notice.told ▸ .head _)
    refine ⟨free (fun full => ?_) ▸ kept.took notice, fun _ is => ⟨_, _, (fictionet_core.layer.Pulled.Up.inj is).symm⟩⟩
    have count : (toldUp mid).length = mid.owed_up_len.val := by simp [toldUp, ringElems]
    have places : mid.upward_notices = a.upward_notices := congrArg (·.2.2.1) kept.host.held
    have few := kept.cache.few
    have room := kept.start.room
    rw [count, full, places] at few
    omega
  | Taken => cases (pull_owed_effect lm.mem _ _ _ _).mp run
  | Nothing =>
    cases (pull_owed_effect lm.mem _ _ _ _).mp run with
    | nothing passes => exact ⟨(swept_advanced keeper kept passes).holds, nofun⟩

/-- A call that writes the station's address, the receive limit or the hint of the ARP table, and nothing else. -/
theorem of_frame (kept : LinkSettled now a b)
    (frame : c = { b with address := c.address, neighbour_hint := c.neighbour_hint, receive_limit := c.receive_limit })
    (coherent : LinkCoherent b → LinkCoherent c) : LinkSettled now a c := by
  replace coherent := coherent kept.arp.table.1
  generalize c.address = address, c.neighbour_hint = hint, c.receive_limit = limit at frame
  subst frame
  exact ⟨kept.host.trans ⟨rfl, rfl, rfl, rfl, rfl, .rfl⟩, kept.reached, kept.tests.unread,
    ⟨kept.cache.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id, kept.cache.asks,
      fun row member some_ looks => (kept.cache.waits row member some_ looks).of_same looks rfl fun e => e.of_same rfl rfl rfl,
      kept.cache.lives, kept.cache.told, kept.cache.few, kept.cache.failed⟩,
    ⟨⟨coherent, kept.arp.table.2⟩, kept.arp.spent, kept.arp.known, kept.arp.failed⟩, kept.learns.trans (.same rfl),
    kept.start⟩

/-- The header of a frame reads the caches, and may move the hint of the ARP table. -/
theorem header {request answer} (kept : LinkSettled now a b) (run : lm.layer.header b request = ok (answer, c)) : LinkSettled now a c :=
  kept.of_frame (by rw [header_frame lm.mem run]) fun held => (header_preserves_coherent held run).2

theorem set_receive_limit {limit} (kept : LinkSettled now a b) (run : Link.set_receive_limit lm.mem b limit = ok c) :
    LinkSettled now a c := by
  cases Library.ok_inj ((LinkEffect.set_receive_limit_eq lm.mem b limit).symm.trans run)
  exact kept.of_frame rfl (LinkCoherent.of_unchanged · ⟨rfl, rfl, rfl⟩)

theorem set_hardware_addr {address taken} (kept : LinkSettled now a b)
    (run : Link.set_hardware_addr lm.mem b address = ok (taken, c)) : LinkSettled now a c := by
  rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at run
  split at run
  · split at run <;> cases run
    · exact kept
    · exact kept.of_frame rfl (LinkCoherent.of_unchanged · ⟨rfl, rfl, rfl⟩)
  all_goals cases run; exact kept

theorem send_to {request answer} (kept : LinkSettled now a b) (run : Link.send_to lm.mem b request = ok (answer, c)) : LinkSettled now a c :=
  have ⟨_, header⟩ := header_of_send_to lm.mem _ _ _ _ run
  kept.header header

/-- A link on the IP medium that owes IP nothing. -/
theorem of_bare {config : memory.Config} {defers : Prop} (quiet : BareQuiet a) (bare : a.medium = .Ip) (called : LinkCalled config defers a)
    (room : 2 < a.upward_notices.val) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (none_ : a.owed_up_len.val = 0) : LinkSettled now a a := by
  obtain ⟨_, _, inv⟩ := quiet
  have empty (row : nd.Neighbour6) (member : row ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) : False :=
    some_ (inv.cache_empty row member)
  have ready := called.ready
  refine ⟨.refl a, reached, .of_untested ready.1 fun i inside own read => (inv.own_assigned i inside own read).assigned, ?_,
    .refl ready.2.1 (.inl fun row member due => (inv.nb_idle row member).1 due.1), .refl a,
    ⟨ready.1, fun ether => (nomatch bare.symm.trans ether), fun row member some_ => (empty row member some_).elim, room⟩⟩
  refine ⟨⟨fun _ _ _ _ _ _ _ read _ some_ _ => (empty _ (List.mem_of_getElem? read) some_).elim,
      fun row member some_ => (empty row member some_).elim, fun row member some_ => (empty row member some_).elim,
      fun row member some_ => (empty row member some_).elim, fun row member some_ => (empty row member some_).elim⟩,
    fun row member spent => empty row member spent.1, fun row member some_ => (empty row member some_).elim, fun router member => by simp [lifetimeOver, inv.routers_empty router member],
    by simp [toldUp, none_, ringElems_zero], by simpa [toldUp, none_, ringElems_zero] using placesLeft_le a.nd,
    fun row member some_ => (empty row member some_).elim⟩

end LinkSettled

end LinkLayerTop
