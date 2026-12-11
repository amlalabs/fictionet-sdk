import NetProofs.Lemmas.Configured.LinkCalls
import NetProofs.Lemmas.Configured.LinkInitialFields
import LinkLayer.Step.BareIp
import LinkLayer.Effect.New
import LinkLayer.Effect.NdNew
import Library
import FictionetStack.Groups.Stack
import LinkLayer.Effect.Address4
import LinkLayer.Effect.Discovery.RequestKeeps
import LinkLayer.Step.Driven.Broadcasts.Native
import LinkLayer.Inv.State.Ring

/-! # The link through the calls `configure` makes on it: `Quiet`

`Quiet M D s`: the link `s` on medium `M` with device MTU `D` has no IPv6
router (RFC 4861 section 6.3.4: only a Router Advertisement makes one, and
none arrived), `DupAddrDetectTransmits` nonzero, its clock at 0 and no IPv4
neighbour row in use; with IPv6 disabled (`D` below 1280, RFC 8200
section 5) it holds no IPv6 address; every notice it owes IP is an address
report (`UpAddresses`); on Ethernet it owes IP nothing (an install there is
tentative, RFC 4862 section 5.4); on a bare IP link it is related by
`BareIpRel` at some configuration to a log and to what crossed, only API
calls and what went up having crossed.

`Link::new` makes it (`quiet_new`), and each call `Stack::configure` makes
on the link keeps it: `address4` (`quiet_address4`),
`set_ipv4_broadcasts` (`quiet_broadcasts`) and `request` at time 0 with no
anycast install (`quiet_request`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- Every notice the link owes IP is an address report. -/
def UpAddresses (s : LinkLayerState.ArrayLink) : Prop :=
  ∀ x ∈ LinkLayerState.ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32,
    ∃ r, x = fictionet_layer_link.OwedUp.Address r

/-- The link on medium `M` with device MTU `D`, as `configure`'s calls
leave it. -/
structure Quiet (M : fictionet_layer_link.Medium) (D : U32) (s : LinkLayerState.ArrayLink) : Prop where
  medium : s.medium = M
  deviceMtu : s.device_mtu = D
  routers : s.nd.routers.val = List.replicate 2 fictionet_layer_link.nd.NO_ROUTER6
  dad : s.nd.dad_transmits ≠ 0#u8
  upStart : s.owed_up_start.val < 32
  upward : s.upward_notices.val ≤ 32
  now : s.now = 0#u64
  used : s.neighbours_used = 0#usize
  disabled : D < fictionet_layer_link.nd.MIN_LINK_MTU → s.nd.own_len = 0#usize
  up : UpAddresses s
  eth : M = .Ethernet → s.owed_up_len = 0#usize
  bare : M = .Ip → ∃ c, Held (LinkLayerBareIp.BareIpRel c) s

/-- The parts of the link the calls of `configure` change. -/
abbrev configureParts : List LinkRecord.Part :=
  LinkEffect.requestParts ++ [.addresses, .addressesLen, .arpDue]

/-- A step that changes only the parts `configure`'s calls change keeps the
parts of `Quiet` it does not change. -/
theorem Quiet.frame {M : fictionet_layer_link.Medium} {D : U32} {s s' : LinkLayerState.ArrayLink}
    {cs : List LinkRecord.Part} (q : Quiet M D s) (k : LinkRecord.Keeps cs s s')
    (sub : ∀ p ∈ cs, p ∈ configureParts)
    (disabled : D < fictionet_layer_link.nd.MIN_LINK_MTU → s'.nd.own_len = 0#usize)
    (up : UpAddresses s') (eth : M = .Ethernet → s'.owed_up_len = 0#usize)
    (bare : M = .Ip → ∃ c, Held (LinkLayerBareIp.BareIpRel c) s') : Quiet M D s' := by
  have kept : ∀ p, p ∉ configureParts → p.Same s s' := fun p out => k p (fun h => out (sub p h))
  have medium : s'.medium = s.medium := kept .medium (by decide)
  have deviceMtu : s'.device_mtu = s.device_mtu := kept .deviceMtu (by decide)
  have routers : s'.nd.routers = s.nd.routers := kept .ndRouters (by decide)
  have dad : s'.nd.dad_transmits = s.nd.dad_transmits := kept .ndDadTransmits (by decide)
  have upStart : s'.owed_up_start = s.owed_up_start := kept .owedUpStart (by decide)
  have upward : s'.upward_notices = s.upward_notices := kept .upwardNotices (by decide)
  have now : s'.now = s.now := kept .now (by decide)
  have used : s'.neighbours_used = s.neighbours_used := kept .neighboursUsed (by decide)
  exact { medium := medium.trans q.medium, deviceMtu := deviceMtu.trans q.deviceMtu,
          routers := by rw [routers]; exact q.routers, dad := by rw [dad]; exact q.dad,
          upStart := by rw [upStart]; exact q.upStart, upward := by rw [upward]; exact q.upward,
          now := now.trans q.now, used := used.trans q.used, disabled, up, eth, bare }

/-- `owe_up` of an address report keeps `UpAddresses`. -/
theorem owe_up_addresses {m s' : LinkLayerState.ArrayLink}
    {r : fictionet_interface_packets.AddressReport} {b : Bool}
    (start : m.owed_up_start.val < 32) (room : m.upward_notices.val ≤ 32) (held : UpAddresses m)
    (run : fictionet_layer_link.Link.owe_up LinkLayerState.Mem m (.Address r) = ok (b, s')) :
    UpAddresses s' := by
  by_cases lt : m.owed_up_len.val < m.upward_notices.val
  · obtain ⟨s'', post⟩ := LinkLayerState.owe_up_spec m (.Address r) start room lt
    rw [post.run] at run
    cases (Prod.mk.inj (Library.ok_inj run)).2
    unfold UpAddresses at held ⊢
    intro x hx
    rw [post.ring] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact held x hx
    · exact ⟨r, List.mem_singleton.mp hx⟩
  · rw [LinkEffect.owe_up_full LinkLayerState.Mem lt] at run
    cases (Prod.mk.inj (Library.ok_inj run)).2
    exact held

/-- `UpAddresses` reads the upward queue alone. -/
theorem UpAddresses.same {s s' : LinkLayerState.ArrayLink} (held : UpAddresses s)
    (queue : s'.owed_up = s.owed_up) (start : s'.owed_up_start = s.owed_up_start)
    (len : s'.owed_up_len = s.owed_up_len) : UpAddresses s' := by
  unfold UpAddresses at held ⊢
  rw [queue, start, len]
  exact held

theorem bare_meets (c : _root_.Link.Calls.Config) : Meets (LinkLayerBareIp.BareIpRel c) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, LinkLayerBareIp.bare_ip_meets_rfc c⟩

/-- `address4` keeps `Quiet`. -/
theorem quiet_address4 {M : fictionet_layer_link.Medium} {D : U32} {s s' : LinkLayerState.ArrayLink}
    {rq : fictionet_interface_packets.Address4Request} (q : Quiet M D s)
    (run : fictionet_layer_link.Link.address4 LinkLayerState.Mem s rq = ok s') : Quiet M D s' := by
  have k := LinkEffect.address4_keeps_parts LinkLayerState.Mem run
  have queue : s'.owed_up = s.owed_up := k .owedUp (by decide)
  have start : s'.owed_up_start = s.owed_up_start := k .owedUpStart (by decide)
  have len : s'.owed_up_len = s.owed_up_len := k .owedUpLen (by decide)
  have own : s'.nd.own_len = s.nd.own_len := k .ndOwnLen (by decide)
  refine q.frame k (by decide) (fun lt => own.trans (q.disabled lt)) (q.up.same queue start len)
    (fun e => len.trans (q.eth e)) (fun ip => ?_)
  obtain ⟨c, held⟩ := q.bare ip
  exact ⟨c, held_address4 (bare_meets c) held run⟩

/-- `set_ipv4_broadcasts` keeps `Quiet`. -/
theorem quiet_broadcasts {M : fictionet_layer_link.Medium} {D : U32} {s s' : LinkLayerState.ArrayLink}
    {bs : Slice U32} (q : Quiet M D s)
    (run : fictionet_layer_link.Link.set_ipv4_broadcasts LinkLayerState.Mem s bs = ok s') :
    Quiet M D s' := by
  have bare : M = .Ip → ∃ c, Held (LinkLayerBareIp.BareIpRel c) s' := fun ip => by
    obtain ⟨c, l, h, rel, calls⟩ := q.bare ip
    exact ⟨_, l, h, LinkDriven.set_broadcasts_keeps_bare (c := c) bs rel calls q.used run, calls⟩
  obtain ⟨_, _, _, -, rfl⟩ := LinkDriven.set_broadcasts_unused LinkLayerState.Mem s s' bs q.used run
  exact { q with bare }

/-- `request` at time 0, with no anycast install, keeps `Quiet`. -/
theorem quiet_request {M : fictionet_layer_link.Medium} {D : U32} {s s' : LinkLayerState.ArrayLink}
    {rq : fictionet_interface_packets.AddressRequest} (q : Quiet M D s)
    (unicast : ∀ a pl vl, rq ≠ .Install a true pl vl)
    (run : fictionet_layer_link.discovery.Link.request LinkLayerState.Mem s 0#u64 rq = ok s') :
    Quiet M D s' := by
  have f := LinkEffect.request_facts LinkLayerState.Mem run
  have start : s'.owed_up_start = s.owed_up_start := f.keeps .owedUpStart (by decide)
  refine q.frame f.keeps (by decide) (fun lt => ?_) ?_ (fun e => ?_) (fun ip => ?_)
  · have le := f.disabled (by rw [q.deviceMtu]; exact lt)
    rw [q.disabled lt] at le
    apply UScalar.eq_of_val_eq
    scalar_tac
  · rcases f.up with ⟨queue, len⟩ | ⟨m, b, a, queue, len, mstart, room, owed⟩
    · exact q.up.same queue start len
    · exact owe_up_addresses (by rw [mstart]; exact q.upStart) (by rw [room]; exact q.upward)
        (q.up.same queue mstart len) owed
  · exact (f.tested (q.medium.trans e) q.dad unicast).2.trans (q.eth e)
  · obtain ⟨c, held⟩ := q.bare ip
    have run' : fictionet_layer_link.discovery.Link.request LinkLayerState.Mem s s.now rq = ok s' := by
      rw [q.now]
      exact run
    exact ⟨c, held_request (bare_meets c) held run'⟩

/-- `Link::new` makes a `Quiet` link. -/
theorem quiet_new {arenas : NetTopCore.ArrayLinkArenas} {medium : fictionet_layer_link.Medium}
    {address : Std.Array U8 6#usize} {sources : fictionet_layer_link.Sources} {D : U32}
    {s₀ : LinkLayerState.ArrayLink}
    (created : fictionet_layer_link.Link.new LinkLayerState.Mem fictionet_layer_link.memory.Config.DEFAULT
      arenas medium address sources D = ok (some s₀)) :
    Quiet medium D s₀ := by
  obtain ⟨-, -, -, used, own0, routers, up0, now0, -⟩ :=
    NetTopCore.link_new_initial_fields arenas medium address sources D s₀ created
  match LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ created with
  | .created (ndCall := ndCall) (fields := fields) .. =>
    obtain ⟨_, nd⟩ := LinkEffect.nd_new_to_run _ _ _ _ _ _ _ _ _ ndCall
    exact {
      medium := fields.mediumEq
      deviceMtu := fields.deviceMtuEq
      routers
      dad := by rw [fields.ndEq, nd.dadTransmitsEq, fictionet_layer_link.nd.DUP_ADDR_DETECT_TRANSMITS]; decide
      upStart := by rw [fields.owedUpStartEq]; decide
      upward := by
        rw [fields.upwardNoticesEq, fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.OWED_UP]
        decide
      now := now0
      used
      disabled := fun _ => own0
      up := by
        unfold UpAddresses
        rw [up0]
        intro x hx
        simp [LinkLayerState.ringElems] at hx
      eth := fun _ => up0
      bare := fun ip => by
        subst ip
        exact ⟨_, [], [], LinkLayerBareIp.new_ok_bare_ip_rel _ arenas address sources D s₀ 2 created,
          fun _ hx => by cases hx⟩ }

end NetConfigured
