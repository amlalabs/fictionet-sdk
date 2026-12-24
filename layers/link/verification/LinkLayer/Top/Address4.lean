import LinkLayer.Effect.Address4
import LinkLayer.Lemmas.BareIp.Obligations

/-! # The link's IPv4 addresses

What a user of the link reads about `Link::address4`: the parts of the link a request changes
(`address4_frame`), the addresses a withdrawal leaves (`withdraw_held`, `bare_withdraw_held`), and
what an install, a withdrawal and a search for an address answer on any table of four
(`install_answers`, `withdraw_answers`, `place4_answers`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerBareIp

set_option autoImplicit false

namespace LinkAddress4

/-- `Link::address4` changes the IPv4 addresses, their count and the ARP timer alone. -/
theorem address4_frame {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } := by
  have kept := LinkEffect.address4_keeps_parts mem run
  have serial : s'.resolution_serial = s.resolution_serial := kept .resolutionSerial (by decide)
  simp only [← serial, ← kept.medium, ← kept.receive_limit, ← kept.device_mtu, ← kept.address,
    ← kept.ipv4_broadcasts, ← kept.broadcasts_capacity, ← kept.broadcasts_len, ← kept.neighbours,
    ← kept.neighbours_used, ← kept.neighbour_hint, ← kept.keep_ms, ← kept.unreachable_ms, ← kept.owed,
    ← kept.owed_start, ← kept.owed_len, ← kept.owed_up, ← kept.owed_up_start, ← kept.owed_up_len,
    ← kept.upward_notices, ← kept.now, ← kept.due, ← kept.deferred, ← kept.last_deferral,
    ← kept.prior_deferral, ← kept.nd]

/-- The IPv4 addresses the link holds, in the order they were installed. -/
abbrev held4 (s : ArrayLink) : List U32 := s.addresses.val.take s.addresses_len.val

/-- A withdrawal step of the rules takes the address out of the rows the rules' addresses read. -/
private theorem held_of_step {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {rows rows' : List U32} {address : U32}
    (reads : q.addrs4 = rows.map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a)) (distinct : rows.Nodup)
    (step : _root_.Link.Calls.Step c q (.address4 (readAddress4Request (.Withdraw address))) q')
    (reads' : q'.addrs4 = rows'.map fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a)) :
    rows' = rows.erase address := by
  have inj : Function.Injective fun a : U32 => (_root_.Link.Eth.etherTypeIPv4, bytes4 a) :=
    fun _ _ same => bytes4_inj (Prod.mk.inj same).2
  have left : q'.addrs4 = q.addrs4.filter fun p => p != (_root_.Link.Eth.etherTypeIPv4, bytes4 address) := by
    simp [_root_.Link.Calls.Step, readAddress4Request] at step
    subst step
    rfl
  rw [reads, reads', List.filter_map] at left
  rw [List.map_injective_iff.mpr inj left, distinct.erase_eq_filter]
  refine List.filter_congr fun x _ => ?_
  by_cases same : x = address
  · subst same; simp
  · have other : (_root_.Link.Eth.etherTypeIPv4, bytes4 x) ≠ (_root_.Link.Eth.etherTypeIPv4, bytes4 address) :=
      fun e => same (inj e)
    show ((_root_.Link.Eth.etherTypeIPv4, bytes4 x) != (_root_.Link.Eth.etherTypeIPv4, bytes4 address)) =
      (x != address)
    rw [bne_iff_ne.mpr other, bne_iff_ne.mpr same]

variable {ahead : Prop} {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q : _root_.Link.Calls.State} {address : U32}

/-- A withdrawal takes the address out and leaves the others in their order: Ethernet. -/
theorem withdraw_held (inv : StateInv c s q) (run : Link.address4 Mem s (.Withdraw address) = ok s') :
    held4 s' = (held4 s).erase address := by
  obtain ⟨_, _, post⟩ := address4_spec_with_frame inv (.Withdraw address)
  cases Library.ok_inj (run.symm.trans post.run)
  exact held_of_step inv.addrs4_eq inv.addrs4_nodup post.step post.inv.addrs4_eq

/-- The same on bare IP. -/
theorem bare_withdraw_held (inv : BareIpInv ahead c s q) (run : Link.address4 Mem s (.Withdraw address) = ok s') :
    held4 s' = (held4 s).erase address := by
  obtain ⟨_, _, post⟩ := bare_address4_spec inv (.Withdraw address)
  cases Library.ok_inj (run.symm.trans post.run)
  exact held_of_step inv.addrs4_eq inv.addrs4_nodup post.step post.inv.addrs4_eq

/-- What the link answers when it is asked for `address`. -/
structure InstallAnswer (s : ArrayLink) (address : U32) (s' : ArrayLink) : Prop where
  run : Link.address4 Mem s (.Install address) = ok s'
  /-- The address comes last, unless the link holds it or has no place. -/
  held : held4 s' = if address ∈ held4 s ∨ (held4 s).length = 4 then held4 s else held4 s ++ [address]
  len : s'.addresses_len.val ≤ 4
  /-- Then nothing changes, the ARP timer included. -/
  same : address ∈ held4 s ∨ (held4 s).length = 4 → s' = s

theorem install_answers (s : ArrayLink) (address : U32) (len : s.addresses_len.val ≤ 4) :
    ∃ s', InstallAnswer s address s' := by
  obtain ⟨s', done⟩ := LinkEffect.address4_held s (.Install address) len
  exact ⟨s', done.run, done.held, done.len, fun stays => done.same (ite_eq_left stays)⟩

/-- What the link answers when `address` is withdrawn. -/
structure WithdrawAnswer (s : ArrayLink) (address : U32) (s' : ArrayLink) : Prop where
  run : Link.address4 Mem s (.Withdraw address) = ok s'
  held : held4 s' = (held4 s).erase address
  len : s'.addresses_len.val ≤ 4

theorem withdraw_answers (s : ArrayLink) (address : U32) (len : s.addresses_len.val ≤ 4) :
    ∃ s', WithdrawAnswer s address s' := by
  obtain ⟨s', done⟩ := LinkEffect.address4_held s (.Withdraw address) len
  exact ⟨s', done.run, done.held, done.len⟩

/-- `Link::place4` answers the first place of `address`, or the count where the link holds it nowhere. -/
structure Place4Answer (s : ArrayLink) (address : U32) (place : Usize) : Prop where
  run : Link.place4 Mem s address = ok place
  le : place.val ≤ s.addresses_len.val
  before : ∀ j < place.val, s.addresses.val[j]? ≠ some address
  found : place.val < s.addresses_len.val → s.addresses.val[place.val]? = some address

theorem place4_answers (s : ArrayLink) (address : U32) (len : s.addresses_len.val ≤ 4) :
    ∃ place, Place4Answer s address place := by
  obtain ⟨place, post⟩ := place4_spec s address len
  exact ⟨place, post.run, post.le, post.before, post.found⟩

/-- `Link::place4` reads the addresses and their count alone. -/
theorem place4_reads {s t : ArrayLink} (table : t.addresses = s.addresses)
    (count : t.addresses_len = s.addresses_len) (address : U32) :
    Link.place4 Mem t address = Link.place4 Mem s address :=
  place4_same table count address

#print axioms install_answers
#print axioms withdraw_answers
#print axioms place4_answers
#print axioms place4_reads
#print axioms address4_frame
#print axioms withdraw_held
#print axioms bare_withdraw_held

end LinkAddress4
