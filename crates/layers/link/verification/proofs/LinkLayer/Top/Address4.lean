import LinkLayer.Effect.Address4
import LinkLayer.Lemmas.BareIp.Obligations

/-! # The link's IPv4 addresses

What a user of the link reads about `Link::address4`: the parts of the link a request changes
(`address4_frame`), the addresses a withdrawal leaves (`withdraw_held`, `bare_withdraw_held`), what a search for an
address answers (`place4_answers`), and that the frames
owed stay but for the replies of a withdrawn address (`install_owed`, `withdraw_owed`; on bare IP all of them,
`bare_address4_frame`, `bare_install_owed`, `bare_withdraw_owed`). On bare IP the ARP timer stays off
(`bare_address4_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerBareIp

set_option autoImplicit false

namespace LinkAddress4

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `Link::address4` changes the IPv4 addresses, their count, the ARP timer and the frames owed alone. -/
theorem address4_frame {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due,
                  owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } :=
  LinkEffect.address4_frame mem run

/-- Installing an address leaves the frames owed too. -/
theorem install_frame {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} (run : Link.address4 mem s (.Install address) = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } :=
  LinkEffect.install4_frame mem run

/-- What a request does depends on the addresses and the frames owed alone: on a link `t` with those of `s` it leaves
those of `s'`. The ARP timer is the same when the ARP tables and the clocks are too. -/
theorem address4_reads {s t s' : lm.State} {rq : fictionet_interface_packets.Address4Request}
    (table : t.addresses = s.addresses) (count : t.addresses_len = s.addresses_len) (owed : t.owed = s.owed)
    (first : t.owed_start = s.owed_start) (queued : t.owed_len = s.owed_len)
    (run : Link.address4 lm.mem s rq = ok s') :
    ∃ due, Link.address4 lm.mem t rq = ok
        { t with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := due,
                 owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      (t.neighbours = s.neighbours → t.now = s.now → t.arp_due = s.arp_due → due = s'.arp_due) := by
  obtain ⟨t', again, like⟩ := LinkEffect.address4_reads table count owed first queued run
  have frame := address4_frame lm.mem again
  rw [like.addresses, like.count, like.owed, like.owedStart, like.owedLen] at frame
  exact ⟨t'.arp_due, by rw [again, ← frame], like.due⟩

/-- Withdrawing an address the link holds leaves it one address fewer, and no more frames owed. -/
theorem withdraw_shortens {s s' : lm.State} {address : U32}
    (holds : address ∈ s.addresses.val.take s.addresses_len.val)
    (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    s'.addresses_len.val < s.addresses_len.val ∧ s'.owed_len.val ≤ s.owed_len.val :=
  LinkEffect.withdraw4_fewer holds run

/-- Installing an address on a link that holds none, or that one alone, with no lookup open and no
ARP request made: it holds that one, and the ARP timer is off. -/
theorem install_alone (s : lm.State) (address : U32) (some_ : 0 < s.neighbours.val.length)
    (idle : ∀ n ∈ s.neighbours.val, ¬ LinkEffect.isPending n.kept ∧ n.asked = .Never)
    (places : s.addresses_len = 0#usize ∨
      s.addresses_len = 1#usize ∧ s.addresses.val[0]? = some address ∧ s.arp_due = core.num.U64.MAX) :
    ∃ table, Link.address4 lm.mem s (.Install address) = ok
        { s with addresses := table, addresses_len := 1#usize, arp_due := core.num.U64.MAX } ∧
      table.val[0]? = some address := by
  obtain ⟨s', done⟩ := LinkEffect.install_held s address (by
    rcases places with zero | ⟨one, -, -⟩
    · rw [zero]; decide
    · rw [one]; decide)
  have held : s'.addresses.val.take s'.addresses_len.val = [address] := by
    refine done.held.trans ?_
    rcases places with zero | ⟨one, head, -⟩
    · simp [LinkEffect.heldAfter, LinkEffect.held4, zero]
    · have before : LinkEffect.held4 s = [address] := by
        rw [LinkEffect.held4, one]
        obtain ⟨inside, read⟩ := List.getElem?_eq_some_iff.mp head
        rw [show (1#usize : Usize).val = 0 + 1 from rfl, List.take_succ_eq_append_getElem inside, read]
        rfl
      simp [LinkEffect.heldAfter, before]
  have count : s'.addresses_len = 1#usize := by
    apply UScalar.eq_of_val_eq
    have one := congrArg List.length held
    have small := done.len
    rw [List.length_take, addrs_len_4 s', Nat.min_eq_left small] at one
    exact one
  have head : s'.addresses.val[0]? = some address := by
    have first : (s'.addresses.val.take s'.addresses_len.val)[0]? = some address := by rw [held]; rfl
    rwa [List.getElem?_take_of_lt (by rw [count]; decide)] at first
  have rows : s'.neighbours = s.neighbours := (LinkEffect.address4_keeps_parts lm.mem done.run).neighbours
  have due : s'.arp_due = core.num.U64.MAX := by
    rcases done.due some_ with ⟨same, due⟩ | set
    · rcases places with zero | ⟨-, -, off⟩
      · rw [zero, count] at same
        exact absurd same (by decide)
      · exact due.trans off
    · exact set.idle (by rw [rows]; exact idle)
  have frame := LinkEffect.install4_frame lm.mem done.run
  rw [count, due] at frame
  exact ⟨s'.addresses, by rw [done.run, ← frame], head⟩

/-- The IPv4 addresses the link holds, the one installed last at the end. -/
abbrev held4 (s : lm.State) : List U32 := s.addresses.val.take s.addresses_len.val

variable {ahead : Prop} {c : _root_.Link.Calls.Config} {s s' : lm.State} {q : _root_.Link.Calls.State} {address : U32}

/-- `Link::place4` answers the first place of `address`, or the count where the link holds it nowhere. -/
structure Place4Answer (s : lm.State) (address : U32) (place : Usize) : Prop where
  run : Link.place4 lm.mem s address = ok place
  le : place.val ≤ s.addresses_len.val
  before : ∀ j < place.val, s.addresses.val[j]? ≠ some address
  found : place.val < s.addresses_len.val → s.addresses.val[place.val]? = some address

theorem place4_answers (s : lm.State) (address : U32) (len : s.addresses_len.val ≤ 4) :
    ∃ place, Place4Answer s address place := by
  obtain ⟨place, post⟩ := place4_spec s address len
  exact ⟨place, post.run, post.le, post.before, post.found⟩

/-- The address is one of the first `n` exactly when its place is before `n`. -/
theorem Place4Answer.among {place : Usize} {n : Nat} (answer : Place4Answer s address place)
    (le : n ≤ s.addresses_len.val) : address ∈ (held4 s).take n ↔ place.val < n := by
  rw [held4, List.take_take, Nat.min_eq_left le, List.mem_iff_getElem?]
  constructor
  · rintro ⟨j, read⟩
    rw [List.getElem?_take] at read
    split at read
    · next inside => exact Nat.lt_of_not_le fun past => answer.before j (by omega) read
    · cases read
  · intro inside
    exact ⟨place.val, by rw [List.getElem?_take_of_lt inside]; exact answer.found (by omega)⟩

/-- `Link::place4` reads the addresses and their count alone. -/
theorem place4_reads {s t : lm.State} (table : t.addresses = s.addresses)
    (count : t.addresses_len = s.addresses_len) (address : U32) :
    Link.place4 lm.mem t address = Link.place4 lm.mem s address :=
  place4_same table count address

/-- A withdrawal takes the address out and leaves the others in their order: any link. -/
theorem withdraw_leaves (rows : s.addresses_len.val ≤ 4) (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    held4 s' = (held4 s).erase address ∧ s'.addresses_len.val ≤ 4 :=
  LinkEffect.withdraw4_held rows run

/-- An installation puts the address last, unless four others are held. -/
theorem install_leaves (rows : s.addresses_len.val ≤ 4) (run : Link.address4 lm.mem s (.Install address) = ok s') :
    held4 s' = (if address ∈ held4 s then (held4 s).erase address ++ [address]
      else if (held4 s).length = 4 then held4 s else held4 s ++ [address]) ∧ s'.addresses_len.val ≤ 4 := by
  obtain ⟨_, done⟩ := LinkEffect.install_held s address rows
  cases Library.ok_inj (run.symm.trans done.run)
  exact ⟨done.held, done.len⟩

/-- Installing an address held already, or one more than four, changes at most the order of the addresses. -/
theorem install_again (rows : s.addresses_len.val ≤ 4) (stays : address ∈ held4 s ∨ (held4 s).length = 4)
    (run : Link.address4 lm.mem s (.Install address) = ok s') :
    s' = { s with addresses := s'.addresses } ∧
      s'.addresses.val.drop s.addresses_len.val = s.addresses.val.drop s.addresses_len.val := by
  obtain ⟨_, done⟩ := LinkEffect.install_held s address rows
  cases Library.ok_inj (run.symm.trans done.run)
  obtain ⟨count, due, past⟩ := done.again address rfl stays
  have frame := LinkEffect.install4_frame lm.mem run
  rw [count, due] at frame
  exact ⟨frame, past⟩

/-- A withdrawal takes the address out and leaves the others in their order: Ethernet. -/
theorem withdraw_held (inv : StateInv c s q) (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    held4 s' = (held4 s).erase address := by
  obtain ⟨_, done⟩ :=
    LinkEffect.address4_held s (.Withdraw address) inv.addrs4_len inv.owed_start_lt inv.owed_len_le
  cases Library.ok_inj (run.symm.trans done.run)
  exact done.held

/-- The same on bare IP. -/
theorem bare_withdraw_held (inv : BareIpInv (ahead := ahead) c s q) (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    held4 s' = (held4 s).erase address := by
  obtain ⟨_, done⟩ := LinkEffect.address4_held s (.Withdraw address) inv.addrs4_len inv.owed_start_lt
    (by rw [inv.owed_len_zero]; decide)
  cases Library.ok_inj (run.symm.trans done.run)
  exact done.held

/-- An installation leaves the frames owed. -/
theorem install_owed (inv : StateInv c s q) (run : Link.address4 lm.mem s (.Install address) = ok s') :
    owedRing s' = owedRing s := by
  obtain ⟨_, done⟩ :=
    LinkEffect.address4_held s (.Install address) inv.addrs4_len inv.owed_start_lt inv.owed_len_le
  cases Library.ok_inj (run.symm.trans done.run)
  exact done.owed

/-- A withdrawal takes out the ARP replies that say the address is at this host, and leaves the other frames owed
in their order. -/
theorem withdraw_owed (inv : StateInv c s q) (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    owedRing s' = (owedRing s).filter fun item => !LinkEffect.claims address item := by
  obtain ⟨_, done⟩ :=
    LinkEffect.address4_held s (.Withdraw address) inv.addrs4_len inv.owed_start_lt inv.owed_len_le
  cases Library.ok_inj (run.symm.trans done.run)
  exact done.owed

/-- On bare IP no frame is owed, so a request changes the addresses, their count and the ARP timer alone. -/
theorem bare_address4_frame {rq : fictionet_interface_packets.Address4Request} (inv : BareIpInv (ahead := ahead) c s q)
    (run : Link.address4 lm.mem s rq = ok s') :
    s' = { s with addresses := s'.addresses, addresses_len := s'.addresses_len, arp_due := s'.arp_due } :=
  LinkEffect.address4_frame_none lm.mem inv.owed_len_zero run

/-- On bare IP the ARP timer stays off. -/
theorem bare_address4_due {rq : fictionet_interface_packets.Address4Request} (inv : BareIpInv (ahead := ahead) c s q)
    (run : Link.address4 lm.mem s rq = ok s') : s'.arp_due = core.num.U64.MAX := by
  obtain ⟨_, _, done⟩ := bare_address4_spec inv rq
  cases Library.ok_inj (run.symm.trans done.run)
  exact done.inv.arp_due_max

/-- An installation leaves the frames owed: bare IP. -/
theorem bare_install_owed (inv : BareIpInv (ahead := ahead) c s q) (run : Link.address4 lm.mem s (.Install address) = ok s') :
    owedRing s' = owedRing s := by
  rw [bare_address4_frame inv run]

/-- A withdrawal leaves the frames owed: bare IP. -/
theorem bare_withdraw_owed (inv : BareIpInv (ahead := ahead) c s q) (run : Link.address4 lm.mem s (.Withdraw address) = ok s') :
    owedRing s' = owedRing s := by
  rw [bare_address4_frame inv run]

#print axioms address4_frame
#print axioms install_frame
#print axioms address4_reads
#print axioms withdraw_shortens
#print axioms install_alone
#print axioms place4_answers
#print axioms Place4Answer.among
#print axioms place4_reads
#print axioms withdraw_leaves
#print axioms install_leaves
#print axioms install_again
#print axioms withdraw_held
#print axioms bare_withdraw_held
#print axioms install_owed
#print axioms withdraw_owed
#print axioms bare_address4_frame
#print axioms bare_address4_due
#print axioms bare_install_owed
#print axioms bare_withdraw_owed

end LinkAddress4
