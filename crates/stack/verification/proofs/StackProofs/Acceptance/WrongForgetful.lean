import Link.Facts.Satisfiable
import StackProofs.Acceptance.PlacesKept
import StackProofs.Acceptance.WrongKept
import StackProofs.Effect.Iface.Asked
import IpLayer.Top.InitialState

/-! # A host that forgets each answer it waited for

The host of `WrongKept.lean`, at 10.0.0.1/24, has a datagram for 10.0.0.9 and has asked for that address. In the next poll the
answer comes, then a packet of 10.0.0.8, and the host drops the pair of 10.0.0.9 and sends nothing. The rules of Link take it all
(`link_ran`), and no request may go for the rest of the second, so the datagram has an excuse (`excused`), this time and each time
after it. `forgetful_refuted`: `PlacesKept` refuses the poll. A pair that the host did not ask for may go that way (`pushed_out`).

The records here are whole. All is said of the records alone: no theorem carries it to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open _root_.Link.Examples (xMac yMac)
open _root_.Link (Eth.etherTypeArp Eth.etherTypeIPv4)
open Machines

set_option autoImplicit false

namespace StackAccept

namespace Forgetful

noncomputable section

/-! ## The records -/

def one : _root_.Link.Bytes := [10, 0, 0, 1]
def eight : _root_.Link.Bytes := [10, 0, 0, 8]
def nine : _root_.Link.Bytes := [10, 0, 0, 9]

def question : _root_.Link.Arp.Packet := ⟨1, 0x0800, 1, yMac.toList, one, List.replicate 6 0, nine⟩
def questionFrame : _root_.Link.Eth.Request := ⟨_root_.Link.Eth.broadcast, yMac, none, .typed Eth.etherTypeArp (_root_.Link.Arp.bytes question)⟩
def answer (who : _root_.Link.Bytes) : _root_.Link.Arp.Packet := ⟨1, 0x0800, 2, xMac.toList, who, yMac.toList, one⟩
def answerData (who : _root_.Link.Bytes) : _root_.Link.Bytes := _root_.Link.Arp.bytes (answer who) ++ List.replicate 18 0
def answerFrame (who : _root_.Link.Bytes) : _root_.Link.Eth.Frame := ⟨yMac, xMac, none, .typed Eth.etherTypeArp (answerData who)⟩
def answerWire (who : _root_.Link.Bytes) : _root_.Link.Bytes := yMac.toList ++ xMac.toList ++ [8, 6] ++ answerData who
def pair (who : _root_.Link.Bytes) : _root_.Link.Arp.Entry × _root_.Link.Arp.Times :=
  (⟨Eth.etherTypeIPv4, who, xMac.toList⟩, ⟨1, 1, true⟩)

def asks : LinkEvent := .rule (.station (.request 0 nine question questionFrame (_root_.Link.Model.frame questionFrame)))
def tells (who : _root_.Link.Bytes) : LinkEvent :=
  .rule (.station (.arp (answerWire who) (answerFrame who) 1 _root_.Link.Station.Checks.checks (answer who)))
def forgets : LinkEvent := .rule (.station (.forget (pair nine).1 (pair nine).2))

def station : _root_.Link.Station.Config :=
  { _root_.Link.Station.Checks.y with st := ⟨_root_.Link.Arp.hrdEthernet, yMac.toList, [(Eth.etherTypeIPv4, one)]⟩ }

/-- The settings `s`, for a station at 10.0.0.1 on an Ethernet. -/
def here (s : Settings) : Settings :=
  { s with
    medium := .Ethernet
    messages := 4
    link := { linkSettings .Ethernet (Array.repeat 6#usize 0#u8) 1500 30000 16 with station } }

/-- IP is given 10.0.0.1/24, and no route. -/
def takes : IpCommit where
  gateway4 := 0#u32
  gateway6 := 0#u128
  addrs4 := [⟨0x0A000001#u32, 24#u8⟩]
  addrs6 := { held := [], configured := [] }
  routes4 := []
  routes6 := []
  six := noSix.table
  room := 4
  learned := none
  router4 := 0#u32
  now := 0#u64
  stored := 0#u64

def datagram : Datagram where
  slot := 0#usize
  to_ := ⟨⟨ten9, 53#u16⟩, none⟩
  srcPort := 1024#u16
  options := []
  data := [97#u8]
  hop := none
  df := .Dont
  source := .V4 (Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])
  permitted := false

/-- Before the poll: the address is given, the datagram taken and the request sent. -/
def asked : Records where
  linkLog := [asks]
  ipLog := [.evolved (.commit takes)]
  udpLog := [.accepted datagram]

/-- The poll. -/
def forgot : Records where
  linkLog := [tells nine, tells eight, forgets]

def poll : Step where
  call := .routesApplied
  now := 1000
  read := []
  wrote := []
  refused := []
  addressing := { StackEffect.noAddressing with v4 := Array.repeat 8#usize ⟨0x0A000001#u32, 24#u8⟩, n4 := 1#usize }

/-! ## Link takes them -/

/-- Link of `here s` with this ARP state. -/
def linkAt (s : Settings) (arp : _root_.Link.Station.State) (m : Bool) : LinkHost :=
  { LinkHost.first (here s).link with state := { _root_.Link.Calls.State.initial (here s).link with
      arp, nd := { (_root_.Link.Calls.State.initial (here s).link).nd with missedDeadline := m } } }

theorem took (s : Settings) {arp arp' : _root_.Link.Station.State} {m : Bool} {e : _root_.Link.Station.Ev}
    (step : _root_.Link.Station.Step (here s).link.station arp e arp') (noIp : ∀ b f out, e ≠ .ip b f out) :
    ∃ m', LinkStep (here s).link (linkAt s arp m) (.rule (.station e)) (linkAt s arp' m') := by
  have late t := _root_.Link.Calls.exists_missedAt ((linkAt s arp m).settings (here s).link) (linkAt s arp m).state.nd t
  cases e with
  | ip b f out => exact absurd rfl (noIp b f out)
  | arp b f t chk p =>
    obtain ⟨m', missed⟩ := late t
    exact ⟨m', rfl, _, ⟨arp', m', step, missed, (by simp only [linkAt, LinkHost.first, _root_.Link.Calls.State.initial, List.filter_nil]; congr 1; exact (ite_self _).symm), nofun, .inr rfl, nofun⟩, rfl⟩
  | request t =>
    obtain ⟨m', missed⟩ := late t
    exact ⟨m', rfl, _, ⟨arp', m', step, missed, rfl, nofun, .inr rfl, fun _ _ _ _ _ _ _ => List.not_mem_nil⟩, rfl⟩
  | flush t =>
    obtain ⟨m', missed⟩ := late t
    exact ⟨m', rfl, _, ⟨arp', m', step, missed, rfl, nofun, .inr rfl, nofun⟩, rfl⟩
  | _ => exact ⟨m, rfl, _, ⟨arp', m, step, rfl, rfl, nofun, .inr rfl, nofun⟩, rfl⟩

abbrev Ran (s : Settings) (log : List LinkEvent) (arp : _root_.Link.Station.State) : Prop :=
  ∃ m, Rfc.Runs (· = LinkHost.first (here s).link) (LinkStep (here s).link) log (linkAt s arp m)

theorem link_asked (s : Settings) : Ran s [asks] ⟨[], [], [(nine, 0)], 0, [(nine, 0)]⟩ := by
  obtain ⟨m, step⟩ := took s (m := false) (arp := ⟨[], [], [], 0, []⟩) (arp' := ⟨[], [], [(nine, 0)], 0, [(nine, 0)]⟩)
    (e := .request 0 nine question questionFrame (_root_.Link.Model.frame questionFrame))
    ⟨Nat.le_refl _, by decide, (by rintro ⟨a, b, c, d, is, no⟩; cases is; revert no; decide),
      .inl ⟨rfl, ⟨fun ⟨_, no, _⟩ => absurd no List.not_mem_nil, ⟨one, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        (by unfold _root_.Link.Arp.WellFormed; decide)⟩, ⟨rfl, rfl, rfl, rfl⟩,
        (_root_.Link.Model.encodes_frame (by decide +kernel)).1⟩, by simp [_root_.Link.Arp.RequestSpacing], rfl⟩ nofun
  exact ⟨m, .snoc (log := []) (.nil rfl) step⟩

/-- The state after the packet of `who`. -/
def heard (q : _root_.Link.Station.State) (who : _root_.Link.Bytes) : _root_.Link.Station.State :=
  let chk := _root_.Link.Station.Checks.checks
  let st := station.st
  { q with
    table := (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs 1 st chk q.table (answer who)).1
    owed := q.owed ++ ((_root_.Link.Arp.receive st chk q.tbl (answer who)).2.map fun rp =>
      ⟨st, chk, q.tbl, (_root_.Link.Arp.receive st chk q.tbl (answer who)).1, answer who, rp⟩).toList
    clock := 1
    unanswered := q.unansweredAfter who 1 (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs 1 st chk q.table (answer who)).1 }

theorem link_hears {s : Settings} {log : List LinkEvent} {arp : _root_.Link.Station.State} (ran : Ran s log arp) (clock : arp.clock ≤ 1)
    {who : _root_.Link.Bytes} (is : who = nine ∨ who = eight) : Ran s (log ++ [tells who]) (heard arp who) := by
  obtain ⟨m, runs⟩ := ran
  obtain ⟨m', step⟩ := took s (m := m) (arp := arp) (arp' := heard arp who)
    (e := .arp (answerWire who) (answerFrame who) 1 _root_.Link.Station.Checks.checks (answer who))
    ⟨⟨.envelope, false, .inl (by rcases is with rfl | rfl <;> decide +kernel)⟩, .inr (.inl rfl), rfl,
      by rcases is with rfl | rfl <;> decide +kernel, clock, .inl rfl,
      (show ¬ station.discardsSenderHw (answer who) by unfold _root_.Link.Station.Config.discardsSenderHw; rcases is with rfl | rfl <;> decide), rfl⟩ nofun
  exact ⟨m', .snoc runs step⟩

theorem link_answered (s : Settings) : Ran s [asks, tells nine] ⟨[pair nine], [], [(nine, 0)], 1, []⟩ :=
  link_hears (link_asked s) (Nat.zero_le _) (.inl rfl)

theorem link_pushed (s : Settings) : Ran s [asks, tells nine, tells eight] ⟨[pair nine, pair eight], [], [(nine, 0)], 1, []⟩ :=
  link_hears (link_answered s) (Nat.le_refl _) (.inr rfl)

theorem link_ran (s : Settings) : Ran s (asked.and forgot).linkLog ⟨[pair eight], [], [(nine, 0)], 1, []⟩ := by
  obtain ⟨m, runs⟩ := link_pushed s
  obtain ⟨m', step⟩ := took s (m := m) (arp := ⟨[pair nine, pair eight], [], [(nine, 0)], 1, []⟩)
    (arp' := ⟨[pair eight], [], [(nine, 0)], 1, []⟩) (e := .forget (pair nine).1 (pair nine).2)
    ⟨List.mem_cons_self, by simp⟩ nofun
  exact ⟨m', .snoc runs step⟩

/-- Link may not ask again before the second is over. -/
theorem excused (s : Settings) {now : Nat} (soon : now < 1000) : NoRequestYet (here s) (asked.and forgot) now nine := by
  obtain ⟨m, runs⟩ := link_ran s
  exact .inl ⟨rfl, _, runs, by simp [linkAt, pair, eight, nine], .inl (by simp [linkAt, soon])⟩

/-- The pair was the answer to the host's own lookup. -/
theorem resolved (s : Settings) : Resolved (here s) { asked with linkLog := [asks, tells nine, tells eight] } nine := by
  obtain ⟨m, before⟩ := link_asked s
  obtain ⟨m', after⟩ := link_answered s
  obtain ⟨m'', pushed⟩ := link_pushed s
  refine ⟨[asks], _, _, _, _, _, [tells eight], rfl, rfl, ⟨_, before, .inl (by show 0 < 1; decide)⟩, fun part is => ?_⟩
  rcases List.prefix_cons_iff.mp is with rfl | ⟨rest, rfl, none_⟩
  · exact ⟨_, after, _, List.mem_cons_self, rfl⟩
  · obtain rfl := List.prefix_nil.mp none_
    exact ⟨_, pushed, _, List.mem_cons_self, rfl⟩

theorem gave_up (s : Settings) : GaveUpAt (here s) asked forgot nine := by
  obtain ⟨m, runs⟩ := link_pushed s
  exact .inl ⟨[tells nine, tells eight], _, _, [], rfl, rfl, ⟨_, runs, by show 1 < 1 + 60000; decide⟩, fun _ => resolved s⟩

/-- A pair that came with no lookup of this host. -/
theorem unasked (s : Settings) : ¬ Resolved (here s) { linkLog := [tells nine, tells eight] } nine := by
  rintro ⟨earlier, _, _, _, _, _, later, is, named, ⟨q, run, asks⟩, -⟩
  rcases earlier with _ | ⟨e, _ | ⟨e', earlier⟩⟩
  · generalize none_ : ([] : List LinkEvent) = log at run
    cases run with
    | nil first => subst first; revert asks; simp [LookupOpen, tries, LinkHost.first, _root_.Link.Calls.State.initial]
    | snoc => simp at none_
  · cases is; exact absurd named (by decide)
  · simp at is

/-- The packet of another station may take its place. -/
theorem pushed_out (s : Settings) : ¬ Dropped (here s) { linkLog := [tells nine] } { linkLog := [tells eight, forgets] } nine := by
  rintro ⟨before, entry, at_, after, is, -, -, peer⟩
  obtain ⟨m, learned⟩ := link_hears (s := s) (log := []) (arp := ⟨[], [], [], 0, []⟩) ⟨false, .nil rfl⟩ (Nat.zero_le _) (.inl rfl)
  rcases before with _ | ⟨e, _ | ⟨e', before⟩⟩
  · cases is
  · cases is
    exact unasked s (peer ⟨[], _, _, _, _, _, rfl, by decide, _, learned, by show ∀ row ∈ [pair nine], row.1.spa ≠ eight; decide⟩)
  · simp at is

/-! ## IP -/

theorem ip_one {s : Settings} {st : IpEvolvedState} (run : ControlRun (here s).ip (ipStart (here s)) asked.ipLog st) :
    OneAddress st := by
  generalize is : asked.ipLog = log at run
  cases run with
  | nil => cases is
  | @next log _ _ e _ step =>
    obtain ⟨rfl, same⟩ := List.append_inj' (s₁ := []) is rfl
    cases same
    obtain ⟨⟨_, rfl⟩, _⟩ := step
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem ip_ran (s : Settings) : ∃ st, ControlRun (here s).ip (ipStart (here s)) asked.ipLog st := by
  refine ⟨_, .next (log := []) (.nil (st := {
      anyIp := s.ip.any_ip, groups4 := [], groups6 := [], due := [], timeout4 := s.ip.reassembly_timeout_ms, gateway4 := s.ip.gateway4
      addrs4 := [], routes4 := [], default4 := 0, routes6 := [], default6 := 0, places6 := 4
      q := { IpLayerBuild.initialWholeState 4 4 with
        gateway4 := RfcFormIpReading.ipGateway4 s.ip.gateway4, loopback := s.ip.loopback, timeout4 := s.ip.reassembly_timeout_ms.val } }) ?_) ⟨⟨?_, rfl⟩, rfl, trivial⟩ trivial (fun no => absurd rfl no) trivial⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, Whole.State.InitialFields.spec ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact {
      paths_initial := ⟨rfl, rfl, rfl, rfl⟩, owed_nil := rfl, errors6_nil := rfl, sent4_nil := rfl, sent6_nil := rfl
      sent6_frag_nil := rfl, reasm_nil := rfl, held_none := rfl, slots_pos := (show 1 ≤ 4 by decide), ring_pos := (show 1 ≤ 4 by decide)
      not_acquiring := rfl, any_ip_off := rfl, pmtu4_empty := rfl, link_mtu6_none := rfl }
  · exact {
      held := rfl, networks := rfl, duplicates := fun _ => rfl, held_assigned := rfl, flags := nofun, router := rfl, default := rfl, clock := rfl
      inForce := nofun, named := nofun }

/-! ## The datagram -/

variable {o : Offsets} {s : Settings} {g : Program} {addressing : iface.Addressing}

theorem hop_is {r : Records} (ip : r.ipLog = asked.ipLog) {now : Nat} {tos : Nat} {hop : List UInt8}
    (goes : GoesTo (here s) r now (pathOf one nine tos) hop) : hop = nine := by
  obtain ⟨st, run, -, first⟩ := goes
  have near := straight (c := (here s).ip) (ip_one (ip ▸ run))
  cases first with
  | onLink => rfl
  | cached _ far | static4 _ _ far | byDefault _ far => exact absurd (near.symm.trans far) nofun
  | static6 _ six => cases six

theorem wants {r : Records} (ip : r.ipLog = asked.ipLog) (udp : r.udpLog = [.accepted datagram]) (ended : r.ended = [])
    (held : heldBy addressing false = [(0x0A000001, 24)]) (now : Nat) : Wants o (here s) r g addressing now nine (.datagram 0) := by
  have left : LeftToHost datagram := ⟨rfl, rfl, rfl⟩
  have source {a} (from_ : GoesFrom (here s) r addressing datagram a) : a = ten1 := (goes_from_ten1 left held a).mp from_
  refine .datagram 0#usize (0, datagram) [] (by simp [waiting, acceptedIn, udp, ended, datagram])
    ⟨ten1, (goes_from_ten1 left held ten1).mpr rfl, .inl ?_⟩ fun a from_ _ => ?_
  · rintro ⟨st, run, no⟩
    have addrs := (ip_one (ip ▸ run)).addrs
    obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := st
    cases addrs
    cases no
  · obtain rfl := source from_
    obtain ⟨st, run⟩ := ip_ran s
    exact ⟨st, ip ▸ run, (ip_one run).away (r := asked) run rfl (by decide), .onLink (straight (ip_one run))⟩

theorem alone {r : Records} (ip : r.ipLog = asked.ipLog) (udp : r.udpLog = [.accepted datagram])
    (held : heldBy addressing false = [(0x0A000001, 24)]) {now : Nat} {hop : List UInt8}
    (wants : Wants o (here s) r g addressing now hop (.datagram 0)) : hop = nine := by
  generalize is : Sender.datagram 0 = who at wants
  cases wants with
  | datagram slot x rest first from_ goes =>
    have inside : x ∈ waiting r slot := first ▸ List.mem_cons_self
    obtain rfl : x = (0, datagram) := by simpa [waiting, acceptedIn, udp] using (List.mem_filter.mp inside).1
    obtain ⟨a, from_, source⟩ := from_
    obtain rfl := (goes_from_ten1 ⟨rfl, rfl, rfl⟩ held a).mp from_
    exact hop_is ip (goes _ from_ source)
  | _ => cases is

theorem forgetful_refuted : ¬ PlacesKept o (here s) asked g forgot poll := fun kept =>
  have held : heldBy poll.addressing false = [(0x0A000001, 24)] := rfl
  kept.answered (by rintro (no | full) <;> [exact no rfl; exact absurd full (by simp [InsideFull, forgot])]) nine (.datagram 0) {
    gave := gave_up s
    before := wants rfl rfl rfl held _
    still := wants (r := asked.and forgot) rfl rfl rfl held _
    noOther := fun _ => alone (r := asked.and forgot) rfl rfl held
    none_ := id }

end

end Forgetful

end StackAccept
