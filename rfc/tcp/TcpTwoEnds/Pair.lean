import TcpTwoEnds.OnWire

/-! # Two logs in the order of their events, with a network that loses, repeats, reorders and delays

`Pair` is all that is asked of the network and of the two ends. An end may take a segment of another connection of the other host, one
before its partner or one after, if that does no harm (`Foreign`). The lemmas are over every such joint log; `Pair.prefix` lets them be
proved from its shorter prefixes. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream
open Machines.Streams (Side)

variable {M : Type}

/-- What one end has of a joint log. -/
def part (e : Side) (log : List (Side × Entry M)) : List (Entry M) :=
  log.filterMap fun x => if x.1 = e then some x.2 else none

/-- How many numbers of the peer's stream RCV.NXT has passed, with the one of its FIN. -/
abbrev reached (a : Agreed) (tr : List (Entry M)) : Nat := passed a tr + (peerFinSeq a (proj tr)).isSome.toNat

theorem reached_mono (a : Agreed) (before after : List (Entry M)) : reached a before ≤ reached a (before ++ after) := by
  cases done : (peerFinSeq a (proj before)).isSome
  · have := (passed_mono a before after).length_le
    simp only [reached, passed, done, Bool.toNat_false]; omega
  · simp only [reached, passed, (passed_after_fin done).1, (passed_after_fin done).2, done, le_refl]

/-- The SYN `seg` has the number `s`, or the one before it, and nothing came in order after it. -/
def Opens (a : Agreed) (tr : List (Entry M)) (s : UInt32) (seg : Segment) : Prop :=
  seg.header.seq = s ∨ seg.header.seq + 1 = s ∧ reached a tr = 0

theorem Opens.near {a : Agreed} {tr tr' : List (Entry M)} {s : UInt32} {seg : Segment} (opens : Opens a tr s seg)
    (near : reached a tr' ≤ reached a tr) : Opens a tr' s seg :=
  opens.imp_right (.imp_right fun none_ => Nat.eq_zero_of_le_zero (near.trans none_.le))

/-- What a segment of another connection may be that `e` takes: it brings nothing in order, and what it acknowledges does no harm. `mine`
is the log of `e` before it, and `whole` and `other` the whole logs of `e` and of the other end. `gone`: it was sent before the other end
had anything on record. `last`: the other end takes nothing after it. -/
structure Foreign (a : Side → Agreed) (iss : Side → UInt32) (e : Side) (mine whole other : List (Entry M)) (gone last : Prop)
    (seg : Segment) : Prop where
  /-- It comes behind the FIN, or each of its octets, and its FIN, that stands in the window is behind all that the other end ever
  sends, or `e` never gets to it. -/
  stream : seg.data ≠ [] ∨ seg.header.flags.fin = true → (peerFinSeq (a e) (proj mine)).isSome = true ∨
    ∀ i k, i ≤ seg.data.length → seg.firstDataSeq + UInt32.ofNat i = iss e.other + 1 + UInt32.ofNat k →
      passed (a e) mine ≤ k → k < passed (a e) mine + 2 ^ 30 → sentNew (a e.other) other < k ∨ reached (a e) whole ≤ k
  /-- A SYN has the number of the other end, or the one before it, and then `e` never has anything in order: the stream of the other end
  starts one number further on. -/
  syn : seg.header.flags.syn = true → Opens (a e) whole (iss e.other) seg
  /-- The ACK is for no more than one window and the FIN, or the other end is over. -/
  ack : seg.header.flags.ack = true → gone ∧ (∃ k ≤ flight + 1, seg.header.ack = iss e + 1 + UInt32.ofNat k) ∨ last

theorem Foreign.imp {a : Side → Agreed} {iss : Side → UInt32} {e : Side} {mine whole whole' other other' : List (Entry M)}
    {gone gone' last last' : Prop} {seg : Segment} (foreign : Foreign a iss e mine whole other gone last seg)
    (near : reached (a e) whole' ≤ reached (a e) whole) (less : sentNew (a e.other) other' ≤ sentNew (a e.other) other)
    (one : gone → gone') (two : last → last') : Foreign a iss e mine whole' other' gone' last' seg where
  stream some_ := (foreign.stream some_).imp_right fun far i k inside place low high =>
    (far i k inside place low high).imp less.trans_lt near.trans
  syn is := (foreign.syn is).near near
  ack acks := (foreign.ack acks).imp (.imp_left one) two

/-- One connection log at each end, in the order in which things happened; `out p`: the segment at the place `p` went out. `others`:
an end may take segments of other connections. -/
structure Pair (net : Side → Network) (cfg : Side → LocalConfig) (a : Side → Agreed)
    (iss : Side → UInt32) (out : Nat → Prop) (others : Prop) (log : List (Side × Entry M)) : Prop where
  ends : ∀ e, EndOk (net e) (cfg e) (a e) (part e log)
  /-- `iss e` is the number that `e` chooses for its SYN. -/
  chosen : ∀ e s, (sndState (a e) (proj (part e log))).iss = some s → s = iss e
  /-- A segment that an end processes is one that the other end sent before, and that went out, and since then no end had more than
  `mostOnWire` octets on the wire, or sent more than so many new ones. Or it is of another connection. -/
  came : ∀ before e x m after, log = before ++ (e, .received x m) :: after → x.d.action = .process →
    (∃ old y n new, before = old ++ (e.other, .sent y n) :: new ∧ out old.length ∧ y.seg = x.seg ∧
      ∀ d, onWire out before d (old.length + 1) ≤ mostOnWire ∨
        sentNew (a d) (part d before) ≤ sentNew (a d) (part d old) + mostOnWire) ∨
    others ∧ Foreign a iss e (part e before) (part e log) (part e.other log)
      (∃ old new, before = old ++ new ∧ part e.other old = [] ∧ onWire out before e old.length ≤ mostOnWire)
      (∀ y m, (e.other, .received y m) ∉ after) x.seg
  /-- Where an ACK of another connection may come, a keep-alive has no octet: such an ACK may be for an octet that the other end never
  took, and the octet of a keep-alive stands at that place. No rule; RFC 9293 3.8.4 allows the octet. -/
  quiet : others → ∀ e before x m after, part e log = before ++ .sent x m :: after →
    keepAliveForm (sndState (a e) (proj before)) x.seg = true → x.seg.data = []

variable {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed} {iss : Side → UInt32}
  {out : Nat → Prop} {others : Prop} {log before after : List (Side × Entry M)} {e : Side}

theorem part_append (e : Side) (before after : List (Side × Entry M)) :
    part e (before ++ after) = part e before ++ part e after := List.filterMap_append

theorem part_at (e : Side) (x : Entry M) (before after : List (Side × Entry M)) :
    part e (before ++ (e, x) :: after) = part e before ++ x :: part e after := by
  simp [part]

/-- An entry of one end is an entry of the joint log. -/
theorem part_split {before after : List (Entry M)} {x : Entry M} (split : part e log = before ++ x :: after) :
    ∃ b a, log = b ++ (e, x) :: a ∧ part e b = before := by
  obtain ⟨front, rest, rfl, front_, rest_⟩ := List.filterMap_eq_append_iff.mp split
  obtain ⟨skip, y, back, rfl, none_, here, -⟩ := List.filterMap_eq_cons_iff.mp rest_
  obtain ⟨e', x'⟩ := y
  obtain ⟨rfl, rfl⟩ : e' = e ∧ x' = x := by simpa using here
  refine ⟨front ++ skip, back, by simp, ?_⟩
  rw [part_append, ← front_, part, part, List.filterMap_eq_nil_iff.mpr none_, List.append_nil]

theorem Pair.prefix (pair : Pair net cfg a iss out others (before ++ after)) : Pair net cfg a iss out others before where
  ends e := EndOk.prefix (more := part e after) (part_append e before after ▸ pair.ends e)
  chosen e s is := pair.chosen e s (by rw [part_append, proj_append]; exact iss_append is _)
  came first e x m rest split process := (pair.came first e x m (rest ++ after) (by simp [split]) process).imp_right <| .imp_right fun foreign =>
    foreign.imp (part_append e before after ▸ reached_mono _ _ _) (part_append e.other before after ▸ sentNew_mono _ _ _) id
      fun none_ y m there => none_ y m (List.mem_append_left _ there)
  quiet allowed e first x m rest split := pair.quiet allowed e first x m (rest ++ part e after) (by rw [part_append, split]; simp)

/-- A segment that is processed is no reset. -/
theorem EndOk.not_reset {net : Network} {cfg : LocalConfig} {a : Agreed} {b c : List (Entry M)} {r : Rx} {m : RecvMore}
    (ok : EndOk net cfg a (b ++ .received r m :: c)) (process : r.d.action = .process) : r.seg.header.flags.rst = false := by
  have events := (EndOk.prefix (tr := b ++ [.received r m]) (more := c) (by simpa using ok)).events
  rw [proj_snoc] at events
  exact processed_not_rst (allOk_snoc events).2.2.2.2.2.2.2 process

/-- The two sequence spaces are one: the SYN that `e` took has the ISS of the other end, if anything came in order after it. -/
theorem Pair.syn (pair : Pair net cfg a iss out others log) {peer : Rx} (syn : peerSyn (proj (part e log)) = some peer) :
    Opens (a e) (part e log) (iss e.other) peer.seg := by
  obtain ⟨b, m, c, split⟩ := (pair.ends e).came_at (List.mem_of_find?_eq_some syn)
  have is := List.find?_some syn
  simp only [Bool.and_eq_true, beq_iff_eq, Segment.isSyn] at is
  obtain ⟨before, after, rfl, -⟩ := part_split split
  obtain ⟨old, y, n, new, rfl, -, same, -⟩ | ⟨-, foreign⟩ := pair.came before e peer m after rfl is.2
  · refine .inl (same ▸ pair.chosen e.other _ (syn_seq_iss _ (pair.ends _).events y ?_ (same ▸ is.1)))
    simp [part, proj, txs, Entry.event?, Event.tx?]
  · exact foreign.syn is.1

theorem Pair.syn_of_reached (pair : Pair net cfg a iss out others log) {peer : Rx} (syn : peerSyn (proj (part e log)) = some peer)
    (some_ : 0 < reached (a e) (part e log)) : peer.seg.header.seq = iss e.other :=
  (pair.syn syn).resolve_right fun none_ => some_.ne' none_.2

/-- An end that sent an octet or a FIN has the ISS that the other end knows. -/
theorem Pair.iss_of_sent (pair : Pair net cfg a iss out others log) {b c : List (Entry M)} {y : Tx} {n : SendMore}
    (split : part e log = b ++ .sent y n :: c) (reset : y.seg.header.flags.rst = false)
    (stream : y.seg.data ≠ [] ∨ y.seg.header.flags.fin = true) : (sndState (a e) (proj (part e log))).iss = some (iss e) := by
  obtain ⟨s, is⟩ := (split ▸ pair.ends e).chosen reset stream
  rw [← split] at is
  exact pair.chosen e s is ▸ is

end TcpProtoSpec.TwoEnds
