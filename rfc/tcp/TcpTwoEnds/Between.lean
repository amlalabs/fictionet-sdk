import TcpTwoEnds.Pair

/-! # RCV.NXT of one end and SND.NXT of the other stay near

By induction over the joint log: an octet that comes in order was sent before, and SND.UNA moves by what the other end said it
has. So offsets with one sequence number are one offset, though a sequence number has only 32 bits. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream
open Machines.Streams (Side)

variable {M : Type} {net : Side → Network} {cfg : Side → LocalConfig} {a : Side → Agreed} {iss : Side → UInt32}
  {out : Nat → Prop} {others : Prop} {log before after : List (Side × Entry M)} {e : Side} {x : Side × Entry M} {s : UInt32} {U k : Nat}

/-- How far a sender may be ahead of what the other end has in order: a flight, and what ACKs of other connections may have
let it forget. -/
abbrev lead : Nat := flight + 2 + flight

/-- The offset `U` is no further than what `e` has acknowledged, or an ACK of another connection moved it, near the start. -/
def Behind (others : Prop) (a : Side → Agreed) (e : Side) (log : List (Side × Entry M)) (U : Nat) : Prop :=
  U ≤ 1 + reached (a e) (part e log) ∨ others ∧ U ≤ flight + 2

theorem Behind.near (behind : Behind others a e log U) : U ≤ 1 + reached (a e) (part e log) ∨ U ≤ flight + 2 :=
  behind.imp_right And.right

theorem Behind.mono (behind : Behind others a e before U) : Behind others a e (before ++ after) U :=
  behind.imp_left fun near => near.trans (Nat.add_le_add_left (part_append e before after ▸ reached_mono _ _ _) 1)

/-- SND.UNA of the sender is where `e` says that it stands. -/
def Acked (others : Prop) (a : Side → Agreed) (e : Side) (log : List (Side × Entry M)) : Prop :=
  ∀ s, (sndState (a e.other) (proj (part e.other log))).iss = some s → ∃ U, Stands (a e.other) (part e.other log) s U ∧ Behind others a e log U

/-- What the induction keeps, for the octets that go to `e`. -/
structure Between (a : Side → Agreed) (out : Nat → Prop) (e : Side) (log : List (Side × Entry M)) : Prop where
  sent : passed (a e) (part e log) ≤ sentNew (a e.other) (part e.other log)
  wire : ∀ old new, log = old ++ new →
    passed (a e) (part e log) ≤ sentNew (a e.other) (part e.other old) + onWire out log e.other old.length

/-- `e` takes a segment in this part of the log. -/
def Takes (e : Side) (log : List (Side × Entry M)) : Prop := ∃ y m, (e, .received y m) ∈ log

/-- The octet `k` of the stream of `d`, whose ISS is `s`, went out as octet `i` of the segment at the place `p`. -/
def WentAs (a : Side → Agreed) (out : Nat → Prop) (d : Side) (s : UInt32) (log : List (Side × Entry M)) (k p i : Nat) : Prop :=
  ∃ old y n new, log = old ++ (d, .sent y n) :: new ∧ p = old.length ∧ out p ∧ i < y.seg.data.length ∧
    y.seg.firstDataSeq + UInt32.ofNat i = s + 1 + UInt32.ofNat k ∧ k < sentNew (a d) (part d (old ++ [(d, .sent y n)])) ∧
    sentNew (a d) (part d old) ≤ k + flight + 2 ^ 16

/-- One octet of a segment is one octet of the stream. -/
theorem WentAs.one {d : Side} {k' p i : Nat} (ok : EndOk (net d) (cfg d) (a d) (part d log)) (here : WentAs a out d s log k p i)
    (there : WentAs a out d s log k' p i) : k = k' := by
  obtain ⟨old, y, n, new, rfl, rfl, -, -, is, high, low⟩ := here
  obtain ⟨old', y', n', new', same, long, -, -, is', high', low'⟩ := there
  obtain ⟨rfl, tail⟩ := List.append_inj same long
  cases tail
  have most := (EndOk.prefix (more := part d new) (by simpa [part] using ok) :
    EndOk (net d) (cfg d) (a d) (part d old ++ [.sent y n])).sentNew_step
  rw [part_at, show part d ([] : List (Side × Entry M)) = [] from rfl] at high high'
  simp only [flight] at low low'
  exact same_of_near (is.symm.trans is') (by omega) (by omega)

/-- A sender is at most `lead` ahead. -/
theorem Acked.ahead (acked : Acked others a e log) (ok : EndOk (net e.other) (cfg e.other) (a e.other) (part e.other log)) :
    sentNew (a e.other) (part e.other log) ≤ passed (a e) (part e log) + lead := by
  obtain ⟨-, -, none_⟩ | ⟨s, -, iss, -⟩ := ok.sequence
  · omega
  · obtain ⟨U, has, behind⟩ := acked s iss
    have behind := behind.near
    have span := has.span
    have := Bool.toNat_le (peerFinSeq (a e) (proj (part e log))).isSome
    simp only [reached, lead, flight] at behind span ⊢
    omega

/-- A segment `r` that `e` processes, after `b`, and that has the place `k` in what comes in order, is the segment `y` that the other end
sent after `old`, and what `e` had in order then is near what was sent with `y`. SND.UNA of the other end stood then no further than
`e` has come, if no ACK of another connection moved it. -/
theorem Pair.source (pair : Pair net cfg a iss out others log)
    (shorter : ∀ before x after, log = before ++ x :: after → Between a out e before ∧ (Takes e (x :: after) → Acked others a e before))
    {b c : List (Entry M)} {r : Rx} {m : RecvMore} (split : part e log = b ++ .received r m :: c) (process : r.d.action = .process)
    (stream : r.seg.data ≠ [] ∨ r.seg.header.flags.fin = true) (still : (peerFinSeq (a e) (proj b)).isSome = false)
    {i k : Nat} (inside : i ≤ r.seg.data.length) (place : r.seg.firstDataSeq + UInt32.ofNat i = iss e.other + 1 + UInt32.ofNat k)
    (low : passed (a e) b ≤ k) (high : k < passed (a e) b + 2 ^ 30) (sent_ : k ≤ sentNew (a e.other) (part e.other log))
    (comes : k < reached (a e) (part e log)) :
    ∃ old y n new rest, log = old ++ (e.other, .sent y n) :: new ∧ part e.other log = part e.other old ++ .sent y n :: rest ∧
      out old.length ∧ y.seg = r.seg ∧
      passed (a e) b ≤ sentNew (a e.other) (part e.other old ++ [.sent y n]) + mostOnWire ∧
      sentNew (a e.other) (part e.other old ++ [.sent y n]) ≤ passed (a e) b + lead ∧
      ∀ s, (sndState (a e.other) (proj (part e.other old))).iss = some s →
        ∃ U, Stands (a e.other) (part e.other old) s U ∧ (U ≤ 1 + reached (a e) b ∨ others ∧ U ≤ flight + 2) := by
  obtain ⟨before, after, rfl, rfl⟩ := part_split split
  obtain ⟨between, acked⟩ := shorter _ _ after rfl
  obtain ⟨old, y, n, new, rfl, went, same, young⟩ | ⟨-, foreign⟩ := pair.came before e r m after rfl process
  · have ahead := (acked ⟨r, m, List.mem_cons_self ..⟩).ahead (net := net) (cfg := cfg) (pair.prefix.ends e.other)
    have wire := between.wire (old ++ [(e.other, .sent y n)]) new (by simp)
    have upTo := sentNew_mono (a e.other) (part e.other old ++ [.sent y n]) (part e.other new)
    rw [List.append_assoc, List.singleton_append, ← part_at] at upTo
    rw [List.length_append, List.length_singleton, part_at, show part e.other ([] : List (Side × Entry M)) = [] from rfl] at wire
    exact ⟨old, y, n, new ++ (e, .received r m) :: after, _, by simp, by rw [List.append_assoc, List.cons_append, part_at], went, same,
      (young e.other).elim (fun few => wire.trans (Nat.add_le_add_left few _)) fun few =>
        between.sent.trans (few.trans (Nat.add_le_add_right (sentNew_mono (a e.other) (part e.other old) [.sent y n]) _)),
      upTo.trans ahead, fun s known =>
        ((shorter old (e.other, .sent y n) (new ++ (e, .received r m) :: after) (by simp)).2 ⟨r, m, by simp⟩ s known).imp fun U =>
          And.imp_right fun behind => behind.mono (after := (e.other, .sent y n) :: new)⟩
  · obtain done | far := foreign.stream stream
    · rw [still] at done; cases done
    · obtain far | never := far i k inside place low high
      · exact absurd far (Nat.not_lt.mpr sent_)
      · exact absurd comes (Nat.not_lt.mpr never)

/-- The octet `k` that came in order at `e` is the octet `k` that the other end wrote, and it went out. -/
theorem Pair.octet_at (pair : Pair net cfg a iss out others log)
    (shorter : ∀ before x after, log = before ++ x :: after → Between a out e before ∧ (Takes e (x :: after) → Acked others a e before))
    (here : k < passed (a e) (part e log)) (sent_ : k ≤ sentNew (a e.other) (part e.other log)) :
    ∃ v p i, (peerOctets (a e) (proj (part e log)))[k]? = some (some v) ∧ (sendStream (part e.other log))[k]? = some v ∧
      WentAs a out e.other (iss e.other) log k p i := by
  obtain ⟨peer, b, r, m, c, i, syn, split, taken, inside, place, value, low, high⟩ := octet_from (pair.ends e) here
  have process : r.d.action = .process := by simp [Rx.taken] at taken; exact taken.2
  have reset := (split ▸ pair.ends e).not_reset process
  have some_ : r.seg.data ≠ [] := List.ne_nil_of_length_pos (by omega)
  have still : (peerFinSeq (a e) (proj b)).isSome = false := by
    by_contra done
    rw [split, passed, (passed_after_fin (Bool.eq_true_of_not_eq_false done)).1] at here
    exact absurd (here.trans_le low) (Nat.lt_irrefl _)
  rw [pair.syn_of_reached syn (by simp only [reached]; omega)] at place
  obtain ⟨old, y, n, new, rest, is, whole, went, same, behind, ahead, acked⟩ :=
    pair.source shorter split process (.inl some_) still inside.le place low high sent_ (Nat.lt_add_right _ here)
  have ok := whole ▸ pair.ends e.other
  have most := ok.sent.2.1.sentNew_step
  have stream : streamSend (a e.other) (proj (part e.other old)) y.seg = true := by
    cases keep : keepAliveForm (sndState (a e.other) (proj (part e.other old))) y.seg
    · rw [streamSend, keep, same, reset]; rfl
    · by_cases allowed : others
      · rw [← same, pair.quiet allowed e.other _ y n _ whole keep] at inside; exact absurd inside (Nat.not_lt_zero _)
      -- All that was sent is acknowledged, and by `e` alone: the place of the keep-alive's octet is one that `e` has passed.
      exfalso
      obtain ⟨chosen, far⟩ := keepAlive_place ok.sent.1 keep (same ▸ inside) (same ▸ place) fun s is =>
        pair.chosen e.other s (by rw [whole, proj_append]; exact iss_append is _)
      obtain ⟨U, has, stood⟩ := acked _ chosen
      have stood := stood.resolve_right fun moved => allowed moved.1
      have low' := has.span
      simp only [mostOnWire] at behind
      simp only [reached, still, Bool.toNat_false, Nat.add_zero] at stood
      have two : U = k + 2 := same_of_near (far U has) (by omega) (by omega)
      omega
  obtain ⟨k', place', wrote, below, near⟩ :=
    sent_octet_at ok (whole ▸ pair.iss_of_sent whole (same ▸ reset) (.inl (same ▸ some_))) stream (i := i) (same ▸ inside)
  simp only [lead, flight, mostOnWire] at behind ahead near
  obtain rfl : k = k' := same_of_near (place.symm.trans (same ▸ place')) (by omega) (by omega)
  refine ⟨_, old.length, i, value, ?_, old, y, n, new, is, rfl, went, same ▸ inside, same ▸ place, by rwa [part_at], near⟩
  rw [whole, List.append_cons, sendStream_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp wrote).1, wrote, same]

/-- Where SND.UNA stands after one more entry, when `e` takes a segment later. -/
theorem Pair.una_at {rest : List (Side × Entry M)} (pair : Pair net cfg a iss out others (before ++ x :: rest)) (later : Takes e rest)
    (shorter : ∀ front rest, before = front ++ rest → Between a out e front ∧ Acked others a e front) :
    Acked others a e (before ++ [x]) := by
  intro s known
  obtain ⟨d, entry⟩ := x
  obtain ⟨between, acked⟩ := shorter before [] (List.append_nil _).symm
  have upTo : Pair net cfg a iss out others (before ++ [(d, entry)]) := Pair.prefix (after := rest) (by simpa using pair)
  by_cases mine : d = e.other
  swap
  · have quiet : part e.other (before ++ [(d, entry)]) = part e.other before := by simp [part, mine]
    rw [quiet] at known ⊢
    exact (acked s known).imp fun U => And.imp_right Behind.mono
  subst mine
  have grown : part e.other (before ++ [(e.other, entry)]) = part e.other before ++ [entry] := part_at ..
  have ok := grown ▸ upTo.ends e.other
  rw [grown] at known ⊢
  obtain ⟨U, has⟩ := ok.stands known
  have most := ok.sentNew_step
  have low := has.span
  have high := has.uLe
  have := Bool.toNat_le (ourFinSeq (proj (part e.other before ++ [entry]))).isSome
  refine ⟨U, has, ?_⟩
  obtain ⟨none_, no, -⟩ | ⟨t, -, chosen, -⟩ := ok.prefix.sequence
  · exact .inl (has.uZero ((synAcked_step none_).trans no.synAcked) ▸ Nat.zero_le _)
  obtain rfl : t = s := by rw [proj_append, iss_append chosen] at known; exact Option.some.inj known
  obtain ⟨V, had, behind⟩ := acked t chosen
  have low' := had.span
  obtain stays | ⟨r, m, rfl, process, ack, moves⟩ := una_step ok chosen
  · have high' := had.uLe
    have := Bool.toNat_le (ourFinSeq (proj (part e.other before))).isSome
    have grows := sentNew_mono (a e.other) (part e.other before) [entry]
    obtain rfl : U = V := same_of_near (s := t) (by rw [← has.una, stays, had.una]) (by omega) (by omega)
    exact behind.mono
  · have same : sentNew (a e.other) (part e.other before ++ [.received r m]) = sentNew (a e.other) (part e.other before) :=
      sentNew_snoc _ _ (.received r m)
    obtain rfl := upTo.prefix.chosen e.other t chosen
    have back : e.other.other = e := by cases e <;> rfl
    have := Bool.toNat_le (peerFinSeq (a e) (proj (part e before))).isSome
    have near := behind.near
    unfold reached at near
    obtain ⟨old, y, n, new, was, -, is, young⟩ | ⟨allowed, foreign⟩ := pair.came before e.other r m rest rfl process
    · rw [back] at was
      subst was
      have okThere := part_at e _ old new ▸ (upTo.prefix.ends e)
      obtain ⟨peer, syn, next⟩ := ack_is_next okThere (is ▸ ack) (is ▸ ok.not_reset process)
      have opens := upTo.prefix.prefix.syn syn
      obtain ⟨⟨arrived, -⟩, acked_⟩ := shorter old _ rfl
      have ahead := acked_.ahead (net := net) (cfg := cfg) (upTo.prefix.prefix.ends e.other)
      have wire := between.wire (old ++ [(e, .sent y n)]) new (by simp)
      have quiet : part e.other (old ++ [(e, .sent y n)]) = part e.other old := by cases e <;> simp [part, Side.other]
      rw [List.length_append, List.length_singleton, quiet] at wire
      have young := (young e.other).elim (fun few => wire.trans (Nat.add_le_add_left few _)) between.sent.trans
      have grows := sentNew_mono (a e.other) (part e.other old) (part e.other ((e, .sent y n) :: new))
      rw [← part_append] at grows
      have := Bool.toNat_le (peerFinSeq (a e) (proj (part e old))).isSome
      simp only [lead, flight, mostOnWire] at ahead near young
      obtain peers | ⟨peers, nothing⟩ := opens
      swap
      · unfold reached at nothing
        have : U = 0 := same_of_near (s := iss e.other) (by rw [← has.una, moves, ← is, next, peers, nothing]) (by omega) (by omega)
        exact .inl (by omega)
      have : U = 1 + (passed (a e) (part e old) + (peerFinSeq (a e) (proj (part e old))).isSome.toNat) :=
        same_of_near (s := iss e.other) (by rw [← has.una, moves, ← is, next, peers, pos_one]) (by omega) (by omega)
      rw [List.append_assoc]
      exact Behind.mono (.inl this.le)
    · obtain ⟨⟨old, new, rfl, none_, young⟩, k, most_, is⟩ | none_ := foreign.ack ack
      · have ahead := (shorter old new rfl).2.ahead (net := net) (cfg := cfg) (upTo.prefix.prefix.ends e.other)
        rw [back] at none_
        rw [passed, none_] at ahead
        have wire := between.wire old new rfl
        simp only [lead, flight, mostOnWire, show (peerOctets (a e) (proj ([] : List (Entry M)))).length = 0 from rfl]
          at ahead near young most_
        have : U = 1 + k := same_of_near (s := iss e.other) (by rw [← has.una, moves, is, pos_one]) (by omega) (by omega)
        exact .inr ⟨allowed, by simp only [flight]; omega⟩
      · obtain ⟨y, m, there⟩ := later
        cases e <;> exact absurd there (none_ y m)

theorem Pair.between_acked {rest : List (Side × Entry M)} (pair : Pair net cfg a iss out others (log ++ rest)) (e : Side) :
    Between a out e log ∧ (Takes e rest → Acked others a e log) := by
  induction size : log.length using Nat.strong_induction_on generalizing log rest with
  | _ size ih =>
    subst size
    have shorter (before x after) (split : log = before ++ x :: after) (rest : List (Side × Entry M))
        (pair : Pair net cfg a iss out others (log ++ rest)) :
        Between a out e before ∧ (Takes e (x :: after ++ rest) → Acked others a e before) :=
      ih _ (by simp [split]) (by simpa [split] using pair) rfl
    have alone (before x after) (split : log = before ++ x :: after) := by simpa using shorter before x after split [] (by simpa using pair.prefix)
    have sent : passed (a e) (part e log) ≤ sentNew (a e.other) (part e.other log) := by
      by_contra more
      obtain ⟨-, -, -, -, -, old, y, n, new, rfl, -, -, -, -, sent, -⟩ := pair.prefix.octet_at alone (Nat.lt_of_not_le more) le_rfl
      have grows := sentNew_mono (a e.other) (part e.other (old ++ [(e.other, .sent y n)])) (part e.other new)
      rw [← part_append, List.append_assoc, List.singleton_append] at grows
      omega
    refine ⟨⟨sent, fun old new split => ?_⟩, fun later => ?_⟩
    · refine le_onWire (WentAs a out e.other (iss e.other) log) (fun k low high => ?_) fun k k' p i here there =>
        here.one (pair.prefix.ends e.other) there
      obtain ⟨-, p, i, -, -, went⟩ := pair.prefix.octet_at alone high (high.le.trans sent)
      refine ⟨p, i, ?_, ?_, ?_, went⟩ <;> obtain ⟨front, y, n, back, whole, rfl, out_, inside, -, sent, -⟩ := went
      · by_contra early
        obtain ⟨rest, is⟩ : front ++ [(e.other, .sent y n)] <+: old :=
          List.prefix_of_prefix_length_le (l₃ := log) ⟨back, by simp [whole]⟩ ⟨new, split.symm⟩ (by simp; omega)
        have grows := sentNew_mono (a e.other) (part e.other (front ++ [(e.other, .sent y n)])) (part e.other rest)
        rw [← part_append, is] at grows
        omega
      · exact out_
      · simpa [octetsAt, whole] using inside
    · obtain rfl | ⟨before, x, rfl⟩ := List.eq_nil_or_concat log
      · intro s known
        cases known
      · rw [List.concat_eq_append] at *
        obtain ⟨y, m, there⟩ := later
        refine Pair.una_at (by simpa using pair) ⟨y, m, there⟩ fun front more split => ?_
        exact (ih _ (by simp [split]) (rest := more ++ x :: rest) (by simpa [split] using pair) rfl).imp_right (· ⟨y, m, by simp [there]⟩)

theorem Pair.between (pair : Pair net cfg a iss out others log) (e : Side) : Between a out e log :=
  (Pair.between_acked (rest := []) (by simpa using pair) e).1

end TcpProtoSpec.TwoEnds
