import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Queue.Begun
import IpLayer.Top.Error4.Key
import IpLayer.Top.Form.Draws4
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.TakenStep
import RfcFormIpHostDraws4Places

/-! # A datagram owed starts with its first fragment

`IsDatagram.first`: the first of its frames is no later fragment and names the path of the datagram. So `InsideMove.each` reads of
the datagram what holds of its frames, and `InsideMove.place` finds its place among those of the messages owed. -/

open Aeneas.Std
open fictionet_layer_ip
open IpLayerHost IpLayerOwedSource
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The octets are an IPv4 packet. -/
def Packet4 (b : List UInt8) : Prop := 20 ≤ b.length ∧ byteAt b 0 / 16 = 4

/-- The octets are an IPv6 packet. -/
def Packet6 (b : List UInt8) : Prop := 40 ≤ b.length ∧ byteAt b 0 / 16 = 6

/-- The frame `g` is the first fragment of the datagram `f`, or `f` itself. -/
structure StartsDatagram (f g : StackBoundary.Frame) : Prop where
  first : laterFragment g = false
  key : frameKey g = frameKey f
  four : Packet4 g.bytes → Packet4 f.bytes
  six : Packet6 g.bytes → Packet6 f.bytes
  protocol : Packet4 g.bytes → v4Protocol g.bytes = v4Protocol f.bytes

variable {cfg : HostConfig} {f : StackBoundary.Frame} {frames : List StackBoundary.Frame}

/-- **A datagram owed starts with its first fragment.** -/
theorem IsDatagram.first (datagram : IsDatagram cfg f frames) : ∃ g rest, frames = g :: rest ∧ StartsDatagram f g := by
  obtain ⟨whole, rfl | ⟨limit, d, carries, reply⟩ | ⟨-, limit, ident, reply⟩⟩ := datagram
  · refine ⟨f, [], rfl, ?_, rfl, id, id, fun _ => rfl⟩
    unfold laterFragment
    split at whole <;> rename_i six <;> simp only [six, Bool.false_eq_true, ↓reduceIte]
    · simp [whole]
    · simp [whole.2]
  · have formed := (encodes4_source carries.1).1
    rw [frameKey4 formed.2.1] at whole
    have none_ := (meaning4_reads carries.1.fields.meaning).2.2.2.2.1.trans whole.2
    have starts {g : StackBoundary.Frame} {e : Ipv4Datagram} (carried : Carries4 e g) (offset : e.header.fragmentOffset.toNat = 0)
        (key : Whole.key4Datagram e = Whole.key4Datagram d) (protocol : e.header.protocol = d.header.protocol) : StartsDatagram f
            g := by
      have made := (encodes4_source carried.1).1
      have same : frameKey g = frameKey f := by
        rw [frameKey4 made.2.1, frameKey4 formed.2.1, key4_of_carries4 carried, key4_of_carries4 carries, key]
      refine ⟨?_, same, fun _ => ⟨formed.1, formed.2.1⟩, fun six => absurd (made.2.1.symm.trans six.2) (by decide), fun _ => ?_⟩
      swap
      · rw [← (meaning4_kind carried.1.2.2.2.2).1, protocol, (meaning4_kind carries.1.2.2.2.2).1]
      rw [laterFragment, frameKey4 made.2.1]
      simp [Whole.key4, ← (meaning4_reads carried.1.fields.meaning).2.2.2.2.1, offset]
    rcases reply with ⟨g, rfl, carried, -⟩ | ⟨-, dgs, ⟨-, some_, -, -, -, each⟩, count, fits⟩
    · exact ⟨g, [], rfl, starts carried none_ rfl rfl⟩
    · obtain ⟨e, more, rfl⟩ := List.exists_cons_of_ne_nil some_
      obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one count
      obtain ⟨-, -, -, offset, -, -, -, -, tos, -, -, -, -, protocol, src, dst, -⟩ := each 0 e rfl
      refine ⟨g, rest, rfl, starts (fits (e, g) (.head _)).1 (by simpa [none_] using offset) ?_ protocol⟩
      rw [Whole.key4Datagram, Whole.key4Datagram, tos, src, dst]
  · rcases reply with ⟨-, g, rfl, bytes, -⟩ | ⟨_, _, _, pkts, -, split, fragments, count, each⟩
    · have key : frameKey g = frameKey f := by unfold frameKey; rw [bytes]
      refine ⟨g, [], rfl, ?_, key, bytes ▸ id, bytes ▸ id, fun _ => by rw [bytes]⟩
      rw [laterFragment, key, bytes]
      split at whole <;> rename_i six <;> simp only [six, Bool.false_eq_true, ↓reduceIte]
      · simp [whole]
      · simp [whole.2]
    · have ⟨_, encodes, _⟩ := split
      have packet : Packet6 f.bytes := ⟨Witness.encodes6_len encodes, encodes6_version encodes⟩
      have some_ : 0 < pkts.length := by obtain ⟨_, two, same, -⟩ := fragments; omega
      obtain ⟨p, more, rfl⟩ := List.exists_cons_of_length_pos some_
      obtain ⟨g, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one count
      obtain rfl : g.bytes = p := (each (p, g) (.head _)).1
      obtain ⟨long, version, source, destination, traffic⟩ := fragment6_source split fragments g.bytes (.head _)
      have made : byteAt g.bytes 0 / 16 = 6 := by rw [version]; exact packet.2
      have key : frameKey g = frameKey f := by
        rw [frameKey6 long made, frameKey6 packet.1 packet.2, Whole.key6, Whole.key6, source, destination, traffic]
      rw [frameKey6 packet.1 packet.2] at whole
      have none_ (four : Packet4 g.bytes) : False := absurd (made.symm.trans four.2) (by decide)
      refine ⟨g, rest, rfl, ?_, key, fun four => (none_ four).elim, fun _ => packet, fun four => (none_ four).elim⟩
      rw [laterFragment, frameKey6 long made]
      rcases fragment6_starts split fragments rfl whole with other | none_
      · simp [Whole.key6, show v6NextHeader g.bytes ≠ 44 from other]
      · simp [Whole.key6, none_]

variable {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} {start : InsideStart}
  {q : Whole.State}

/-- What holds of each message owed, and of a datagram for its own destination when it holds of its first frame, holds of those the
step is from. -/
theorem InsideMove.each {P : StackBoundary.Frame → Prop} (move : InsideMove c₀ st now ev taken start q)
    (itself : ∀ {f g}, StartsDatagram f g → P g → P { f with nextHop := (frameKey f).destination }) (all : ∀ f ∈ st.q.owed, P f) :
    ∀ f ∈ start.owed ++ start.behind, P f := by
  obtain ⟨same, none_⟩ | ⟨-, older, f, frames, newer, queue, datagram, same, behind⟩ := move.first.cases
  · simpa [same, none_] using all
  · obtain ⟨g, rest, rfl, starts⟩ := datagram.first
    rw [queue, List.forall_mem_append, List.forall_mem_append] at all
    rw [same, behind, List.singleton_append]
    exact List.forall_mem_cons.mpr ⟨itself starts (all.1.2 g (.head _)), List.forall_mem_append.mpr ⟨all.1.1, all.2⟩⟩

/-- A search that passes over those at the front that are `later`, and then over those that are `other`, finds `g`. -/
private theorem found_length {α : Type} {later other : α → Bool} {g : α} {more : List α} (first : later g = false)
    (found : other g = false) : ∀ {older : List α}, (∀ x ∈ older.dropWhile later, other x = true) →
      let all := older ++ g :: more
      (all.takeWhile later).length + ((all.drop (all.takeWhile later).length).takeWhile other).length = older.length
  | [], _ => by simp [first, found]
  | x :: older, others => by
    cases is : later x with
    | true =>
      have rest := found_length (more := more) first found (older := older) (by simpa [is] using others)
      simp only [List.cons_append, List.takeWhile_cons, is, ↓reduceIte, List.length_cons, List.drop_succ_cons] at rest ⊢
      omega
    | false =>
      rw [List.dropWhile_cons_of_neg (by simp [is])] at others
      have passed : ((x :: older) ++ g :: more).takeWhile other = x :: older := by
        rw [List.takeWhile_append_of_pos others, List.takeWhile_cons_of_neg (by simp [found]), List.append_nil]
      rw [List.cons_append] at passed ⊢
      simp only [List.takeWhile_cons, is, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.drop_zero, Nat.zero_add]
      simpa only [List.takeWhile_cons] using congrArg List.length passed

private theorem forall₂_split {α β : Type} {R : α → β → Prop} :
    ∀ {xs ys : List α} {zs : List β}, List.Forall₂ R (xs ++ ys) zs → ∃ front back, zs = front ++ back ∧ List.Forall₂ R xs front ∧
        List.Forall₂ R ys back
  | [], _, _, all => ⟨[], _, rfl, .nil, all⟩
  | _ :: _, _, _, .cons one all => by
    obtain ⟨front, back, rfl, first, last⟩ := forall₂_split all
    exact ⟨_ :: front, back, rfl, .cons one first, last⟩

open Classical in
/-- **The message that leaves inside has its place among those that wait**: the place `w` of its first frame comes to the front, the
places `mid` of its other fragments go, and the messages that stay keep theirs. -/
theorem InsideMove.place {a : Draws4} {t : Nat} (move : InsideMove c₀ st now (.out t f) taken start q)
    (places : Places4 ipChoices st.q a) (left : st'.q.owed = q.owed ++ start.behind) :
    ∃ before w mid after, a.waiting = before ++ w :: (mid ++ after) ∧
      st.insideFirst c₀ now st' a = { a with waiting := w :: (before ++ after) } ∧
      List.Forall₂ (Placed4 ipChoices a.drawn) (q.owed ++ start.behind) (before ++ after) := by
  have self : st.ToSelf c₀ now (frameKey f).destination := move.self _ _ rfl
  obtain ⟨older, _, _, newer, queue, datagram, others, is, behind_⟩ := move.first
  obtain ⟨g, rest, rfl, starts⟩ := datagram.first
  obtain ⟨rfl, none_⟩ := List.cons.inj ((congrArg State.owed is).symm.trans
      (takenStep_out_owed (q := { start.state st.q with sent4 := [] }) move.step))
  unfold Places4 at places
  rw [queue, List.append_assoc, List.cons_append] at places
  obtain ⟨before, _, waiting, first, last⟩ := forall₂_split places
  obtain ⟨w, _, -, behind, rfl⟩ := List.forall₂_cons_left_iff.mp last
  obtain ⟨mid, after, rfl, middle, last⟩ := forall₂_split behind
  rw [← none_, behind_, List.nil_append] at left ⊢
  refine ⟨before, w, mid, after, waiting, ?_, forall₂_append' first last⟩
  have count := found_length (other := fun f => decide (¬ st.ToSelf c₀ now (frameKey f).destination))
    (more := rest ++ newer) starts.first (by rw [starts.key]; simpa [frameKey] using self) (by simpa using others)
  unfold IpEvolvedState.insideFirst
  rw [queue, left, List.append_assoc, List.cons_append]
  dsimp only at count ⊢
  have size : (older ++ g :: (rest ++ newer)).length - (older ++ newer).length = mid.length + 1 := by
    simp only [List.length_append, List.length_cons, ← middle.length_eq]; omega
  have at_ : older.length = before.length := first.length_eq
  rw [size, waiting, count, at_]
  simp [List.drop_append]

end IpLayerTop
