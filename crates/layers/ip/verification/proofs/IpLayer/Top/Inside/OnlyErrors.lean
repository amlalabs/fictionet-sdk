import IpLayer.Lemmas.Queue.Begun
import IpLayer.Top.Inside.ErrorAbout
import IpLayer.Top.OwedWithout

/-! # The host owes itself only errors about UDP datagrams of its own

`OnlyErrors`: every message owed that is for the host itself, and has not begun to leave, is an ICMP error about a UDP datagram,
from an address of the host (`SelfError`). Such a message goes up to UDP when it arrives, and the host owes nothing for it. -/

open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {t : Nat} {f : StackBoundary.Frame}

/-- `b` is a whole UDP datagram, without IPv4 options or IPv6 extension headers. -/
def PlainUdp (b : List UInt8) : Prop := Simple4 b ∧ v4Protocol b = 17 ∨ Simple6 b 17

/-- `f` is an ICMP error about a UDP datagram, from an address of the host. -/
structure SelfError (c₀ : Config) (st : IpEvolvedState) (t : Nat) (f : StackBoundary.Frame) : Prop where
  back : st.ToSelf c₀ t (frameKey f).source
  about : ErrorAbout 17 f.bytes

/-- What the host owes itself is such errors. -/
def OnlyErrors (c₀ : Config) (st : IpEvolvedState) (t : Nat) : Prop :=
  ∀ f ∈ st.q.owed.dropWhile laterFragment, st.ToSelf c₀ t (frameKey f).destination → SelfError c₀ st t f

/-- That stays while only such errors come to what is owed. -/
theorem OnlyErrors.of (errs : OnlyErrors c₀ st t) (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address)
    (owed : ∀ f ∈ st'.q.owed.dropWhile laterFragment, f ∈ st.q.owed.dropWhile laterFragment ∨ SelfError c₀ st t f) :
    OnlyErrors c₀ st' t := fun f there self =>
  have ⟨back, about⟩ := (owed f there).elim (errs f · (same.mp self)) id
  ⟨same.mpr back, about⟩

theorem OnlyErrors.owe (errs : OnlyErrors c₀ st t) (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address)
    {owe : List StackBoundary.Frame} (owed : st'.q.owed = st.q.owed ++ owe) (errors : ∀ f ∈ owe, SelfError c₀ st t f) :
    OnlyErrors c₀ st' t :=
  errs.of same fun f there => by
    rw [owed, List.dropWhile_append] at there
    split at there
    · exact .inr (errors f ((List.dropWhile_sublist _).subset there))
    · exact (List.mem_append.mp there).imp id (errors f)

theorem OnlyErrors.still (errs : OnlyErrors c₀ st t) (same : ∀ {address}, st'.ToSelf c₀ t address ↔ st.ToSelf c₀ t address)
    (owed : st'.q.owed = st.q.owed) : OnlyErrors c₀ st' t := errs.of same fun _ there => .inl (owed ▸ there)

/-- An error that names a transport is whole. -/
private theorem ErrorAbout.no_fragment {n : Nat} {m : OwedMessage} (about : ErrorAbout n m.first.bytes) (sound : m.Sound) :
    m.first = m.toFrame := by
  by_contra other
  have cut : m.piece ≠ 0 := fun whole => other (by rw [OwedMessage.first, ite_eq_left whole])
  have way := sound.way
  rw [ite_eq_right cut] at way
  have ⟨two, waiting, most, blocks⟩ := And.intro way.two (And.intro way.waiting (And.intro way.most way.gone8))
  rw [OwedMessage.first, ite_eq_right cut] at about
  rcases way.datagram with ⟨four, -⟩ | ⟨six, -⟩
  · simp only [OwedMessage.header, OwedMessage.longest, four, ↓reduceIte] at two waiting most
    have octets : m.fragment.bytes = fragment4 m.bytes m.gone (min m.left m.piece) := by simp [OwedMessage.fragment, four]
    have place := OwedMessage.fragment4_place m.bytes (length := min m.left m.piece) (show m.gone < 65536 by omega)
    have first := (OwedMessage.fragment4_octets m.bytes m.gone (min m.left m.piece)).1
    rw [← octets] at place first
    cases about with
    | four plain =>
      obtain ⟨last, offset⟩ := plain.whole
      rw [place.mf, decide_eq_false_iff_not] at last
      rw [place.offset_eq] at offset
      simp only [OwedMessage.left, OwedMessage.header, four, ↓reduceIte] at last
      omega
    | six plain => have := plain.formed.2.1; rw [first] at this; cases this
  · have octets : m.fragment.bytes = fragment6 m.bytes m.identification m.gone (min m.left m.piece) := by
      simp [OwedMessage.fragment, six]
    obtain ⟨first, next, -⟩ := OwedMessage.fragment6_octets m.bytes m.identification m.gone (min m.left m.piece)
    rw [← octets] at first next
    cases about with
    | four plain => cases first.symm.trans plain.first
    | six plain => cases next.symm.trans plain.next

/-- A message for the host itself that it takes in is one. -/
theorem OnlyErrors.message (errs : OnlyErrors c₀ st t) {f : StackBoundary.Frame} {left : List StackBoundary.Frame}
    (without : OwedWithout f st.q.owed left) (self : st.ToSelf c₀ t (frameKey f).destination) : SelfError c₀ st t f := by
  obtain ⟨_, m, _, rfl, start, sound, -, queue, -⟩ := without
  have there := OwedMessage.first_fresh sound (m := m) (by simp) start
  have held := sound m (by simp)
  have error := errs _ (queue ▸ there) (by rwa [held.frame_key _ (by rw [OwedMessage.frames_cons]; exact .head _)])
  rwa [error.about.no_fragment held] at error

end IpLayerTop
