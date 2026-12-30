import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Top.Error4.Key
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.Follows
import RfcFormIpHostOwedFirst

/-! # The fragments of one datagram stand one behind the other

A reply is owed as one frame, or as its fragments in their order (`Reply4.follows`, `Reply6.follows`). Nothing of a datagram stands
behind its last frame (`IsDatagram.last_part`). -/

open IpLayerHost IpLayerOwedSource IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {owe : List StackBoundary.Frame} {last : Option StackBoundary.Frame} {f g : StackBoundary.Frame} {d e : Ipv4Datagram}

/-- What the octets of a frame say of the datagram they carry. -/
private structure Shows (d : Ipv4Datagram) (f : StackBoundary.Frame) : Prop where
  path : frameKey f = key4Datagram d
  datagram : Host.key4 f.bytes = .v4 (natBytes 4 d.header.src.toNat) (natBytes 4 d.header.dst.toNat) d.header.protocol.toNat
    d.header.identification.toNat
  more : v4MF f.bytes = d.header.mf

private theorem shows (carries : Carries4 d f) : Shows d f := by
  have meaning := carries.1.fields.meaning
  obtain ⟨-, source, destination, more, -⟩ := meaning4_reads meaning
  refine ⟨(frameKey4 (encodes4_source carries.1).1.2.1).trans (key4_of_carries4 carries), ?_, more.symm⟩
  rw [Host.key4, source, destination]
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · split at meaning
    · cases meaning
      have protocol : v4Protocol f.bytes < 2 ^ 8 := Ipv4Encode.byteAt_lt f.bytes 9
      have identification : v4Identification f.bytes < 2 ^ 16 := beNat_lt f.bytes 4 2
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt protocol, Nat.mod_eq_of_lt identification]
    · cases meaning
  · cases meaning

private theorem follows_of_places (before : ∀ f ∈ owe.head?, laterFragment f = true → ∃ g, last = some g ∧ NextPart g f)
    (each : ∀ (i : Nat) g f, owe[i]? = some g → owe[i + 1]? = some f → laterFragment f = true → NextPart g f) : Follows NextPart
        last owe := by
  induction owe generalizing last with
  | nil => trivial
  | cons f rest ih =>
    exact ⟨before f rfl, ih (fun h is later => ⟨f, rfl, each 0 f h rfl (by simpa [List.head?_eq_getElem?] using is) later⟩)
      fun i => each (i + 1)⟩

/-- **An IPv4 reply is owed with each fragment behind the one before it**, the first behind none. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Reply4.follows (reply : Reply4 owe) : Follows NextPart none owe := by
  refine follows_of_places (fun f is later => absurd later (by simp [reply.first f is])) fun i g f here next _ => ?_
  obtain rfl | ⟨limit, out, ⟨_, rfl, -⟩ | ⟨-, dgs, ⟨-, -, -, -, -, all⟩, count, each⟩, -⟩ := reply
  · cases here
  · cases next
  have carried {i : Nat} {f : StackBoundary.Frame} (is : owe[i]? = some f) : ∃ d, dgs[i]? = some d ∧ Shows d f := by
    have inside := (List.getElem?_eq_some_iff.mp is).1
    have there : dgs[i]? = some dgs[i] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, there, shows (each (_, f) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there, is⟩))).1⟩
  obtain ⟨d, at_, one⟩ := carried here
  obtain ⟨e, at', two⟩ := carried next
  obtain ⟨-, -, -, -, more, -, -, -, tos, id, -, -, -, protocol, src, dst, -⟩ := all i d at_
  obtain ⟨-, -, -, -, -, -, -, -, tos', id', -, -, -, protocol', src', dst', -⟩ := all (i + 1) e at'
  exact {
    path := by rw [two.path, one.path, key4Datagram, key4Datagram, tos, src, dst, tos', src', dst']
    datagram := by
      simp only [IpLayerQueue.datagramOf, two.path, one.path, key4Datagram, Bool.false_eq_true, ↓reduceIte]
      rw [two.datagram, one.datagram, id, protocol, src, dst, id', protocol', src', dst']
    more := by
      simp only [hasMore, one.path, key4Datagram, Bool.false_eq_true, ↓reduceIte]
      exact one.more.trans (more (List.getElem?_eq_some_iff.mp at').1).1 }

/-- The path of a message, and its protocol where that is no part of the path. -/
def wayOf (f : StackBoundary.Frame) : PathKey × Nat :=
  (frameKey f, if (frameKey f).ipv6 then 0 else v4Protocol f.bytes)

/-- The fragments of an IPv4 reply go one way. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Reply4.path (reply : Reply4 owe) : ∃ k, ∀ f ∈ owe, wayOf f = k := by
  obtain rfl | ⟨limit, out, ⟨f, rfl, carries, -⟩ | ⟨-, dgs, ⟨-, -, -, -, -, all⟩, count, each⟩, -⟩ := reply
  · exact ⟨(⟨false, [], [], 0⟩, 0), nofun⟩
  · exact ⟨_, List.forall_mem_singleton.mpr rfl⟩
  · refine ⟨(key4Datagram out, out.header.protocol.toNat), fun f inside => ?_⟩
    obtain ⟨i, here, rfl⟩ := List.mem_iff_getElem.mp inside
    have there : dgs[i]? = some dgs[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, tos, -, -, -, -, protocol, src, dst, -⟩ := all i _ there
    have one := shows (each (_, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there, List.getElem?_eq_getElem here⟩))).1
    have named : v4Protocol owe[i].bytes = _ := (Key.v4.inj one.datagram).2.2.1
    rw [wayOf, one.path, named, protocol, key4Datagram, key4Datagram, tos, src, dst]
    rfl

/-- The fragments of an IPv6 reply go one way. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Reply6.path (reply : Reply6 owe) : ∃ k, ∀ f ∈ owe, wayOf f = k := by
  obtain rfl | ⟨cfg, limit, out, ident, _, _, _, ⟨-, f, rfl, -⟩ | ⟨_, _, _, pkts, -, split, fragments, count, each⟩, -⟩ := reply
  · exact ⟨(⟨false, [], [], 0⟩, 0), nofun⟩
  · exact ⟨_, List.forall_mem_singleton.mpr rfl⟩
  · refine ⟨(Whole.key6 out, 0), fun f inside => ?_⟩
    obtain ⟨i, here, rfl⟩ := List.mem_iff_getElem.mp inside
    have there : pkts[i]? = some pkts[i] := List.getElem?_eq_getElem (by omega)
    have bytes := (each (_, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there, List.getElem?_eq_getElem here⟩))).1
    obtain ⟨long, version, source, destination, traffic⟩ := fragment6_source split fragments _ (List.mem_of_getElem? there)
    have ⟨_, encodes, _⟩ := split
    rw [wayOf, frameKey6 (by rw [bytes]; exact long) (by rw [bytes, version]; exact encodes6_version encodes), bytes, Whole.key6,
        source,
      destination, traffic, Whole.key6]
    rfl

/-- The IPv6 packet `out` is owed in the fragments `owe`, `pkts` of its octets. -/
private theorem fragment_frame {c : Ipv6Config} {upper mtu : Nat} {out : List UInt8} {parts : Ipv6Parts} {ident : BitVec 32}
    {pkts : List Bytes} (split : Ipv6Split c upper out parts) (fragments : Ipv6Fragmentation mtu ident parts pkts)
    (count : owe.length = pkts.length) (each : ∀ p ∈ pkts.zip owe, p.2.bytes = p.1 ∧ p.2.tos = trafficClass6 p.1)
    {i : Nat} (is : owe[i]? = some f) : pkts[i]? = some f.bytes ∧ frameKey f = Whole.key6 f.bytes := by
  have inside := (List.getElem?_eq_some_iff.mp is).1
  have there : pkts[i]? = some (pkts[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have bytes := (each (_, f) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there, is⟩))).1
  obtain ⟨long, version, -⟩ := fragment6_source split fragments _ (List.mem_of_getElem? there)
  have ⟨_, encodes, _⟩ := split
  exact ⟨there.trans (congrArg some bytes.symm),
    frameKey6 (by rw [bytes]; exact long) (by rw [bytes, version]; exact encodes6_version encodes)⟩

/-- **An IPv6 reply is owed with each fragment behind the one before it**, the first behind none. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Reply6.follows (reply : Reply6 owe) : Follows NextPart none owe := by
  refine follows_of_places (fun f is later => absurd later (by simp [reply.first f is])) fun i g f here next later => ?_
  obtain ⟨_, way⟩ := reply.path
  have path : frameKey f = frameKey g := congrArg Prod.fst
    ((way f (List.mem_of_getElem? next)).trans (way g (List.mem_of_getElem? here)).symm)
  obtain rfl | ⟨cfg, limit, out, ident, _, _, _, ⟨-, f, rfl, -⟩ | ⟨number, _, _, pkts, -, split, fragments, count, each⟩, -⟩ :=
      reply
  · cases here
  · cases next
  obtain ⟨at_, one⟩ := fragment_frame split fragments count each here
  obtain ⟨at', two⟩ := fragment_frame split fragments count each next
  have named : v6NextHeader f.bytes = 44 := by
    rw [laterFragment, two] at later
    simp only [Whole.key6, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at later
    exact later.1
  obtain none_ | parts := fragment6_parts split fragments
  · exact absurd named (none_ _ (List.mem_of_getElem? at'))
  obtain ⟨names, id, more⟩ := parts i _ at_
  obtain ⟨-, id', -⟩ := parts (i + 1) _ at'
  have same := path
  rw [one, two, Whole.key6, Whole.key6, PathKey.mk.injEq] at same
  exact {
    path
    datagram := by
      simp only [IpLayerQueue.datagramOf, one, two, Whole.key6, ↓reduceIte, Host.key6]
      rw [same.2.1, same.2.2.1, id, id']
    more := by
      simp only [hasMore, one, Whole.key6, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
      exact ⟨names, more.trans (decide_eq_true (List.getElem?_eq_some_iff.mp at').1)⟩ }

/-- The last frame of a datagram, whole or cut, has no fragment behind it. -/
theorem IsDatagram.last_part {cfg : HostConfig} {frames : List StackBoundary.Frame} (datagram : IsDatagram cfg f frames) :
    ∃ g, frames.getLast? = some g ∧ hasMore g = false := by
  obtain ⟨whole, rest⟩ := datagram
  have none_ : hasMore f = false := by
    unfold hasMore
    split at whole <;> rename_i six <;> simp only [six, Bool.false_eq_true, ↓reduceIte]
    · simp [whole]
    · exact whole.1
  obtain rfl | ⟨limit, d, carries, reply⟩ | ⟨-, limit, ident, reply⟩ := rest
  · exact ⟨f, rfl, none_⟩
  · have flag {g : StackBoundary.Frame} {e : Ipv4Datagram} (carried : Carries4 e g) : hasMore g = e.header.mf := by
      simp only [hasMore, (shows carried).path, key4Datagram, Bool.false_eq_true, ↓reduceIte, (shows carried).more]
    rw [flag carries] at none_
    obtain ⟨g, rfl, carried, -⟩ | ⟨-, dgs, ⟨-, some_, -, -, -, all⟩, count, each⟩ := reply
    · exact ⟨g, rfl, (flag carried).trans none_⟩
    · have some_ : 0 < dgs.length := List.length_pos_iff.mpr some_
      have there : dgs[frames.length - 1]? = some (dgs[frames.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have here : frames[frames.length - 1]? = some (frames[frames.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      obtain ⟨-, -, -, -, -, last, -⟩ := all _ _ there
      exact ⟨_, List.getLast?_eq_getElem?.trans here,
        (flag (each (_, _) (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there, here⟩))).1).trans
          ((last (by omega)).trans none_)⟩
  · obtain ⟨-, g, rfl, bytes, -⟩ | ⟨_, _, _, pkts, -, split, fragments, count, each⟩ := reply
    · exact ⟨g, rfl, by rw [hasMore, frameKey_bytes bytes, bytes]; exact none_⟩
    · have some_ : 0 < pkts.length := by obtain ⟨_, two, same, -⟩ := fragments; omega
      have here : frames[frames.length - 1]? = some (frames[frames.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      refine ⟨_, List.getLast?_eq_getElem?.trans here, ?_⟩
      obtain ⟨at_, key⟩ := fragment_frame split fragments count each here
      simp only [hasMore, key, Whole.key6, ↓reduceIte, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact (fragment6_parts split fragments).imp (fun none_ => none_ _ (List.mem_of_getElem? at_)) fun parts => by
        rw [(parts _ _ at_).2.2]; simp; omega

end IpLayerTop
