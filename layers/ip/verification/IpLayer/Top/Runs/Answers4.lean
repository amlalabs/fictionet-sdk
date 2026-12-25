import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.V4.Base.Icmp4Meaning
import IpLayer.Lemmas.V4.Route.SourceRouteFraming

/-! What an ICMP message says of the IPv4 packet it answers, by the rules of `rfc/ip`: an Echo Reply, whole or in
fragments, and an error, its quote whole or cut (RFC 792; RFC 1122 3.2.2). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- An ICMP message to a host. One that nobody may cut (DF) has its header: 8 octets of an Echo Reply, and of an error
14, up to the Identification it quotes. -/
def Message4 (f : List UInt8) : Prop :=
  v4Protocol f = 1 ∧ v4Dst f ≠ 0 ∧
    (v4DF f = true → (if byteAt f (v4HeaderLen f) = 0 then 8 else 14) ≤ (payload4 f).length)

/-- The ICMP message `f` answers the IPv4 packet `p`. It goes to the sender of `p`; an Echo Reply has the
identifier and the sequence number of the request, and an error quotes the header of `p`, of which the
Identification is read, unless `f` is a fragment too short to hold it (RFC 792; RFC 1122 3.2.2). -/
def Answers4 (p f : List UInt8) : Prop :=
  Message4 f ∧ destination4 f = source4 p ∧
    (v4FragmentOffset f = 0 →
      if byteAt f (v4HeaderLen f) = 0 then be32 f (v4HeaderLen f + 4) = be32 p (v4HeaderLen p + 4)
      else 14 ≤ (payload4 f).length → be16 f (v4HeaderLen f + 12) = v4Identification p)

/-- A number read from data that `b` starts with stands in `b` after its header. -/
theorem payload4_reads {b data : List UInt8} (starts : payload4 b <+: data) {i m : Nat}
    (inside : i + m ≤ (payload4 b).length) : beNat b (v4HeaderLen b + i) m = beNat data i m := by
  obtain ⟨rest, rfl⟩ := starts
  unfold beNat
  apply List.foldl_ext
  intro acc k member
  have small : k < m := List.mem_range.mp member
  have within : i + k < v4TotalLength b - v4Ihl b * 4 := by
    simp only [payload4, slice, List.length_take] at inside; omega
  unfold byteAt
  rw [List.getElem?_append_left (by omega), payload4, slice, List.getElem?_take_of_lt within, List.getElem?_drop,
    v4HeaderLen, Nat.add_assoc]

theorem payload4_byte {b data : List UInt8} (starts : payload4 b <+: data) {i : Nat}
    (inside : i < (payload4 b).length) : byteAt b (v4HeaderLen b + i) = byteAt data i := by
  simpa [beNat] using payload4_reads starts (m := 1) inside

/-- What a datagram read from octets says of its addresses and its data. -/
theorem meaning4_reads {b : List UInt8} {sending stamps : Bool} {d : Ipv4Datagram}
    (h : ipv4Meaning b sending stamps = some d) :
    20 ≤ b.length ∧ source4 b = natBytes 4 d.header.src.toNat ∧ destination4 b = natBytes 4 d.header.dst.toNat ∧
    d.header.mf = v4MF b ∧ d.header.fragmentOffset.toNat = v4FragmentOffset b ∧
    d.payload = payload4 b := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · rename_i shape
    split at h
    · cases h
      have src : v4Src b < 2 ^ 32 := IpLayerWire.beNat_lt b 12 4
      have dst : v4Dst b < 2 ^ 32 := IpLayerWire.beNat_lt b 16 4
      have part : v4FragmentOffset b < 2 ^ 13 := Nat.mod_lt _ (by decide)
      refine ⟨shape.1, ?_, ?_, rfl, ?_, rfl⟩
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt src]
        exact IpLayerWireFacts.slice_natBytes b 12 4 (by omega)
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt dst]
        exact IpLayerWireFacts.slice_natBytes b 16 4 (by omega)
      · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt part]
    · cases h
  · cases h

/-- What such a datagram says of its protocol, its destination and its flag DF. -/
theorem meaning4_kind {b : List UInt8} {sending stamps : Bool} {d : Ipv4Datagram}
    (h : ipv4Meaning b sending stamps = some d) :
    d.header.protocol.toNat = v4Protocol b ∧ d.header.dst = BitVec.ofNat 32 (v4Dst b) ∧ d.header.df = v4DF b := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      have protocol : v4Protocol b < 2 ^ 8 := Witness.byteAt_lt b 9
      exact ⟨by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt protocol], rfl, rfl⟩
    · cases h
  · cases h

/-- Each frame of an answer goes where the answer goes, and the frame at offset 0 starts its
data: with all of it, or with 8 octets or more. -/
theorem carries4Reply_reads {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe) {f : StackBoundary.Frame} (member : f ∈ owe) :
    destination4 f.bytes = natBytes 4 out.header.dst.toNat ∧
    (v4FragmentOffset f.bytes = 0 →
      payload4 f.bytes <+: out.payload ∧ min 8 out.payload.length ≤ (payload4 f.bytes).length) := by
  rcases carries with ⟨g, rfl, ⟨encodes, _⟩, _⟩ | ⟨_, dgs, fragments, same, each⟩
  · rw [List.mem_singleton.mp member]
    obtain ⟨_, _, dst, _, _, payload⟩ := meaning4_reads encodes.2.2.2.2
    exact ⟨dst, fun _ => by rw [← payload]; exact ⟨List.prefix_rfl, Nat.min_le_right _ _⟩⟩
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have encodes := (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1
    obtain ⟨_, _, dst, _, offset, payload⟩ := meaning4_reads encodes.2.2.2.2
    obtain ⟨_, _, _, _, joined, all⟩ := fragments
    obtain ⟨_, some_, _, place, more, _, _, _, _, _, _, _, _, _, _, dst', _⟩ :=
      all i dgs[i] (List.getElem?_eq_getElem insideD)
    refine ⟨by rw [dst]; dsimp only; rw [dst'], fun zero => ?_⟩
    have first : i = 0 := by
      by_contra later
      have held := (all 0 dgs[0] (List.getElem?_eq_getElem (by omega))).2.1 (by omega)
      dsimp only at offset
      rw [← offset] at zero
      rw [zero] at place
      obtain ⟨a, rest, cut⟩ : ∃ a rest, dgs.take i = a :: rest ∧ a = dgs[0] := by
        cases dgs with
        | nil => simp at insideD
        | cons a rest => exact ⟨a, rest.take (i - 1), by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero later; simp, rfl⟩
      have grows : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl (· + ·) n := by
        intro l; induction l with
        | nil => simp
        | cons x _ ih => intro n; exact Nat.le_trans (Nat.le_add_right n x) (ih (n + x))
      have some_ : 0 < a.payload.length := by rw [cut.2]; exact List.length_pos_iff.mpr held
      rw [cut.1] at place
      simp only [List.map_cons, List.foldl_cons] at place
      have := grows (rest.map (fun g => g.payload.length)) (0 + a.payload.length)
      omega
    subst first
    rw [← payload, ← joined]
    match dgs with
    | [d] => simp
    | d :: next :: rest =>
      have held : 0 < d.payload.length := List.length_pos_iff.mpr (some_ (by simp))
      have eighths : d.payload.length % 8 = 0 := (more (by simp)).2
      exact ⟨List.prefix_append _ _, by simp only [List.getElem_cons_zero]; omega⟩

/-- Each frame of an ICMP message to a host is one. -/
theorem carries4Reply_message {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe) (icmp : out.header.protocol.toNat = 1)
    (host : ¬ v4IsThisNetwork out.header.dst)
    (whole : (if byteAt out.payload 0 = 0 then 8 else 14) ≤ out.payload.length) {f : StackBoundary.Frame}
    (member : f ∈ owe) : Message4 f.bytes := by
  have reads {d : Ipv4Datagram} (encodes : Ipv4Encodes d f.bytes) (protocol : d.header.protocol = out.header.protocol)
      (dst : d.header.dst = out.header.dst) (same : v4DF f.bytes = true → d.payload = out.payload) :
      Message4 f.bytes := by
    obtain ⟨kind, to_, uncut⟩ := meaning4_kind encodes.2.2.2.2
    refine ⟨by rw [← kind, protocol, icmp], fun zero => host ?_, fun set_ => ?_⟩
    · rw [← dst, to_, zero]; rfl
    · have all : payload4 f.bytes = out.payload := by
        rw [← (meaning4_reads encodes.2.2.2.2).2.2.2.2.2, same set_]
      rw [← Nat.add_zero (v4HeaderLen _), payload4_byte List.prefix_rfl (by rw [all]; split at whole <;> omega), all]
      exact whole
  rcases carries with ⟨g, rfl, ⟨encodes, _⟩, _⟩ | ⟨_, dgs, fragments, same, each⟩
  · rw [List.mem_singleton.mp member] at reads ⊢
    exact reads encodes rfl rfl fun _ => rfl
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have encodes := (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, df, _, _, protocol, _, dst, _⟩ :=
      fragments.2.2.2.2.2 i dgs[i] (List.getElem?_eq_getElem insideD)
    refine reads encodes protocol dst fun set_ => ?_
    have off := (meaning4_kind encodes.2.2.2.2).2.2
    rw [set_, df, fragments.1] at off
    cases off

/-- An answer of 8 octets of data or less is not cut. -/
theorem carries4Reply_whole {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe) (whole : Ipv4Whole out) (short : out.payload.length ≤ 8)
    {f : StackBoundary.Frame} (member : f ∈ owe) : v4FragmentOffset f.bytes = 0 := by
  rcases carries with ⟨g, rfl, ⟨encodes, _⟩, _⟩ | ⟨_, dgs, ⟨_, _, _, _, joined, all⟩, same, each⟩
  · rw [List.mem_singleton.mp member, ← (meaning4_reads encodes.2.2.2.2).2.2.2.2.1]
    exact whole.1
  · obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have insideD : i < dgs.length := by omega
    have encodes := (each (dgs[i], owe[i]) (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩)).1.1
    rw [← (meaning4_reads encodes.2.2.2.2).2.2.2.2.1]
    obtain ⟨_, some_, _, place, _⟩ := all i dgs[i] (List.getElem?_eq_getElem insideD)
    cases i with
    | zero =>
      have := whole.1
      simp only [List.take_zero, List.map_nil, List.foldl_nil] at place
      dsimp only
      omega
    | succ i =>
      obtain ⟨d, rest, rfl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt insideD)
      obtain ⟨_, first, _, _, eighths, _⟩ := all 0 d rfl
      have first := List.length_pos_iff.mpr (first (by omega))
      have eighths := (eighths (by omega)).2
      have later := List.length_pos_iff.mpr (some_ (by omega))
      have joined : ((d :: rest).map Ipv4Datagram.payload).flatten = out.payload := by
        rw [← joined, List.foldr_map, List.foldr_append_eq_append, List.append_nil]
      have total := congrArg List.length joined
      have part := (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := Ipv4Datagram.payload)
        (List.getElem_mem (l := rest) (n := i) (by simpa using insideD)))).length_le
      simp only [List.map_cons, List.flatten_cons, List.length_append] at total
      rw [List.getElem_cons_succ] at later
      omega

/-- The message `f` is an error that quotes the packet `o`, and goes to its sender. -/
def Reports4 (o f : List UInt8) : Prop :=
  Message4 f ∧ destination4 f = source4 o ∧
    (v4FragmentOffset f = 0 → byteAt f (v4HeaderLen f) ≠ 0 ∧
      (14 ≤ (payload4 f).length → be16 f (v4HeaderLen f + 12) = v4Identification o))

theorem Reports4.answers {o p f : List UInt8} (h : Reports4 o f) (source : source4 o = source4 p)
    (identification : v4Identification o = v4Identification p) : Answers4 p f :=
  ⟨h.1, h.2.1.trans source, fun first => by
    rw [ite_eq_right (h.2.2 first).1, ← identification]; exact (h.2.2 first).2⟩

/-- A checksum changes only its own two octets. -/
theorem byteAt_withChecksum {m : List UInt8} (at_ i : Nat) (long : at_ + 2 ≤ m.length)
    (other : i < at_ ∨ at_ + 2 ≤ i) : byteAt (withChecksum m at_) i = byteAt m i := by
  have one : ∀ (b v : List UInt8), at_ + 2 ≤ b.length → v.length = 2 → (overwrite b at_ v)[i]? = b[i]? := by
    intro b v fits two
    unfold overwrite
    rcases other with before | after
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
  have size : (overwrite m at_ [0, 0]).length = m.length := by simp [overwrite]; omega
  unfold byteAt withChecksum
  dsimp only
  rw [one _ _ (by omega) (by simp [natBytes]), one m _ long rfl]

/-- An ICMP error, whole or with its quote cut to at least the start of the quoted header, reports the packet it is
about. -/
theorem error4_reports {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause} {full out : Ipv4Datagram}
    {x : Icmp4Message} {limit : Nat} {owe : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (error : Icmp4ErrorResponse ctx a cause full x) (sound : ∀ e, cause ≠ .headerError e)
    (cut : out = full ∨ QuoteCut limit a.octets full out) (floor : 34 ≤ limit)
    (carries : Carries4Reply limit out owe) (member : f ∈ owe) : Reports4 a.octets f.bytes := by
  obtain ⟨trusted, _, _, _, _, may, _, _, icmp, dst, encodes, _, quote⟩ := error
  have trusted : V4HeaderTrusted a.octets := trusted.resolve_right fun bad => sound _ bad.1
  have long : 20 ≤ a.octets.length := trusted.1
  have header : 20 ≤ v4HeaderLen a.octets := by have := trusted.2.2.1; unfold v4HeaderLen; omega
  have to_ : out.header.dst = full.header.dst ∧ out.header.protocol = full.header.protocol := by
    rcases cut with rfl | ⟨_, _, _, header⟩
    · exact ⟨rfl, rfl⟩
    · rw [header]; exact ⟨rfl, rfl⟩
  obtain ⟨_, message⟩ := IpLayerV4.icmp4Meaning_cases _ _ encodes.2.1
  have quoted : ∀ q, q = full.payload.drop 8 → Icmp4Quote a.octets q → 8 ≤ full.payload.length →
      byteAt full.payload 0 ≠ 0 →
      28 ≤ full.payload.length ∧ byteAt full.payload 0 ≠ 0 ∧ be16 full.payload 12 = v4Identification a.octets := by
    rintro q rfl ⟨start, enough⟩ eight type
    rw [List.length_drop] at enough
    have more : 28 ≤ full.payload.length := by omega
    refine ⟨more, type, ?_⟩
    obtain ⟨rest, same⟩ := start
    unfold v4Identification be16 beNat
    apply List.foldl_ext
    intro acc k inside
    have small : k < 2 := List.mem_range.mp inside
    unfold byteAt
    rw [← same, List.getElem?_append_left (by simp; omega), List.getElem?_drop,
      show 8 + (4 + k) = 12 + k by omega]
  have about : 28 ≤ full.payload.length ∧ byteAt full.payload 0 ≠ 0 ∧
      be16 full.payload 12 = v4Identification a.octets := by
    cases x with
    | destinationUnreachable => exact quoted _ message.2.2.2 quote message.1 (by omega)
    | timeExceeded => exact quoted _ message.2.2.2 quote message.1 (by omega)
    | parameterProblem => exact quoted _ message.2.2.2 quote message.1 (by omega)
    | redirect => exact quoted _ message.quote_eq quote message.len_ge_8 (by have := message.type_eq; omega)
    | _ => cases quote
  have kept : 14 ≤ out.payload.length ∧
      ∀ i, i < 14 → (i < 2 ∨ 4 ≤ i) → byteAt out.payload i = byteAt full.payload i := by
    rcases cut with rfl | ⟨_, _, payload, _⟩
    · exact ⟨by omega, fun _ _ _ => rfl⟩
    · have size : (full.payload.take (limit - 20)).length ≥ 14 := by simp; omega
      rw [payload]
      refine ⟨by
        simp only [withChecksum, overwrite, List.length_append, List.length_take, List.length_drop, natBytes,
          List.length_map, List.length_range, List.length_cons, List.length_nil] at size ⊢
        omega, fun i small other => ?_⟩
      rw [byteAt_withChecksum 2 i (by omega) other]
      unfold byteAt
      rw [List.getElem?_take_of_lt (by omega)]
  obtain ⟨goes, all⟩ := carries4Reply_reads carries member
  refine ⟨carries4Reply_message carries (by rw [to_.2, icmp]) (by rw [to_.1]; exact may.2.2.1)
    (by split <;> omega) member, ?_, fun first => ?_⟩
  · have src : v4Src a.octets < 2 ^ 32 := IpLayerWire.beNat_lt a.octets 12 4
    rw [goes, to_.1, dst]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt src]
    exact (IpLayerWireFacts.slice_natBytes a.octets 12 4 (by omega)).symm
  · obtain ⟨starts, enough⟩ := all first
    refine ⟨?_, fun holds => ?_⟩
    · rw [← Nat.add_zero (v4HeaderLen _), payload4_byte starts (by omega), kept.2 0 (by omega) (by omega)]
      exact about.2.1
    · rw [be16, payload4_reads starts (by omega), ← about.2.2]
      unfold be16 beNat
      apply List.foldl_ext
      intro acc k inside
      have small : k < 2 := List.mem_range.mp inside
      rw [kept.2 (12 + k) (by omega) (by omega)]

theorem be32_halves (b : List UInt8) (i : Nat) : be32 b i = be16 b i * 65536 + be16 b (i + 2) := by
  rw [Witness.be32_eq, Witness.be16_eq, Witness.be16_eq, Nat.add_assoc i 2 1]
  omega

/-- The identifier and the sequence number of an Echo or an Echo Reply. -/
theorem echo4_numbers {m : List UInt8} {c : BitVec 8} {id sq : BitVec 16} {d : List UInt8}
    (read : icmp4Meaning m = some (.echo c id sq d) ∨ icmp4Meaning m = some (.echoReply c id sq d)) :
    8 ≤ m.length ∧ be16 m 4 = id.toNat ∧ be16 m 6 = sq.toNat := by
  have wide : ∀ i, (BitVec.ofNat 16 (be16 m i)).toNat = be16 m i := fun i => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Witness.be16_lt m i)
  rcases read with read | read <;>
  · obtain ⟨long, type, _⟩ := (IpLayerV4.icmp4Meaning_cases _ _ read).2
    have kind : icmpType m = _ := type
    simp [icmp4Meaning, kind] at read
    obtain ⟨_, _, rfl, rfl, _⟩ := read
    exact ⟨long, (wide 4).symm, (wide 6).symm⟩

/-- An Echo Reply goes to the sender of the request, with its identifier and sequence number. A request with a
source route is dropped when it comes (`SourceRouteAllowed4`), so none is answered another way. -/
theorem echo4_answers {specific : BitVec 32} {room : Option Nat} {request out : Ipv4Datagram} {p : List UInt8}
    {stamps : Bool} {limit : Nat} {owe : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (reply : EchoReplyFor specific room request out) (meaning : ipv4Meaning p false stamps = some request)
    (straight : request.header.options.find? Ipv4Option.isSourceRoute = none)
    (carries : Carries4Reply limit out owe) (member : f ∈ owe) : Answers4 p f.bytes := by
  obtain ⟨_, _, _, _, host, _, _, _, c, id, sq, data, data', asked, _, icmp, encodes, _, route⟩ := reply
  unfold ReturnRouteRule at route
  rw [straight] at route
  obtain ⟨goes, all⟩ := carries4Reply_reads carries member
  obtain ⟨_, source, _, _, _, payload⟩ := meaning4_reads meaning
  obtain ⟨longA, idA, sqA⟩ := echo4_numbers (.inl asked)
  obtain ⟨longB, idB, sqB⟩ := echo4_numbers (.inr encodes.2.1)
  have type : byteAt out.payload 0 = 0 := (IpLayerV4.icmp4Meaning_cases _ _ encodes.2.1).2.2.1
  refine ⟨carries4Reply_message carries icmp host (by rwa [ite_eq_left type]) member, by rw [goes, route, source],
    fun first => ?_⟩
  obtain ⟨starts, enough⟩ := all first
  rw [payload] at longA idA sqA
  rw [← Nat.add_zero (v4HeaderLen f.bytes), payload4_byte starts (by omega), ite_eq_left type, Nat.add_zero,
    be32, be32, payload4_reads starts (by omega), payload4_reads List.prefix_rfl (by omega)]
  change be32 out.payload 4 = be32 (payload4 p) 4
  rw [be32_halves, be32_halves, idA, sqA, idB, sqB]

/-- Only an ICMPv4 message that the host accepts is answered. -/
theorem _root_.FictionetSpec.Ip.Host.Whole.Answer4.accepted {cfg : HostConfig} {ch : Choices} {now : Nat}
    {paths paths' : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (answer : Answer4 cfg ch now paths p link act owe paths') (some : owe ≠ []) :
    IcmpAccepted4 cfg p link ch.timestampOption :=
  by_contra fun no => some (answer.2 no).2.1

/-- Each message that the answer to an ICMP message makes answers that message, unless this is an Information Request,
whose reply RFC 1122 3.2.2.7 leaves to the host. -/
theorem answer4_answers {cfg : HostConfig} {ch : Choices} {now : Nat} {paths paths' : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame} {f : StackBoundary.Frame}
    (answer : Answer4 cfg ch now paths p link act owe paths') (clean : Clean4 p)
    (straight : (options4 p).any sourceRoute = false) (stamped : ch.timestampOption = true)
    (stamps : ch.timestamps = false) (plain : byteAt (payload4 p) 0 ≠ 15) (member : f ∈ owe) : Answers4 p f.bytes := by
  have nothing : owe ≠ [] := by rintro rfl; cases member
  obtain ⟨d, meaning, sound, bad⟩ := answer.1 (answer.accepted nothing)
  by_cases wrong : ∃ e, Icmp4HasError d.payload e
  · exact absurd (bad wrong).2.1 nothing
  · obtain ⟨x, spec, asked, _, _, _, _, _, _, allowed, owes⟩ := sound (not_exists.mp wrong)
    cases act with
    | reply out =>
      rcases owes.1 with ⟨carries, _⟩ | ⟨silent, _⟩
      · obtain ⟨_, _, _, action⟩ := allowed
        cases x with
        | echo =>
          rcases action with ⟨_, same, _, _, reply⟩ | ⟨silent, _⟩
          · cases same
            rw [stamped] at meaning
            exact (echo4_answers reply meaning
              (IpLayerV4.ipv4Meaning_no_source_route p d clean meaning straight) carries member)
          · cases silent
        | timestamp =>
          rcases action with ⟨on, _⟩ | ⟨silent, _⟩
          · rw [stamps] at on; cases on
          · cases silent
        | informationRequest =>
          have type := (IpLayerV4.icmp4Meaning_cases _ _ asked).2.2
          rw [(meaning4_reads meaning).2.2.2.2.2] at type
          exact absurd type plain
        | redirect => rcases action with ⟨_, _, other⟩ | ⟨_, other⟩ | ⟨_, other⟩ <;> cases other
        | sourceQuench => rcases action with other | ⟨_, _, other⟩ <;> cases other
        | echoReply => rcases action with other | ⟨_, other⟩ <;> cases other
        | informationReply => rcases action with other | other <;> cases other
        | timestampReply => cases action
        | unknown => cases action
        | _ => dsimp only at action; split at action <;> cases action
      · exact absurd silent nothing
    | updateRoute _ _ _ => exact absurd owes.1 nothing
    | toTransport _ y => cases y <;> exact absurd owes.1 nothing
    | _ => exact absurd owes.1 nothing

/-- The datagram of a packet, without what is behind its Total Length, has the packet's Identification. -/
theorem datagram4_identification {p : List UInt8} (long : 20 ≤ (datagram4 p).length) :
    v4Identification (datagram4 p) = v4Identification p := by
  have total : 20 ≤ v4TotalLength p := by simp only [datagram4, List.length_take] at long; omega
  unfold v4Identification be16 beNat
  apply List.foldl_ext
  intro acc k inside
  have small : k < 2 := List.mem_range.mp inside
  unfold byteAt datagram4
  rw [List.getElem?_take_of_lt (by omega)]

/-- An error quotes a packet up to its Total Length, and so has its sender and its Identification. -/
theorem Reports4.of_datagram {p f : List UInt8} (h : Reports4 (datagram4 p) f)
    (long : 20 ≤ (datagram4 p).length) : Reports4 p f := by
  have total : 20 ≤ v4TotalLength p := by simp only [datagram4, List.length_take] at long; omega
  have source : source4 (datagram4 p) = source4 p := by
    simp only [source4, slice, datagram4, List.drop_take, List.take_take]
    congr 1; omega
  rwa [Reports4, source, datagram4_identification long] at h

theorem error4_reports_packet {ctx : Icmp4ErrorContext} {p : List UInt8} {link : StackBoundary.LinkCast} {b : Bool}
    {cause : Icmp4Cause} {full out : Ipv4Datagram} {x : Icmp4Message} {limit : Nat} {owe : List StackBoundary.Frame}
    {f : StackBoundary.Frame} (error : Icmp4ErrorResponse ctx ⟨datagram4 p, link, b⟩ cause full x)
    (sound : ∀ e, cause ≠ .headerError e) (cut : out = full ∨ QuoteCut limit (datagram4 p) full out)
    (floor : 34 ≤ limit) (carries : Carries4Reply limit out owe) (member : f ∈ owe) : Reports4 p f.bytes :=
  (error4_reports error sound cut floor carries member).of_datagram
    (error.1.resolve_right fun bad => sound _ bad.1).1

end IpLayerTop
