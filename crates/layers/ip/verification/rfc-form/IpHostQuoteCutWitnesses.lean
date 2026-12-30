import IpHostAuditR3Witnesses.Shared
import Ip.Facts.Paths

/-! # Witnesses: an ICMPv4 error's quote is cut only to fit

`QuoteCut` lets the quote of an ICMPv4 error fall short of the header and eight octets RFC 1122
3.2.2 asks for, when the limit has no room for them (rfc/ip/DEVIATIONS.md). For a Destination
Unreachable (`HandBack4`) and for a Time Exceeded (`Step` on `.expireReasm4`), about a datagram
with 40 octets of options on an MTU of 68:

* the error whose quote is cut to exactly 68 octets is allowed;
* one frame longer than the limit, a quote cut shorter than the limit allows, a cut where the least
  quote fits, and a wrong header checksum are refused. The first three hold for every error
  (`handBack4_one_frame`, `expireReasm4_one_frame`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.QuoteCutWitnesses

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open AuditR3Witnesses

/-! ## What one frame of an error may be -/

/-- The least number of octets RFC 1122 3.2.2 has an error quote of `orig`. -/
def least (orig : List UInt8) : Nat := min orig.length (v4HeaderLen orig + 8)

/-- The octets a frame has beside the datagram's header are the datagram's data. -/
theorem carries4_length {d : Ipv4Datagram} {f : StackBoundary.Frame} (sent : Carries4 d f) :
    20 + d.payload.length ≤ f.bytes.length ∧
      d.header.totalLength = BitVec.ofNat 16 f.bytes.length := by
  obtain ⟨⟨_, whole, _, _, means⟩, _⟩ := sent
  unfold ipv4Meaning at means
  dsimp only at means
  generalize frameIpv4Options 20 _ = framed at means
  by_cases ok : f.bytes.length ≥ 20 ∧ v4Ihl f.bytes ≥ 5 ∧ v4HeaderLen f.bytes ≤ v4TotalLength f.bytes ∧
      v4TotalLength f.bytes ≤ f.bytes.length ∧ framed.error = none
  · rw [ite_eq_left ok] at means
    obtain ⟨_, ihl, fits, _, _⟩ := ok
    generalize interpretAll framed.items true true = options at means
    cases options with
    | ok _ =>
      cases means
      refine ⟨?_, by rw [whole]⟩
      have : 20 ≤ v4HeaderLen f.bytes := by unfold v4HeaderLen; omega
      simp only [slice, List.length_take, List.length_drop]
      omega
    | error _ => cases means
  · rw [ite_eq_right ok] at means; cases means

private theorem reads {c : Prop} [Decidable c] {y x : Icmp4Message} {rest : Option Icmp4Message}
    (means : (if c then some y else rest) = some x) : y = x ∨ rest = some x := by
  by_cases holds : c
  · rw [ite_eq_left holds] at means; exact .inl (Option.some.inj means)
  · rw [ite_eq_right holds] at means; exact .inr means

/-- The whole error carries at least the least quote. -/
theorem error_payload {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause}
    {full : Ipv4Datagram} {x : Icmp4Message} (error : Icmp4ErrorResponse ctx a cause full x) :
    8 + least a.octets ≤ full.payload.length := by
  obtain ⟨trusted, _, _, _, _, _, _, _, _, _, ⟨_, means, _⟩, _, quoted⟩ := error
  unfold icmp4Meaning at means
  dsimp only at means
  by_cases long : full.payload.length < icmp4MinLength (icmpType full.payload)
  · rw [ite_eq_left long] at means; cases means
  rw [ite_eq_right long] at means
  have nonempty : 0 < a.octets.length := by
    rcases trusted with ⟨long, _⟩ | ⟨_, long, _⟩ <;> omega
  have enough : (full.payload.drop 8).length ≥ min a.octets.length (v4HeaderLen a.octets + 8) →
      8 + least a.octets ≤ full.payload.length := by
    rw [List.length_drop]; unfold least; omega
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact enough quoted.2
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact enough quoted.2
  rcases reads means with rfl | means
  · exact enough quoted.2
  rcases reads means with rfl | means
  · exact enough quoted.2
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact quoted.elim
  rcases reads means with rfl | means
  · exact quoted.elim
  cases means
  exact quoted.elim

/-- One frame of an error fits the limit, and it holds the least quote or is as long as the limit. -/
theorem one_frame {ctx : Icmp4ErrorContext} {a : Ipv4Arrival} {cause : Icmp4Cause} {limit : Nat}
    {full out : Ipv4Datagram} {x : Icmp4Message} {f : StackBoundary.Frame}
    (error : Icmp4ErrorResponse ctx a cause full x)
    (sent : out = full ∨ QuoteCut limit a.octets full out) (carried : Carries4Reply limit out [f]) :
    f.bytes.length ≤ limit ∧ (28 + least a.octets ≤ f.bytes.length ∨
      (limit < 28 + least a.octets ∧ (limit < 65536 → f.bytes.length = limit))) := by
  have data := error_payload error
  rcases carried with ⟨g, same, carries, fits⟩ | ⟨long, dgs, frags, count, each⟩
  · cases same
    refine ⟨fits, ?_⟩
    have ⟨length, total⟩ := carries4_length carries
    rcases sent with rfl | ⟨small, _, _, header⟩
    · exact .inl (by omega)
    · refine .inr ⟨small, fun narrow => ?_⟩
      rw [header] at total
      have total := congrArg BitVec.toNat total
      simp only [BitVec.toNat_ofNat] at total
      rw [Nat.mod_eq_of_lt narrow, Nat.mod_eq_of_lt (by omega)] at total
      exact total.symm
  · obtain ⟨d, rfl⟩ : ∃ d, dgs = [d] := by
      match dgs, count with
      | [d], _ => exact ⟨d, rfl⟩
    obtain ⟨carries, fits⟩ : Carries4 d f ∧ f.bytes.length ≤ limit := each (d, f) (by simp)
    refine ⟨fits, ?_⟩
    have ⟨length, _⟩ := carries4_length carries
    have joined : d.payload = out.payload := by simpa using frags.2.2.2.2.1
    rcases sent with rfl | ⟨small, _, _, header⟩
    · exact .inl (by rw [joined] at length; omega)
    · rw [header] at long
      simp only [BitVec.toNat_ofNat] at long
      have := Nat.mod_le limit (2 ^ 16); omega

/-- A Destination Unreachable sent as one frame. -/
theorem handBack4_one_frame {cfg : HostConfig} {st : HostPaths} {p : List UInt8}
    {link : StackBoundary.LinkCast} {why : HandBack} {f : StackBoundary.Frame}
    (back : HandBack4 cfg st p link why [f]) :
    ∃ k : PathKey, k.ipv6 = false ∧ let limit := min cfg.mtu4 (st.sendLimit cfg k)
      f.bytes.length ≤ limit ∧ (28 + least (datagram4 p) ≤ f.bytes.length ∨
        (limit < 28 + least (datagram4 p) ∧ (limit < 65536 → f.bytes.length = limit))) := by
  rcases back with none_ | ⟨full, out, x, sent, carried, error⟩
  · cases none_
  · exact ⟨key4Datagram full, rfl, one_frame error sent carried⟩

/-- A Time Exceeded sent as one frame about the first fragment `z`. -/
theorem expireReasm4_one_frame {cfg : HostConfig} {ch : Choices} {q q' : State} {now : Nat} {k : Key}
    {f : StackBoundary.Frame} (step : Step cfg ch q (.expireReasm4 now k [f]) q') :
    ∃ r z, (k, r) ∈ q.reasm ∧ r.zero = some z ∧
      ∃ path : PathKey, path.ipv6 = false ∧ let limit := min cfg.mtu4 (q.paths.sendLimit cfg path)
        f.bytes.length ≤ limit ∧ (28 + least z.invoking ≤ f.bytes.length ∨
          (limit < 28 + least z.invoking ∧ (limit < 65536 → f.bytes.length = limit))) := by
  obtain ⟨r, member, _, _, _, ⟨none_, _⟩ | ⟨_, z, full, out, x, zero, _, _, sent, carried, error⟩, _⟩ := step
  · cases none_
  · exact ⟨r, z, member, zero, key4Datagram full, rfl, one_frame error sent carried⟩

/-- A frame whose header checksum is not the one RFC 791 3.1 defines carries no error. -/
theorem wrong_checksum_refused {limit : Nat} {out : Ipv4Datagram} {f : StackBoundary.Frame}
    (wrong : f.bytes.take (v4HeaderLen f.bytes) ≠
      withChecksum (f.bytes.take (v4HeaderLen f.bytes)) 10) : ¬ Carries4Reply limit out [f] := by
  rintro (⟨g, same, ⟨⟨_, _, sum, _⟩, _⟩, _⟩ | ⟨_, dgs, _, count, each⟩)
  · cases same; exact wrong sum
  · match dgs, count with
    | [d], _ => exact wrong (each (d, f) (by simp)).1.1.2.2.1

/-! ## A datagram with 40 octets of options on an MTU of 68 -/

/-- The host of `testCfg` on a link with this MTU. -/
def hostAt (mtu : Nat) : HostConfig := { testCfg with mtu4 := mtu }

/-- The peer's UDP datagram with 40 No Operation options and 8 octets of data; `first` sets More
Fragments. -/
def about (first : Bool) : List UInt8 :=
  withChecksum ([0x4f, 0, 0, 68, 0, 9, if first then 0x20 else 0, 0, 64, 17, 0, 0] ++ peerIp4 ++
    hostIp4 ++ List.replicate 40 1) 10 ++ [1, 2, 3, 4, 5, 6, 7, 8]

/-- The host's error about `about first`, its quote the first `quoted` octets: a Time Exceeded, code
1, for the first fragment, else a Port Unreachable. 68 octets quote all of it. -/
def errorBytes (first : Bool) (quoted : Nat) : List UInt8 :=
  withChecksum ([0x45, 0, 0, UInt8.ofNat (28 + quoted), 0, 12, 0, 0, 64, 1, 0, 0] ++
    hostIp4 ++ peerIp4) 10 ++
  withChecksum ((if first then [11, 1, 0, 0, 0, 0, 0, 0] else [3, 3, 0, 0, 0, 0, 0, 0]) ++
    (about first).take quoted) 2

def errorOut (first : Bool) (quoted : Nat) : Ipv4Datagram := Host.Witness.sentAs (errorBytes first quoted)

def errorFrame (first : Bool) (quoted : Nat) : StackBoundary.Frame := ⟨peerIp4, errorBytes first quoted, 0⟩

/-- `errorFrame` with 1 added to the last octet of its header checksum. -/
def wrongSum (first : Bool) (quoted : Nat) : StackBoundary.Frame :=
  let b := errorBytes first quoted
  ⟨peerIp4, b.set 11 ((b[11]?.getD 0) + 1), 0⟩

def errorX : Bool → Icmp4Message
  | true => .timeExceeded 1 (about true)
  | false => .destinationUnreachable 3 none (about false)

def errorCause : Bool → Icmp4Cause
  | true => .reassemblyTimeout
  | false => .portUnreachable

theorem limit_is (mtu : Nat) (k : PathKey) (four : k.ipv6 = false) :
    min (hostAt mtu).mtu4 (initPaths.sendLimit (hostAt mtu) k) = mtu := by
  have : initPaths.sendLimit (hostAt mtu) k = mtu := by
    simp [HostPaths.sendLimit, HostPaths.estimate, HostPaths.pmtuOf, HostPaths.pathOf, initPaths,
      discovers, firstHopMtu, hostAt, testCfg, four]
  rw [this]; exact Nat.min_self mtu

theorem error_options (first : Bool) (quoted : Nat) (is : quoted = 68 ∨ quoted = 40) :
    (errorOut first quoted).header.options = [] := by
  unfold errorOut Host.Witness.sentAs
  rcases is with rfl | rfl <;> cases first <;> decide +kernel

theorem error_encodes (first : Bool) (quoted : Nat) (is : quoted = 68 ∨ quoted = 40) :
    Ipv4Encodes (errorOut first quoted) (errorBytes first quoted) := by
  refine Host.Witness.sentAs_encodes ?_ ?_ ?_ ?_ (error_options first quoted is)
  all_goals rcases is with rfl | rfl <;> cases first <;> decide +kernel

theorem error_payload_is (first : Bool) :
    (errorOut first 68).payload = (errorBytes first 68).drop 20 := by
  unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel

theorem message_encodes (first : Bool) : Icmp4Encodes (errorX first) ((errorBytes first 68).drop 20) := by
  refine ⟨?_, by cases first <;> decide +kernel, by cases first <;> decide +kernel, ?_, ?_,
    by cases first <;> simp only [errorX] <;> decide⟩
  · intro e
    cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> cases first <;> decide +kernel
  · cases first <;> decide +kernel
  · cases first <;> simp only [errorX] <;> decide +kernel

/-- The whole error is one RFC 1122 allows the host. -/
theorem error_response (mtu : Nat) (first : Bool) (supports : Nat → Bool) (udp : supports 17 = true) :
    Icmp4ErrorResponse (errorContext4 (hostAt mtu) supports) ⟨about first, .unicast, false⟩
      (errorCause first) (errorOut first 68) (errorX first) := by
  have src : (errorOut first 68).header.src = 0xC0000202 := by
    unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel
  have dst : (errorOut first 68).header.dst = 0xC0000201 := by
    unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel
  have ttl : (errorOut first 68).header.ttl = 64 := by
    unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel
  have hosts : (errorContext4 (hostAt mtu) supports).host = hostAddresses testCfg := rfl
  refine ⟨.inl ?_, fun h => (by cases h), ?_, ?_, ?_, ?_, ?_,
    ⟨_, error_encodes first 68 (.inl rfl)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · unfold V4HeaderTrusted ChecksumVerifies; cases first <;> decide +kernel
  · show ¬ Icmp4ErrorSuppressed false (errorContext4 testCfg supports).srcIsBroadcast _
    unfold errorContext4 Icmp4ErrorSuppressed Icmp4ErrorForbidden
    simp only [v4IsMulticast, v4IsLimitedBroadcast, v4IsThisNetwork, v4IsLoopback, v4IsClassE,
      Bool.false_eq_true]
    cases first <;> decide +kernel
  · show ¬ (testCfg.broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (about first))).toNat) = true)
    cases first <;> decide +kernel
  · show testCfg.local4 (natBytes 4 (errorOut first 68).header.src.toNat) = true
    rw [src]; decide +kernel
  · unfold Ipv4HostMaySend
    rw [hosts, src, dst, ttl]
    refine ⟨by decide, .inl ?_, ?_, fun _ => ?_, fun h => nomatch h⟩
    · unfold hostAddresses testCfg v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast hostIp4 dirBcast4
      decide +kernel
    · unfold v4IsThisNetwork; decide +kernel
    · unfold v4IsLoopback; decide +kernel
  · unfold Ipv4Whole errorOut Host.Witness.sentAs; cases first <;> decide +kernel
  · unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel
  · rw [dst]; cases first <;> decide +kernel
  · rw [error_payload_is]; exact message_encodes first
  · cases first with
    | true => exact ⟨by decide +kernel, by decide +kernel, _, rfl⟩
    | false =>
      refine ⟨⟨FictionetSpec.Ip.Witness.meaningOf (about false), by decide +kernel, ?_, ?_⟩, ?_, _, rfl⟩
      · rw [hosts]
        have src : (FictionetSpec.Ip.Witness.meaningOf (about false)).header.src = 0xC0000201 := by
          decide +kernel
        have dst : (FictionetSpec.Ip.Witness.meaningOf (about false)).header.dst = 0xC0000202 := by
          decide +kernel
        refine ⟨?_, ?_, ?_⟩
        · rw [dst]
          refine ⟨fun h => ?_, .inl ?_⟩
          · unfold v4IsLoopback at h; exact absurd h.2 (by decide +kernel)
          · show testCfg.local4 _ = true
            decide +kernel
        · rw [src]
          unfold Ipv4SourceInvalid v4IsLimitedBroadcast v4IsMulticast v4IsLoopback hostAddresses testCfg
            hostIp4 dirBcast4
          decide +kernel
        · unfold Ipv4IncompleteSourceRoute; decide +kernel
      · decide +kernel
      · have : v4Protocol (about false) = 17 := by decide +kernel
        show supports (v4Protocol (about false)) = true
        rw [this]; exact udp
  · cases first
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩

/-- The error with 40 octets of quote is the whole one cut to 68 octets. -/
theorem error_cut (first : Bool) :
    QuoteCut 68 (about first) (errorOut first 68) (errorOut first 40) := by
  refine ⟨by cases first <;> decide +kernel, error_options first 68 (.inl rfl), ?_, ?_⟩
  all_goals
    unfold errorOut Host.Witness.sentAs
    cases first <;> decide +kernel

theorem error_carried (first : Bool) : Carries4Reply 68 (errorOut first 40) [errorFrame first 40] :=
  .inl ⟨_, rfl, ⟨error_encodes first 40 (.inr rfl), by
    unfold errorOut Host.Witness.sentAs; cases first <;> decide +kernel⟩, by
    cases first <;> decide +kernel⟩

/-! ### Destination Unreachable -/

/-- Allowed: the quote is cut to exactly the MTU. -/
theorem unreachable_cut_allowed :
    HandBack4 (hostAt 68) initPaths (about false) .unicast .noPort [errorFrame false 40] := by
  have orig : datagram4 (about false) = about false := by decide +kernel
  refine .inr ⟨errorOut false 68, errorOut false 40, errorX false, ?_⟩
  dsimp only
  rw [limit_is 68 _ rfl, orig]
  refine ⟨.inr (error_cut false), error_carried false, ?_⟩
  have direct : broadcastTo4 (hostAt 68) (destination4 (about false)) = false := by
    unfold broadcastTo4 hostAt testCfg dirBcast4; decide +kernel
  rw [direct]
  exact error_response 68 false _ (by decide +kernel)

private theorem unreachable_least : least (datagram4 (about false)) = 68 := by decide +kernel

/-- Refused: one frame longer than the MTU, here the whole error. -/
theorem unreachable_too_long_refused :
    ¬ HandBack4 (hostAt 68) initPaths (about false) .unicast .noPort [errorFrame false 68] := by
  intro back
  obtain ⟨k, four, fits, _⟩ := handBack4_one_frame back
  rw [limit_is 68 k four] at fits
  exact absurd fits (by decide +kernel)

/-- Refused: the quote cut one octet shorter than an MTU of 68 allows. -/
theorem unreachable_cut_shorter_refused :
    ¬ HandBack4 (hostAt 68) initPaths (about false) .unicast .noPort [errorFrame false 39] := by
  intro back
  obtain ⟨k, four, _, short⟩ := handBack4_one_frame back
  rw [limit_is 68 k four, unreachable_least] at short
  have : (errorFrame false 39).bytes.length = 67 := by decide +kernel
  omega

/-- Refused: a cut where the least quote fits, an MTU of 96. -/
theorem unreachable_needless_cut_refused :
    ¬ HandBack4 (hostAt 96) initPaths (about false) .unicast .noPort [errorFrame false 67] := by
  intro back
  obtain ⟨k, four, _, short⟩ := handBack4_one_frame back
  rw [limit_is 96 k four, unreachable_least] at short
  have : (errorFrame false 67).bytes.length = 95 := by decide +kernel
  omega

/-- Refused: a wrong header checksum. -/
theorem unreachable_wrong_checksum_refused :
    ¬ HandBack4 (hostAt 68) initPaths (about false) .unicast .noPort [wrongSum false 40] := by
  rintro (none_ | ⟨full, out, x, _, carried, _⟩)
  · cases none_
  · exact wrong_checksum_refused (by decide +kernel) carried

/-! ### Time Exceeded -/

/-- The first fragment, as the host keeps it. -/
def zero : Zero :=
  { header := (about true).take 60, nextHeaderField := 0, nextHeader := 0, invoking := about true,
    reportable := true, linkGroup := false }

def slot : Reassembly :=
  { first := 0, deadline := 60000, fragments := [], last := none, zero := some zero, abandoned := false }

def key : Key := Host.key4 (about true)

def held : State := { initState with reasm := [(key, slot)] }

/-- What the end of the reassembly leaves with `f` owed. -/
def ended (f : StackBoundary.Frame) : State := { initState with owed := [f] }

/-- Allowed: the quote is cut to exactly the MTU. -/
theorem exceeded_cut_allowed :
    Step (hostAt 68) testCh held (.expireReasm4 60000 key [errorFrame true 40])
      (ended (errorFrame true 40)) := by
  refine ⟨slot, by simp [held], ⟨_, _, _, _, rfl⟩, Nat.le_refl _, not_finished_of_last_none _ rfl,
    .inr ⟨by simp, zero, errorOut true 68, errorOut true 40, errorX true, rfl, rfl, ?_, ?_⟩, ?_⟩
  · unfold zeroNoErrorAbout4 zero; decide +kernel
  · dsimp only
    rw [show held.paths = initPaths from rfl, limit_is 68 _ rfl]
    refine ⟨.inr (error_cut true), error_carried true, ?_⟩
    have direct : broadcastTo4 (hostAt 68) (destination4 zero.header) = false := by
      unfold broadcastTo4 hostAt testCfg dirBcast4; decide +kernel
    rw [direct]
    exact error_response 68 true _ (by decide +kernel)
  · simp [ended, held, initState]

private theorem held_zero {r : Reassembly} {z : Zero} (member : (key, r) ∈ held.reasm)
    (is : r.zero = some z) : least z.invoking = 68 := by
  have : r = slot := by simpa [held] using member
  subst this
  cases is
  decide +kernel

/-- Refused: one frame longer than the MTU, here the whole error. -/
theorem exceeded_too_long_refused :
    ¬ ∃ q', Step (hostAt 68) testCh held (.expireReasm4 60000 key [errorFrame true 68]) q' := by
  rintro ⟨q', step⟩
  obtain ⟨_, _, _, _, k, four, fits, _⟩ := expireReasm4_one_frame step
  rw [show held.paths = initPaths from rfl, limit_is 68 k four] at fits
  exact absurd fits (by decide +kernel)

/-- Refused: the quote cut one octet shorter than an MTU of 68 allows. -/
theorem exceeded_cut_shorter_refused :
    ¬ ∃ q', Step (hostAt 68) testCh held (.expireReasm4 60000 key [errorFrame true 39]) q' := by
  rintro ⟨q', step⟩
  obtain ⟨_, _, member, is, k, four, _, short⟩ := expireReasm4_one_frame step
  rw [show held.paths = initPaths from rfl, limit_is 68 k four, held_zero member is] at short
  have : (errorFrame true 39).bytes.length = 67 := by decide +kernel
  omega

/-- Refused: a cut where the least quote fits, an MTU of 96. -/
theorem exceeded_needless_cut_refused :
    ¬ ∃ q', Step (hostAt 96) testCh held (.expireReasm4 60000 key [errorFrame true 67]) q' := by
  rintro ⟨q', step⟩
  obtain ⟨_, _, member, is, k, four, _, short⟩ := expireReasm4_one_frame step
  rw [show held.paths = initPaths from rfl, limit_is 96 k four, held_zero member is] at short
  have : (errorFrame true 67).bytes.length = 95 := by decide +kernel
  omega

/-- Refused: a wrong header checksum. -/
theorem exceeded_wrong_checksum_refused :
    ¬ ∃ q', Step (hostAt 68) testCh held (.expireReasm4 60000 key [wrongSum true 40]) q' := by
  rintro ⟨q', _, _, _, _, _, ⟨none_, _⟩ | ⟨_, _, _, _, _, _, _, _, _, carried, _⟩, _⟩
  · cases none_
  · exact wrong_checksum_refused (by decide +kernel) carried

end FictionetSpec.Ip.Host.Whole.QuoteCutWitnesses
