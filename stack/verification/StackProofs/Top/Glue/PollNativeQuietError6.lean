import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Top.Form.FirstHop

/-! # Why the host sends no ICMPv6 error about a packet

A packet accepted for a transport protocol always decodes, and each way in which the native
report stays silent is one of five reasons. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The only reasons for no ICMPv6 error about the packet `p` that came at `now` (`group`: in a
link multicast or broadcast frame): RFC 4443 2.4 (e) forbids it, the limit on the rate of errors
(2.4 (f)), the ring of owed messages is full, there is no first hop to the source, or the host
holds no address to send from. -/
def QuietError6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (q : Whole.State) (now : Nat) (p : List UInt8) (group : Bool) : Prop :=
  Icmp6ErrorForbidden ⟨p, group, cfg.anycast6 (source6 p), false⟩ false ∨
  ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond
    ((q.errors6 ++ [now]).map (· / ipChoices.tickMs)) ∨
  q.ring ≤ q.owed.length ∨
  (¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths now
    ⟨true, destination6 p, source6 p, 0⟩ hop) ∨
  ¬ ∃ a, (nodeAddresses cfg).ownUnicast a

/-- The only reasons for no Time Exceeded when the IPv6 reassembly `r` ends at `now` (RFC 8200 4.5):
its first fragment did not come, fragments overlapped, or one of `QuietError6`. -/
def QuietEnd6 (cfg : HostConfig) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (q : Whole.State) (now : Nat) (r : Reassembly) : Prop :=
  r.zero = none ∨ r.abandoned = true ∨
  ∃ z, r.zero = some z ∧ QuietError6 cfg r4 r6 q now z.invoking z.linkGroup

/-- A packet accepted for a protocol other than IPsec decodes to that protocol. -/
theorem accepted6_decodes {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} (p : Slice U8) {protocol position : Nat}
    (accepted : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) protocol position)
    (esp : protocol ≠ 50) (ah : protocol ≠ 51) :
    ∃ h pr at_, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h) ∧
      h.tail = .Upper pr at_ ∧ pr.val = protocol := by
  obtain ⟨decoded, run, spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases decoded with
  | Err e =>
    have := reasm_not_acc_of_decode_err c e4 e6 g4 g6 _ e (by cases e <;> exact spec) _ _ accepted
    omega
  | Ok h =>
    obtain ⟨well, -, -, -, -, jumbo, -⟩ := native_v6_decode_ok_readback p h run
    have agrees := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) well.2.2 jumbo well.1 well.2.1
      (native_v6_decode_ok_option_limit p h run)
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [run, WP.spec_ok] at shown
    have result := shown.1
    have walked := accepted.2.2
    cases tail : h.tail with
    | Upper pr at_ =>
      rw [tail] at result
      have := (agrees.upper _ _ result).symm.trans walked
      injection this with same
      exact ⟨h, pr, at_, run, tail, same⟩
    | Ipsec pr at_ =>
      rw [tail] at result
      obtain ⟨ipsec, walk⟩ := agrees.ipsec _ _ result
      have := walk.symm.trans walked
      injection this with same
      omega
    | NoNext at_ =>
      rw [tail] at result
      cases (agrees.no_next _ result).symm.trans walked
    | Fragment at_ =>
      rw [tail] at result
      obtain ⟨_, _, walk⟩ := agrees.fragment _ result
      cases walk.symm.trans walked

/-- With no route in the native lookup there is no first hop, whatever the IPv4 routes. -/
theorem noFirstHop6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths} {now : U64} {dst : U128}
    {src : List UInt8} {tos : Nat} (kept : ConfiguredPaths c redirect paths)
    (route : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val none)
    (none : hop6Of c.gateway6 e6 dst = none) :
    ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have first := kept.firstHop6 e4 e6 g4 g6 src dst tos
  rw [none] at first
  rintro ⟨hop, found⟩
  cases found with
  | onLink here => exact first ⟨_, .onLink here⟩
  | cached e remote found usable legal => exact first ⟨_, .cached e remote found usable legal⟩
  | static4 _ v4 => cases v4
  | static6 _ _ _ _ matched =>
    obtain ⟨r, member, matches_, -⟩ := matched
    rw [show addr6 (natBytes 16 dst.val) = dst.bv from addr6_natBytes dst] at matches_
    exact route r member matches_
  | byDefault _ remote noEntry _ listed usable legal =>
    exact first ⟨_, .byDefault _ remote noEntry listed usable legal⟩

/-- An IPv6 first hop depends on the cached routes only through the entry of its own path. -/
theorem noFirstHop6_of_route {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {paths paths_ : HostPaths} {now : Nat} {k : PathKey} (six : k.ipv6 = true)
    (route : paths_.route k = paths.route k)
    (none : ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 paths now k hop) :
    ¬ ∃ hop, OrderedFirstHopWithStatic cfg r4 r6 paths_ now k hop := by
  have never (st : HostPaths) (g : List UInt8) : ¬ Replaceable cfg st k.ipv6 g := by
    rw [six]; exact fun h => nomatch h.1
  rintro ⟨hop, found⟩
  apply none
  cases found with
  | onLink here => exact ⟨_, .onLink here⟩
  | cached e remote found _ legal => exact ⟨_, .cached e remote (route ▸ found) (never _ _) legal⟩
  | static4 _ v4 => rw [six] at v4; cases v4
  | static6 nh v6 remote noEntry matched legal =>
    exact ⟨_, .static6 nh v6 remote
      (fun e he => absurd (noEntry e (route.trans he)) (six ▸ never _ _)) matched legal⟩
  | byDefault _ remote noEntry noStatic listed _ legal =>
    exact ⟨_, .byDefault _ remote (fun e he => absurd (noEntry e (route.trans he)) (never _ _))
      noStatic listed (never _ _) legal⟩

/-- A host with no IPv6 address holds no address to send from. -/
theorem noOwn6 (c : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128) :
    ¬ ∃ a, (nodeAddresses (hostOf c e4 [] g4 g6)).ownUnicast a := by
  rintro ⟨a, own⟩
  simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf] at own

/-- What the native report says when it owes nothing, read as one of the five reasons. -/
theorem QuietError6.of_report {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : now.val = s.host.now.val) {cast : fictionet_interface_packets.LinkCast}
    {p : List UInt8} (long : 40 ≤ p.length)
    (silent :
      let srcU : U128 := ⟨BitVec.ofNat 128 (v6Src p)⟩
      v6Src p = 0 ∨ v6Src p = 1 ∨ v6IsMulticast (v6Src p) = true ∨
      (v6IsMulticast (v6Dst p) = true ∨ cast ≠ .Unicast) ∨ e6 = [] ∨
      hop6Of ((selectRoute6 r6 srcU s.host.now).getD c.gateway6) e6 srcU = none ∨
      s.host.icmp.len.val = s.host.icmp.count.val ∨
      ¬ Icmp6RateLimited 9 1 ((q.errors6 ++ [now.val]).map (· / 100))) :
    QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 q now.val p (IpLayerV4.castOf cast != .unicast) := by
  rcases silent with zero | one | group | group | none | noHop | full | limit
  · exact .inl (.inr (.inr (.inr (.inl zero))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, one⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl group)))))
  · refine .inl (.inr (.inr (.inl ⟨rfl, group.imp_right fun other => ?_⟩)))
    cases cast <;> first | exact absurd rfl other | rfl
  · subst none; exact .inr (.inr (.inr (.inr (noOwn6 c e4 g4 g6))))
  · refine .inr (.inr (.inr (.inl ?_)))
    have longest := selectRoute6_longest_prefix s.host.routes6.to_slice s.host.routes6_len
      ⟨BitVec.ofNat 128 (v6Src p)⟩ s.host.now
    have rows : s.host.routes6.to_slice.val.take s.host.routes6_len.val = r6 := by
      simpa only [Array.val_to_slice, liveRoutes6] using inv.routes6Take
    rw [rows] at longest
    cases chosen : selectRoute6 r6 ⟨BitVec.ofNat 128 (v6Src p)⟩ s.host.now with
    | some gw =>
      rw [chosen, Option.getD_some] at noHop
      have := selectRoute6_nonzero r6 _ s.host.now chosen
      unfold hop6Of at noHop
      split_ifs at noHop
    | none =>
      rw [chosen] at longest noHop
      have := noFirstHop6 (e4 := e4) (r4 := r4) (g4 := g4) (g6 := g6) (src := destination6 p) (tos := 0)
        inv.paths longest noHop
      rw [clock, source6_eq p long]
      have value : (⟨BitVec.ofNat 128 (v6Src p)⟩ : U128).val = v6Src p :=
        Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 8 16)
      rwa [value] at this
  · refine .inr (.inr (.inl ?_))
    rw [inv.ringFrozen, inv.owed.frames_len, full]
  · exact .inr (.inl limit)

#print axioms QuietError6.of_report

end StackGlue.Poll
