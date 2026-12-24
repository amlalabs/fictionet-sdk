import LayerIpAcceptance.Runs.Arrive6
import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpTakenAccept
import StackProofs.Top.Glue.PollEntryIpTakenPaths
import StackProofs.Top.Glue.PollNativeEchoReply6
import StackProofs.Top.Glue.PollNativeOwedHop6Route

/-! # What becomes of an Echo Request

The reply goes to a first hop of its own path, and it is absent only for a reason of `EchoDrop6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}

/-- An asker for whom the host has no router and no static route has no first hop by the rules. -/
theorem no_first_hop6 {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths} {now : Nat} {asker : U128}
    (kept : ConfiguredPaths c redirect paths) (none_ : hop6Of c.gateway6 e6 asker = none)
    (longest : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (natBytes 16 asker.val)) now none)
    (source : List UInt8) (address : Option U128) :
    ¬ ∃ hop, OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 paths now
      ⟨true, source, natBytes 16 asker.val, 0⟩ hop := by
  rintro ⟨hop, ordered⟩
  have first := kept.firstHop6 e4 e6 g4 g6 source asker 0
  rw [none_] at first
  refine first ⟨hop, (firstHop6_taking (taken := { v6 := address }) rfl).mp ?_⟩
  cases ordered with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | static4 _ four => cases four
  | static6 _ _ _ _ matched =>
    obtain ⟨r, member, matches_, _⟩ := matched
    exact absurd matches_ (longest r member)
  | byDefault _ remote noEntry _ listed usable legal => exact .byDefault _ remote noEntry listed usable legal

/-- Whether an asker has a first hop does not depend on the address the reply goes from. -/
theorem first_hop6_any_source {redirect : Option (U32 × U32 × U8 × U32)} {paths : HostPaths} {now : Nat} {asker : U128}
    (kept : ConfiguredPaths c redirect paths) (clean : IpNativeStaticRoutes6Clean r6 paths) {source : List UInt8}
    {address : Option U128}
    (there : ∃ hop, OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 paths now
      ⟨true, source, natBytes 16 asker.val, 0⟩ hop) (other : List UInt8) :
    ∃ hop, OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 paths now
      ⟨true, other, natBytes 16 asker.val, 0⟩ hop := by
  by_cases unrouted : LongestPrefixRoute6 (r6.map toSpecRoute6) (addr6 (natBytes 16 asker.val)) now none
  · cases router : hop6Of c.gateway6 e6 asker with
    | none => exact absurd there (no_first_hop6 kept router unrouted source address)
    | some y =>
      have first := kept.firstHop6 e4 e6 g4 g6 other asker 0
      rw [router] at first
      have first := (firstHop6_taking (taken := { v6 := address }) rfl).mpr first
      generalize natBytes 16 y.val = hop at first
      cases first with
      | onLink here => exact ⟨_, .onLink here⟩
      | cached e remote found usable legal => exact ⟨_, .cached e remote found usable legal⟩
      | byDefault _ remote noEntry listed usable legal =>
        exact ⟨_, .byDefault _ remote noEntry ((ite_eq_left rfl).mpr unrouted) listed usable legal⟩
  · have nonempty : r6 ≠ [] := by
      rintro rfl
      exact unrouted fun _ member => (List.not_mem_nil member).elim
    have empty (from_ : List UInt8) := clean.route_v6_none nonempty (k := ⟨true, from_, natBytes 16 asker.val, 0⟩) rfl
    obtain ⟨hop, ordered⟩ := there
    cases ordered with
    | onLink here => exact ⟨_, .onLink here⟩
    | cached e _ found => rw [empty] at found; cases found
    | static4 _ four => cases four
    | static6 nh _ remote _ matched legal =>
      exact ⟨_, .static6 nh rfl remote (fun e found => by rw [empty] at found; cases found) matched legal⟩
    | byDefault _ _ _ noStatic => exact absurd ((ite_eq_left rfl).mp noStatic) unrouted

/-- The host replies to an Echo Request, and to one to a group only when it has an address of its own to reply
from, or it owes nothing. -/
theorem echo6_replied {cfg : HostConfig} {ch : Choices} {now : Nat} {paths paths' : HostPaths}
    {sent6 : List (List UInt8 × List UInt8)}
    {frags frags' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat}
    (answer : Answer6 cfg ch now paths sent6 frags p position act owe frags' paths' had slots) (echo : EchoAt6 p position) :
    (∃ out, act = .reply out ∧ (v6IsMulticast (addr6 (destination6 p)).toNat = true →
      ∃ a, (nodeAddresses cfg).ownUnicast a)) ∨ (act = .discard ∧ owe = []) := by
  obtain ⟨right, c, id, sq, data, echo⟩ := echo
  obtain ⟨x, refused, meaning, _, allowed, rest⟩ := answer.1 right
  obtain rfl := Option.some.inj (meaning.symm.trans echo)
  obtain ⟨-, allowed⟩ := allowed
  split at allowed
  · obtain rfl := allowed
    exact .inr ⟨rfl, rest.1⟩
  · rcases allowed with ⟨out, made, _, _, _, _, _, _, _, _, _, _, own, _⟩ | ⟨rfl, _⟩
    · exact .inl ⟨out, made, fun group => ⟨_, (own (.inl group)).2.1⟩⟩
    · exact .inr ⟨rfl, rest.1⟩

/-- An address taken in comes to a host that has one of its own, so it gives none to a host without. -/
theorem noOwnUnicast6_taking {address : Option U128} (fits : ({ v6 := address } : TakenAddress).Fits6 e6) :
    (∃ a, (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })).ownUnicast a) ↔
      ∃ a, (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast a := by
  refine ⟨fun ⟨a, own⟩ => ?_, fun ⟨a, own⟩ => ⟨a, Bool.or_eq_true_iff.2 (.inl own)⟩⟩
  cases address with
  | none => exact ⟨a, by rwa [hostConfigTaking_none] at own⟩
  | some d =>
    obtain ⟨e, held⟩ := List.exists_mem_of_ne_nil _ (fits.router rfl)
    refine ⟨e.address.bv, ?_⟩
    change (hostOf c e4 e6 g4 g6).own6 (natBytes 16 e.address.val) = true
    rw [hostOf_own6, List.any_eq_true]
    exact ⟨e, held, beq_self_eq_true _⟩

/-- The answer to an Echo Request goes to a first hop of its path, and it is absent only for a reason of
`EchoDrop6`. -/
theorem echo6_answer {q : Whole.State} {redirect : Option (U32 × U32 × U8 × U32)} {address : Option U128}
    (kept : ConfiguredPaths c redirect q.paths) (clean : IpNativeStaticRoutes6Clean r6 q.paths)
    (fits : ({ v6 := address } : TakenAddress).Fits6 e6) {p : List UInt8} {position most now : Nat} (accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) p 58 position)
    {cfg : HostConfig} {ch : Choices} {paths' : HostPaths}
    {frags' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)} {act : Icmp6Action}
    {owe : List StackBoundary.Frame} {had : Bool} {slots : Nat} {sg6 : Option U128}
    (answer : Answer6 cfg ch now q.paths q.sent6 q.sent6Frag p position act owe frags' paths' had slots)
    (addresses : nodeAddresses cfg = nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }))
    (echo : EchoRequest6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) p)
    (quiet : act = .discard → EchoAt6 p position → NoEchoReply6 c e4 e6 g4 g6 p)
    (reply : ∀ out, act = .reply out → EchoReply6 c e4 e6 r6 g4 g6 none q.aged most p position sg6 owe)
    (room : owe ≠ [] → q.owed.length < q.ring) :
    (∀ f ∈ owe, byteAt f.bytes 0 / 16 = 6 ∧
      OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 q.paths q.aged
        (Whole.key6 f.bytes) f.nextHop) ∧
    (owe = [] ↔ EchoDrop6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) q
      (∃ hop, OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) r4 r6 q.paths q.aged
        ⟨true, destination6 p, source6 p, 0⟩ hop) most p) := by
  have long : 40 ≤ p.length := accepted.1.1
  have alone : ∀ position', walked (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) p = .upper 58 position' →
      position' = position := fun position' walk => by
    have same := walk.symm.trans accepted.2.2
    injection same
  obtain ⟨position', walk, _, right, meaning⟩ := echo
  obtain rfl := alone position' walk
  obtain ⟨asker, asker_⟩ : ∃ asker : U128, source6 p = natBytes 16 asker.val :=
    ⟨⟨BitVec.ofNat 128 (v6Src p)⟩, by
      rw [source6_eq _ long]; exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt _ 8 16)).symm⟩
  obtain ⟨asked, asked_⟩ : ∃ asked : U128, destination6 p = natBytes 16 asked.val :=
    ⟨⟨BitVec.ofNat 128 (v6Dst p)⟩, by
      rw [destination6_eq _ long]; exact congrArg (natBytes 16) (Nat.mod_eq_of_lt (beNat_lt _ 24 16)).symm⟩
  have replied := echo6_replied answer ⟨right, meaning⟩
  have went : ∀ f ∈ owe, OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })
      r4 r6 q.paths q.aged (Whole.key6 f.bytes) f.nextHop := fun f member => by
    rcases replied with ⟨out, made, _⟩ | ⟨_, nothing⟩
    · exact ((reply out made).owed f member).1.firstHop kept clean address
    · rw [nothing] at member; cases member
  refine ⟨fun f member => ⟨?_, went f member⟩, ?_⟩
  · rcases replied with ⟨out, made, _⟩ | ⟨_, nothing⟩
    · exact ((reply out made).owed f member).1.version
    · rw [nothing] at member; cases member
  rcases replied with ⟨out, made, own⟩ | ⟨made, nothing⟩
  · have reply := reply out made
    refine ⟨fun none_ => ?_, fun drop => ?_⟩
    · rcases reply.silent none_ with ⟨static, asker', same, noHop⟩ | tooLong
      · refine .inr (.inr (.inr (.inl ?_)))
        have longest := reply.longest
        rw [static, same] at longest
        rw [same]
        exact no_first_hop6 kept noHop longest _ address
      · exact .inr (.inr (.inr (.inr (.inl ⟨_, walk, tooLong⟩))))
    · by_contra some_
      obtain ⟨f, member⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨frame, path, fits⟩ := reply.owed f member
      rcases drop with full | none_ | loop | noHop | ⟨position', walk', tooLong⟩ | ⟨group, none_⟩
      · exact absurd (room some_) (Nat.not_lt.mpr full)
      · exact reply.specified none_
      · rw [reply.remote] at loop; cases loop
      · obtain ⟨source, path⟩ := path
        have hop := went f member
        rw [path, asker_] at hop
        rw [asker_] at noHop
        exact noHop (first_hop6_any_source kept clean ⟨_, hop⟩ _)
      · obtain rfl := alone position' walk'
        exact absurd tooLong (Nat.not_lt.mpr fits)
      · rw [asked_, multicast6_natBytes _ (u128_lt _)] at group
        rw [asked_, addr6_natBytes, addresses] at own
        exact none_ (own group)
  · refine iff_of_true nothing ?_
    rcases quiet made ⟨right, meaning⟩ with none_ | loop | ⟨group, none_⟩
    · exact .inr (.inl none_)
    · exact .inr (.inr (.inl loop))
    · exact .inr (.inr (.inr (.inr (.inr ⟨group, fun own => none_ ((noOwnUnicast6_taking fits).1 own)⟩))))

#print axioms first_hop6_any_source
#print axioms echo6_replied
#print axioms noOwnUnicast6_taking
#print axioms echo6_answer

end StackGlue.Poll
