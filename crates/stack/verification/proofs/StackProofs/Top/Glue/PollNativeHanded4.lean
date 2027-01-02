import StackProofs.Top.Glue.PollNativeRefusedReason4
import StackProofs.Top.Glue.PollNativeArrivalKinds4

/-! # A datagram handed up is one the host may answer for, and what the answer to its refusal is

`HandedUp4` says that a datagram for an address of the host is still sound, not of ICMP and from a
source the host takes datagrams from when the transport hands it back in the same call.
`RefusalAnswer4` reads the answer on the state of the rules, and `BackSaid4` the event that says it, or that the memory refused it. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im}
  {q : Whole.State} {st : IpEvolvedState}

/-- What is taken in for a datagram reads only its two addresses. -/
theorem takenFor4_same {host : StackDifftest.StackHost im} {p w : List UInt8} (from_ : source4 w = source4 p)
    (to_ : destination4 w = destination4 p) : takenFor4 host w = takenFor4 host p := by
  have word (off : Nat) (same : slice w off 4 = slice p off 4) : be32 w off = be32 p off := by
    rw [← beNat_slice4, same, beNat_slice4]
  unfold takenFor4 wireSource4 wireDestination4
  rw [show v4Src w = v4Src p from word 12 from_, show v4Dst w = v4Dst p from word 16 to_]

/-- With no route it does not read the clock. -/
theorem takenFor4_clock (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) {at_ : U64}
    (still : r4 = [] ∨ at_ = s.host.now) (p : List UInt8) :
    takenFor4 { s.host with now := at_ } p = takenFor4 s.host p := by
  rcases still with none_ | same
  · obtain ⟨_, _, _, listed⟩ := inv.reading
    have empty : (ipAdmissionView s.host).tried4 = [] := listed.trans none_
    have takes (a : U32) : (ipAdmissionView { s.host with now := at_ }).takes4 a =
        (ipAdmissionView s.host).takes4 a := by
      unfold IpAdmissionView.takes4
      rw [empty, show (ipAdmissionView { s.host with now := at_ }).tried4 = [] from empty]
      rfl
    unfold takenFor4 IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4
    rw [takes]
    rfl
  · rw [same]

/-- A datagram taken while the host acquires its address is for no address the host holds or takes in. -/
theorem acquired4_not_local {cfg : HostConfig} {address : TakenAddress} {acquiring : Bool} {p : List UInt8}
    {link : StackBoundary.LinkCast} (acquired : AcceptedAcquiring4 cfg acquiring p link true)
    (outside : ¬ Addressed4 (hostConfigTaking cfg address) p link) :
    (hostConfigTaking cfg address).local4 (destination4 p) = false := by
  obtain ⟨well_formed, clean, d, meaning, takes⟩ := acquired
  obtain ⟨d', _, meaning', _, _, dst, src⟩ := meaning4 p well_formed clean.1
  obtain rfl : d = d' := Option.some.inj (meaning.symm.trans meaning')
  obtain ⟨_, unicast, _, _, _, _, _, loop, _, _, _, _, source⟩ := takes
  rw [dst] at loop
  rw [src] at source
  rw [Bool.eq_false_iff]
  intro own
  have long := well_formed.1
  have length : (destination4 p).length = 4 := by
    simp only [destination4, slice, List.length_take, List.length_drop]; omega
  refine outside ((addressed4_iff _ p link long).mpr ⟨⟨fun on => loop on.2, .inl ((own4_iff _ _ length).mpr own)⟩, ?_,
    fun broad => by rw [decide_eq_true_eq] at unicast; rw [unicast] at broad; cases broad⟩)
  rintro (limited | directed | linkLocal | group | inside | ⟨_, reject, held⟩)
  · exact source (.inl limited)
  · exact source (.inr (.inl directed))
  · exact source (.inr (.inr (.inl linkLocal)))
  · exact source (.inr (.inr (.inr (.inl group))))
  · exact source (.inr (.inr (.inr (.inr (.inl inside)))))
  · obtain ⟨rejects, nothing⟩ := Bool.and_eq_true_iff.mp
      (show (cfg.rejectOwnSource4 && address.v4.isNone) = true from reject)
    have wide : (cfg.local4 (natBytes 4 (addr4 (source4 p)).toNat) ||
      address.names4 (natBytes 4 (addr4 (source4 p)).toNat)) = true := held
    rw [TakenAddress.names4, Option.isNone_iff_eq_none.mp nothing, Option.any_none, Bool.or_false] at wide
    exact source (.inr (.inr (.inr (.inr (.inr ⟨rfl, rejects, wide⟩)))))

/-- The datagram `w` handed up by `host`, when the transport hands it back in the call at `now`. -/
def HandedUp4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : StackDifftest.StackHost im) (now : U64) (w : List UInt8) : Prop :=
  ∀ at_ : U64, at_.val = max (callTime now) host.now.val →
    let cfg := hostTaking4 c e4 e6 g4 g6 { host with now := at_ } w
    cfg.local4 (destination4 w) = true → Handed4 cfg w

/-- The host that judges it then is the one that accepted the packet `p`. -/
theorem HandedUp4.of_arrival (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) {now : U64}
    (entered : r4 = [] ∨ (callNow now).val ≤ s.host.now.val) {p w : List UInt8} (from_ : source4 w = source4 p)
    (to_ : destination4 w = destination4 p)
    (handed : (hostTaking4 c e4 e6 g4 g6 s.host p).local4 (destination4 p) = true →
      Handed4 (hostTaking4 c e4 e6 g4 g6 s.host p) w) : HandedUp4 c e4 e6 g4 g6 s.host now w := by
  intro at_ is
  change at_.val = max (min now.val (U64.max - 1)) s.host.now.val at is
  have same : hostTaking4 c e4 e6 g4 g6 { s.host with now := at_ } w = hostTaking4 c e4 e6 g4 g6 s.host p := by
    unfold hostTaking4
    rw [takenFor4_clock inv (entered.imp id fun le => UScalar.eq_of_val_eq (by rw [callNow_val] at le; omega)),
      takenFor4_same from_ to_]
  dsimp only
  rw [same, to_]
  exact handed

/-- What the rules' host owes about the refused datagram `p` at the clock `at_`, `past` being when
the errors before were owed: with none there is a reason, and one that is owed comes from the address `p` was sent to,
has at most 576 octets and goes to a first hop of its own path. -/
structure RefusalAnswer4 (c₀ : Config) (st : IpEvolvedState) (past : List Nat) (at_ : U64) (p : List UInt8)
    (link : StackBoundary.LinkCast) (owe : List StackBoundary.Frame) : Prop where
  version : byteAt p 0 / 16 = 4
  silent : owe = [] → let cfg := hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)
    (Icmp4ErrorForbidden (errorContext4 cfg cfg.upper4).srcIsBroadcast
        ⟨datagram4 p, link, broadcastTo4 cfg (destination4 p)⟩ ∨
      (errorContext4 cfg cfg.upper4).host.directedBroadcast (addr4 (destination4 p))) ∨
    cfg.local4 (destination4 p) = false ∨
    link = .multicast ∨
    ¬ Icmp6RateLimited ipChoices.burst ipChoices.perSecond ((past ++ [at_.val]).map (· / ipChoices.tickMs)) ∨
    st.q.ring ≤ st.q.messages ∨
    ¬ ∃ hop, OrderedFirstHopWithStatic cfg st.tried4 st.tried6 st.q.paths at_.val
      ⟨false, destination4 p, source4 p, 0⟩ hop
  routed : RoutedOwe4 (st.hostConfig c₀) (st.takenFor4 at_ p) st.tried4 st.tried6 st.q.paths
    at_.val owe
  from_ : ∀ f ∈ owe, source4 f.bytes = destination4 p ∧ f.bytes.length ≤ 576

/-- The native answer, read on the state of the rules. -/
theorem _root_.IpLayerTop.RefusedMessage4.answer {host : StackDifftest.StackHost im} {past : List Nat} {at_ : U64}
    {p : List UInt8}
    {link : StackBoundary.LinkCast} {limit limit' : icmp.Limit} {owe : List StackBoundary.Frame}
    (message : RefusedMessage4 (hostTaking4 c e4 e6 g4 g6 host p) r4 r6 st.q at_.val p link false limit limit' owe)
    (config : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routes4 : st.tried4 = r4) (routes6 : st.tried6 = r6)
    (taken : takenFor4 host p = st.takenFor4 at_ p) (version : byteAt p 0 / 16 = 4)
    (handed : (hostTaking4 c e4 e6 g4 g6 host p).local4 (destination4 p) = true →
      Handed4 (hostTaking4 c e4 e6 g4 g6 host p) p)
    (counted : ErrorsCounted limit at_.val past) : RefusalAnswer4 c₀ st past at_ p link owe := by
  subst routes4 routes6
  have same : hostTaking4 c e4 e6 g4 g6 host p = hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p) := by
    unfold hostTaking4; rw [config, taken]
  rw [same] at message handed
  refine ⟨version, fun none_ => ?_, fun f inside => ?_, message.from_⟩
  swap
  · obtain ⟨four, first⟩ := message.routed f inside
    have asked := key4_words (message.long (List.ne_nil_of_mem inside))
    exact ⟨four, taken ▸ IpAdmissionView.arrivesFor4_onlySelf
      ((message.from_ f inside).1.trans (congrArg PathKey.destination asked)), first⟩
  cases own : (hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)).local4 (destination4 p) with
  | false => exact .inr (.inl own)
  | true =>
    exact (message.silent none_ (handed own) past counted).imp id
      (.imp id (.imp id (.imp And.right id)))

/-- What the event `ev` says at `at_` of the refused datagram `p`: it owes what the rules' host owes, or the memory refused the error,
which was due. -/
inductive BackSaid4 (c₀ : Config) (st : IpEvolvedState) (past : List Nat) (at_ : U64) (p : List UInt8) (link : StackBoundary.LinkCast)
    (why : HandBack) : Whole.Ev → Whole.State → Prop
  | owes {owe : List StackBoundary.Frame} (answer : RefusalAnswer4 c₀ st past at_ p link owe) :
      BackSaid4 c₀ st past at_ p link why (.handBack4 at_.val p link why owe) { st.q with owed := st.q.owed ++ owe }
  | lost {no : Machines.Storage.Refusal} (version : byteAt p 0 / 16 = 4)
      (due : ¬ NoErrorBack4 (hostConfigTaking (st.hostConfig c₀) (st.takenFor4 at_ p)) st.tried4 st.tried6 st.q at_.val p link false []) :
      BackSaid4 c₀ st past at_ p link why (.refused (.handedBack at_.val p link why) no)
        { st.q with refused := st.q.refused ++ [no] }

/-- A datagram that the events `es` from `st` to the state with `q'` hand back is handed back by one of
them, and answered so at the state it is handed back at. The others hand none back. -/
def RefusalsAnswered4 (c₀ : Config) (st : IpEvolvedState) (past : List Nat) (above : List Whole.FromTransport)
    (es : List IpNativeRoutedEv) (q' : Whole.State) : Prop :=
  ∀ p link why, .handBack p link why ∈ above → ∃ (pre : List IpNativeRoutedEv) (at_ : U64)
      (ev : Whole.Ev) (tail : List IpNativeRoutedEv) (q1 q2 : Whole.State) (e : IpNativeRoutedEv),
    e = arrivalEv4 ev at_ (({ st with q := q1 } : IpEvolvedState).takenFor4 at_ p) none ∧
    es = pre ++ e :: tail ∧
    RunsAnswered4 c₀ st pre { st with q := q1 } ∧
    IpNativeRoutedStep c₀ { st with q := q1 } e { st with q := q2 } ∧
    RunsAnswered4 c₀ { st with q := q2 } tail { st with q := q' } ∧
    (∀ x ∈ pre, HandsNoneBack c₀ x) ∧ (∀ x ∈ tail, HandsNoneBack c₀ x) ∧
    BackSaid4 c₀ { st with q := q1 } past at_ p link why ev q2

end StackGlue.Poll
