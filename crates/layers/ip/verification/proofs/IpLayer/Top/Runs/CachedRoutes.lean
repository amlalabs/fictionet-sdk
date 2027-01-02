import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.V4.Deliver.RedirectMessage
import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.TakenStep

/-! # Which event caches a route

Only a message sent and an ICMPv4 Redirect cache one. Every other event leaves the route cache with
no entry it did not have, and few change it at all (`movesRoute`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- The host event sends a message or takes a Redirect. -/
def cachesRoute : Whole.Ev → Prop
  | .send4 .. | .send6 .. | .out .. => True
  | .icmp4 _ p .. | .completeReasmIcmp4 _ _ p .. => IsRedirect4 p
  | _ => False

variable {cfg : HostConfig} {ch : Choices} {now : Nat} {st st' : HostPaths}

/-- The gateway and the quoted datagram of a Redirect, by its octets. -/
private theorem redirect_reads {m : List UInt8} {code : BitVec 8} {gateway : BitVec 32} {quoted : List UInt8}
    (meaning : icmp4Meaning m = some (.redirect code gateway quoted)) :
    icmpType m = 5 ∧ gateway = BitVec.ofNat 32 (be32 m 4) ∧ quoted = m.drop 8 := by
  unfold icmp4Meaning at meaning
  dsimp only at meaning
  iterate 5
    obtain ⟨-, other⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
    · cases other
  obtain ⟨type, same⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
  · cases same; exact ⟨type, rfl, rfl⟩
  iterate 6
    obtain ⟨-, other⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
    · cases other
  cases meaning

/-- The cached routes, and the routers that count as failed, are the same. -/
structure SameRouting (st st' : HostPaths) : Prop where
  routes : st'.routes = st.routes
  failed : st'.failed = st.failed

theorem SameRouting.refl (st : HostPaths) : SameRouting st st := ⟨rfl, rfl⟩

private theorem slice_be32 {m : List UInt8} {i : Nat} (long : i + 4 ≤ m.length) :
    natBytes 4 (BitVec.ofNat 32 (be32 m i)).toNat = slice m i 4 := by
  obtain ⟨a, b, c, d, same⟩ : ∃ a b c d, slice m i 4 = [a, b, c, d] :=
    ⟨m[i], m[i + 1], m[i + 2], m[i + 3], by
      refine List.ext_getElem? fun n => ?_
      simp only [slice, List.getElem?_take, List.getElem?_drop]
      rcases n with _ | _ | _ | _ | n <;> simp⟩
  have octet : ∀ n < 4, byteAt m (i + n) = byteAt [a, b, c, d] n := fun n small => by
    rw [← same]; simp [byteAt, slice, small]
  rw [same, ← Witness.natBytes4_be32 a b c d]
  simp [be32, beNat, List.range_succ, octet 1, octet 2, octet 3, show byteAt m i = _ from octet 0 (by omega)]

/-- An answer that follows a Redirect does as `RedirectKept4` says of the path that the Redirect quotes. -/
theorem answer4_redirect {p : List UInt8} {link : StackBoundary.LinkCast} {destination gateway : BitVec 32} {network : Bool}
    {owe : List StackBoundary.Frame} {cache : Pmtu4Cache} {longest : Nat}
    (answer : Answer4 cfg ch now st cache longest p link (.updateRoute destination gateway network) owe st') :
    let message := payload4 p
    28 ≤ message.length ∧ icmpType message = 5 ∧ RedirectKept4 cfg ch st (source4 p)
      ⟨false, slice message 20 4, slice message 24 4, byteAt message 9⟩ (slice message 4 4) st' := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, datagram, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · cases (wrong error).1
    · obtain ⟨x, _, meaning, -, _, _, _, _, allowed, -, kept⟩ := right (not_exists.mp error)
      have action := allowed.2.2.2
      have data : d.payload = payload4 p := by unfold ipv4Meaning at datagram; unfold payload4 v4HeaderLen at *; grind
      cases x with
      | redirect =>
        obtain ⟨-, quotes, same⟩ := by simpa only [reduceCtorEq, and_false, or_false] using action
        cases same
        obtain ⟨type, rfl, rfl⟩ := redirect_reads (data ▸ meaning)
        have long : 28 ≤ (payload4 p).length := by unfold quotedProtocol at quotes; grind
        have destination : v4Dst ((payload4 p).drop 8) = be32 (payload4 p) 24 := by
          rw [v4Dst, be32, be32, Witness.beNat_drop, List.drop_drop, ← Witness.beNat_drop]
        rw [destination, slice_be32 (by omega), slice_be32 (by omega)] at kept
        exact ⟨long, type, by simpa [source4, v4Tos, slice, byteAt] using kept⟩
      | _ => grind
  · cases (answer.2 takes).1

/-- Every other answer leaves the routes. -/
theorem answer4_routing {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action} {owe : List StackBoundary.Frame}
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now st cache longest p link act owe st') (stays : ∀ d g n, act ≠ .updateRoute d g n) : SameRouting st st' := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · exact (wrong error).2.2 ▸ .refl st
    · obtain ⟨_, _, -, -, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · exact is.2 ▸ .refl st
      · exact absurd rfl (stays _ _ _)
      · obtain ⟨-, is⟩ := is
        unfold TooBigReceived4 PathUpdated at is
        constructor <;> grind
      · exact is.2 ▸ .refl st
  · exact (answer.2 takes).2.2 ▸ .refl st

/-- An answer that changes the cached routes answers a Redirect. -/
theorem answer4_routes {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (control : v4Protocol p = 1)
    {cache : Pmtu4Cache} {longest : Nat} (answer : Answer4 cfg ch now st cache longest p link act owe st') :
        IsRedirect4 p ∨ st'.routes = st.routes := by
  by_cases follows : ∃ d g n, act = .updateRoute d g n
  · obtain ⟨_, _, _, rfl⟩ := follows
    obtain ⟨long, type, -⟩ := answer4_redirect answer
    exact .inl ⟨control, (byteAt_payload4 (by omega)).symm.trans type⟩
  · exact .inr (answer4_routing answer fun d g n is => follows ⟨d, g, n, is⟩).routes

private theorem cachedTooBig6_routing {slots : Nat} {k : PathKey} {reported : Nat} {sent : Bool}
    (is : cachedTooBig6 slots cfg st now k reported sent st') : SameRouting st st' := by
  unfold cachedTooBig6 TooBigReceived6 PathUpdated at is
  constructor <;> grind

theorem cachedTooBig6_routes {slots : Nat} {k : PathKey} {reported : Nat} {sent : Bool}
    (is : cachedTooBig6 slots cfg st now k reported sent st') : st'.routes = st.routes := (cachedTooBig6_routing is).routes

private theorem answer6_routing {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool}
    {slots : Nat} {room : Nat} {heldSource : List UInt8 → Bool}
    (is : Answer6 cfg ch now st sent6 frag room p position act owe frag' st' had slots heldSource) : SameRouting st st' := by
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
      (slice p position (limit6 p - position)) e
  · exact (is.2 wrong).2.2.2 ▸ .refl st
  · obtain ⟨x, _, -, -, -, is⟩ := is.1 (not_exists.mp wrong)
    unfold discardPaths6 echoReplyTooBigPaths6 at is
    grind [cachedTooBig6_routing, SameRouting.refl]

theorem answer6_routes {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool}
    {slots : Nat} {room : Nat} {heldSource : List UInt8 → Bool}
    (is : Answer6 cfg ch now st sent6 frag room p position act owe frag' st' had slots heldSource) :
    st'.routes = st.routes := (answer6_routing is).routes

/-- The host event may change the cached routes, or the routers that count as failed. -/
def movesRoute : Whole.Ev → Bool
  | .send4 .. | .send6 .. | .out .. | .icmp4 .. | .completeReasmIcmp4 .. | .advice .. | .linkFailure ..
  | .linkUnreachable .. => true
  | _ => false

theorem wholeStep_routing {q q' : Whole.State} {ev : Whole.Ev} (stays : movesRoute ev = false)
    (step : Whole.Step cfg ch q ev q') : SameRouting q.paths q'.paths := by
  cases ev with
  | send4 | send6 | out | icmp4 | completeReasmIcmp4 | advice | linkFailure | linkUnreachable => cases stays
  | icmp6 =>
    obtain ⟨-, _, _, _, -, answer, rfl⟩ := step
    exact answer6_routing answer
  | completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, _, _, _, -, answer, rfl⟩ := step
    exact answer6_routing answer
  | refused => exact step.elim
  | _ =>
    simp only [Whole.Step, Queued6, Whole.State.owe, Whole.Aged, HeldReleased, PathUpdated, PathReported, PmtuRaised,
      PathForgotten] at step
    constructor <;> grind [→ cachedTooBig6_routing, cases SameRouting]

theorem wholeStep_routes {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.Step cfg ch q ev q') :
    cachesRoute ev ∨ q'.paths.routes ⊆ q.paths.routes := by
  cases moves : movesRoute ev with
  | false => exact .inr ((wholeStep_routing moves step).routes ▸ List.Subset.refl _)
  | true =>
    cases ev with
    | send4 | send6 | out => exact .inl trivial
    | icmp4 =>
      obtain ⟨control, -, -, _, _, answer, -, rfl⟩ := step
      exact (answer4_routes control answer).imp_right fun same _ held => by exact same ▸ held
    | completeReasmIcmp4 =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, control, -, -, _, _, answer, -, rfl⟩ := step
      exact (answer4_routes control answer).imp_right fun same _ held => by exact same ▸ held
    | advice | linkFailure | linkUnreachable =>
      refine .inr ?_
      simp only [Whole.Step, AdviceReceived, GatewayAdvice, LinkFailureReceived, NextHopUnresolved] at step
      grind
    | _ => cases moves

theorem takenStep_error_routing {wide : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (error : hasTakenRule ev = true)
    (step : TakenStep wide cfg ch q ev q') : SameRouting q.paths q'.paths := by
  cases ev with
  | reject6 | handBack6 => obtain ⟨-, rfl⟩ := step; exact .refl _
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; exact .refl _
  | refused => rw [Whole.Loses.frame step]; exact .refl _
  | _ => cases error

theorem takenStep_routes {wide : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ch q ev q') : cachesRoute ev ∨ q'.paths.routes ⊆ q.paths.routes := by
  cases error : hasTakenRule ev with
  | false => exact wholeStep_routes (takenStep_plain error step)
  | true => exact .inr ((takenStep_error_routing error step).routes ▸ List.Subset.refl _)

end IpLayerTop
