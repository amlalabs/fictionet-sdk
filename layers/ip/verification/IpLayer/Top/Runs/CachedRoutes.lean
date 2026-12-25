import IpLayer.Lemmas.V4.Deliver.RedirectMessage
import IpLayer.Top.Form.Rfc
import IpLayer.Top.Runs.TakenStep

/-! # Which event caches a route

Only a message sent and an ICMPv4 Redirect cache one. Every other event leaves the route cache with
no entry it did not have. -/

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

private theorem redirect_type {m : List UInt8} {code : BitVec 8} {gateway : BitVec 32} {quoted : List UInt8}
    (meaning : icmp4Meaning m = some (.redirect code gateway quoted)) : icmpType m = 5 := by
  unfold icmp4Meaning at meaning
  dsimp only at meaning
  iterate 5
    obtain ⟨-, other⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
    · cases other
  obtain ⟨type, -⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
  · exact type
  iterate 6
    obtain ⟨-, other⟩ | ⟨-, meaning⟩ := ite_eq_iff.mp meaning
    · cases other
  cases meaning

/-- An answer that changes the cached routes answers a Redirect. -/
theorem answer4_routes {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} (control : v4Protocol p = 1)
    (answer : Answer4 cfg ch now st p link act owe st') : IsRedirect4 p ∨ st'.routes = st.routes := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, datagram, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · exact .inr (by rw [(wrong error).2.2])
    · obtain ⟨x, _, meaning, -, _, _, _, _, _, allowed, is⟩ := right (not_exists.mp error)
      split at is
      · exact .inr (by rw [is.2])
      · refine .inl ⟨control, ?_⟩
        have type : icmpType d.payload = 5 := by
          have action := allowed.2.2.2
          cases x with
          | redirect => exact redirect_type meaning
          | _ => grind
        unfold ipv4Meaning at datagram
        have data : d.payload = slice p (v4HeaderLen p) (v4TotalLength p - v4HeaderLen p) := by grind
        rw [data] at type
        simp only [icmpType, slice, byteAt, List.getElem?_take, List.getElem?_drop] at type ⊢
        grind
      · obtain ⟨-, is⟩ := is
        unfold TooBigReceived4 PathUpdated at is
        grind
      · exact .inr (by rw [is.2])
  · exact .inr (by rw [(answer.2 takes).2.2])

theorem cachedTooBig6_routes {slots : Nat} {k : PathKey} {reported : Nat} {sent : Bool}
    (is : cachedTooBig6 slots cfg st now k reported sent st') : st'.routes = st.routes := by
  unfold cachedTooBig6 TooBigReceived6 PathUpdated at is
  grind

theorem answer6_routes {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    {p : List UInt8} {position : Nat} {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool}
    {slots : Nat} (is : Answer6 cfg ch now st sent6 frag p position act owe frag' st' had slots) :
    st'.routes = st.routes := by
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p))
      (slice p position (limit6 p - position)) e
  · rw [(is.2 wrong).2.2.2]
  · obtain ⟨x, _, -, -, -, is⟩ := is.1 (not_exists.mp wrong)
    unfold discardPaths6 at is
    grind [cachedTooBig6_routes]

theorem wholeStep_routes {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.Step cfg ch q ev q') :
    cachesRoute ev ∨ q'.paths.routes ⊆ q.paths.routes := by
  cases ev with
  | send4 | send6 | out => exact .inl trivial
  | icmp4 =>
    obtain ⟨control, -, -, _, _, answer, -, rfl⟩ := step
    exact (answer4_routes control answer).imp_right fun same _ held => by exact same ▸ held
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, control, -, -, _, _, answer, -, rfl⟩ := step
    exact (answer4_routes control answer).imp_right fun same _ held => by exact same ▸ held
  | icmp6 =>
    obtain ⟨-, _, _, _, -, answer, rfl⟩ := step
    exact .inr (answer6_routes answer ▸ List.Subset.refl _)
  | completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, _, _, _, -, answer, rfl⟩ := step
    exact .inr (answer6_routes answer ▸ List.Subset.refl _)
  | _ =>
    refine .inr ?_
    simp only [Whole.Step, Queued6, Whole.State.owe, Whole.Aged, HeldReleased, AdviceReceived, GatewayAdvice,
      PathUpdated, PathReported, LinkFailureReceived, NextHopUnresolved, PmtuRaised, PathForgotten] at step
    grind [cachedTooBig6_routes]

theorem takenStep_routes {wide : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ch q ev q') : cachesRoute ev ∨ q'.paths.routes ⊆ q.paths.routes := by
  cases ev with
  | reject6 | handBack6 => obtain ⟨-, rfl⟩ := step; exact .inr (List.Subset.refl _)
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step; exact .inr (List.Subset.refl _)
  | _ => exact wholeStep_routes (takenStep_plain rfl step)

end IpLayerTop
