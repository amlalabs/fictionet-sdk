import StackProofs.Top.Glue.PollReceiveLoopFrame
import LinkLayer.Effect.ArriveOutcomes

/-! # What the native stack did with one received frame

Link and IP each consume it, drop it, or hand something up. A frame that went no
further than a layer makes no call above it, and nothing is said of one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {S : Type}

/-- The native branch of one `deliver_frame`, before Link's deadline is copied
(`settled`). -/
inductive IngressFrameFate (upper : Upper S) (start : Stack R MB) (before : S) (frame : Slice U8) :
    Stack R MB → S → Prop where
  /-- Link consumed it: an ARP packet, for one. -/
  | linkConsumed {link : StackDriven.LinkState} {final : Stack R MB} {after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Done, link))
      (took : Stack.link_took upper { start with link } before = ok (final, after)) :
      IngressFrameFate upper start before frame final after
  /-- Link dropped it. No layer above was called. -/
  | linkDropped {link : StackDriven.LinkState} {why}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Refused why, link)) :
      IngressFrameFate upper start before frame { start with link } before
  /-- IP consumed the packet. -/
  | ipConsumed {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {packet} {after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (handed : (ipTakes R MB).arrive start.ip start.last_now packet = ok (.Done, ip))
      (unblocked : upper.unblocked before = ok after) :
      IngressFrameFate upper start before frame { start with link, ip } after
  /-- IP dropped the packet, and Link was told why. No transport was given it. -/
  | ipDropped {link : StackDriven.LinkState} {ip : StackDriven.IpState R MB} {packet why}
      {final : Stack R MB} {after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (handed : (ipTakes R MB).arrive start.ip start.last_now packet = ok (.Refused why, ip))
      (told : Stack.ip_refused upper { start with link, ip } before start.last_now why = ok (final, after)) :
      IngressFrameFate upper start before frame final after
  /-- IP holds the record it put together, and the transports were given it. -/
  | held {link : StackDriven.LinkState} {ip ip' : StackDriven.IpState R MB} {packet} {after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (handed : (ipTakes R MB).arrive start.ip start.last_now packet = ok (.Held, ip))
      (answered : deliver_ip_held upper ip before start.last_now = ok (ip', after)) :
      IngressFrameFate upper start before frame { start with link, ip := ip' } after
  /-- The transports were given a datagram, and IP their answer. -/
  | delivered {link : StackDriven.LinkState} {ip ip' : StackDriven.IpState R MB} {packet record refusal} {after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (handed : (ipTakes R MB).arrive start.ip start.last_now packet = ok (.Up record, ip))
      (kind : is_error record = ok false)
      (answered : upper.arrive before start.last_now record = ok (refusal, after))
      (told : answer_ip_refusal ip start.last_now refusal = ok ip') :
      IngressFrameFate upper start before frame { start with link, ip := ip' } after
  /-- The transports were given an ICMP error, and asked for the path MTU they read in it. -/
  | deliveredError {link : StackDriven.LinkState} {ip ip' ip'' : StackDriven.IpState R MB}
      {packet record refusal} {middle after : S}
      (arrived : linkTakes.arrive start.link start.last_now { bytes := frame } = ok (.Up packet, link))
      (handed : (ipTakes R MB).arrive start.ip start.last_now packet = ok (.Up record, ip))
      (kind : is_error record = ok true)
      (answered : upper.arrive before start.last_now record = ok (refusal, middle))
      (told : answer_ip_refusal ip start.last_now refusal = ok ip')
      (learned : error_taken upper ip' middle start.last_now = ok (ip'', after)) :
      IngressFrameFate upper start before frame { start with link, ip := ip'' } after

private theorem run_next {α β : Type} {x : Result α} {value : α} {rest : α → Result β} {answer : Result β}
    (ran : x = ok value) (next : rest value = answer) : Std.bind x rest = answer := by
  rw [ran, Std.bind_ok]; exact next

/-- `deliver_frame` returned exactly when one of these branches ran, and Link's
deadline was then copied. -/
theorem deliver_frame_fate_iff {upper : Upper S} {start final : Stack R MB} {before after : S} {frame : Slice U8} :
    Stack.deliver_frame upper start before frame = ok (final, after) ↔
    ∃ settled, IngressFrameFate upper start before frame settled after ∧ Stack.sync_link_due settled = ok final := by
  unfold Stack.deliver_frame deliver_ip_packet
  constructor
  · intro run
    obtain ⟨⟨arrival, link⟩, arrived, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨settled, _⟩, branch, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨settled, ?_, due⟩
    cases arrival with
    | Held => exact (LinkEffect.arrive_ne_held _ _ _ _ _ arrived).elim
    | Done => exact .linkConsumed arrived branch
    | Refused why =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
      exact .linkDropped arrived
    | Up packet =>
      obtain ⟨⟨refused, _, _⟩, ran, branch⟩ := Library.bind_ok_inv branch
      obtain ⟨⟨arrival, ip⟩, handed, ran⟩ := Library.bind_ok_inv ran
      cases arrival with
      | Done =>
        obtain ⟨_, unblocked, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
        exact .ipConsumed arrived handed unblocked
      | Refused why =>
        cases Library.ok_inj ran
        exact .ipDropped arrived handed branch
      | Held =>
        obtain ⟨⟨_, _⟩, answered, ran⟩ := Library.bind_ok_inv ran
        cases Library.ok_inj ran
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
        exact .held arrived handed answered
      | Up record =>
        obtain ⟨error, kind, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨⟨_, _⟩, answered, ran⟩ := Library.bind_ok_inv ran
        obtain ⟨_, told, ran⟩ := Library.bind_ok_inv ran
        cases error with
        | false =>
          cases Library.ok_inj ran
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
          exact .delivered arrived handed kind answered told
        | true =>
          obtain ⟨⟨_, _⟩, learned, ran⟩ := Library.bind_ok_inv ran
          cases Library.ok_inj ran
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj branch
          exact .deliveredError arrived handed kind answered told learned
  · rintro ⟨settled, fate, due⟩
    cases fate with
    | linkConsumed arrived took => exact run_next arrived (run_next took (run_next due rfl))
    | linkDropped arrived => exact run_next arrived (run_next rfl (run_next due rfl))
    | ipConsumed arrived handed unblocked =>
      exact run_next arrived (run_next (run_next (run_next handed (run_next unblocked rfl)) rfl) (run_next due rfl))
    | ipDropped arrived handed told =>
      exact run_next arrived (run_next (run_next (run_next handed rfl) told) (run_next due rfl))
    | held arrived handed answered =>
      exact run_next arrived (run_next (run_next (run_next handed (run_next answered rfl)) rfl) (run_next due rfl))
    | delivered arrived handed kind answered told =>
      exact run_next arrived (run_next (run_next (run_next handed (run_next kind (run_next answered (run_next told
        rfl)))) rfl) (run_next due rfl))
    | deliveredError arrived handed kind answered told learned =>
      exact run_next arrived (run_next (run_next (run_next handed (run_next kind (run_next answered (run_next told
        (run_next learned rfl))))) rfl) (run_next due rfl))

#print axioms deliver_frame_fate_iff

end StackGlue.Poll
