import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Whole
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6FragmentHeld
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Quiet
import IpLayer.Top.Fragment.Arrive6

/-! Full native IPv6 arrival on the reached capacity-bearing state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- **An IPv6 fragment arrives**: IP takes it, with the steps of its own theorem (`arrive_fragment6`) on the record, and
may hold the packet put together. The quiet-event tail from `l₀` is kept. -/
theorem IpNativeUnifiedAt.arrive_v6_fragment_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have nowT : (callNow now).val = callTime now := callNow_val now
  have clocked : r.clock l now = callTime now := by
    unfold Machines.Rfc.clock
    rw [← atSt.now_eq]
    exact Nat.max_eq_left admitted
  obtain ⟨a, s', es, _, actual, post, keeps, routes, table, redirect, clock⟩ :=
    arrive_fragment6 atSt.routedAt now (nowT ▸ admitted) p mc decode fragment
  obtain ⟨q', rfl⟩ : ∃ q', _ = { st with q := q' } := ⟨_, keeps⟩
  have six := (IpLayerTop.arrive_packet StackDriven.ipMem_laws actual).2
  have fit := ip_arrive_keeps_six_fit actual
  have shown := post.shows
  have run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' } :=
    runs_step_mem post.run fun e inside _ _ one => .of_reasoned one (shown.above e inside)
  have shows : UnifiedFragmentSuffix c₀ h [.below (.Packet (.Ipv6 p mc))] es :=
    .of_shows (steps_of_judged run) shown post.preservesSix
      (by simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]) rfl rfl rfl
  have timed : r.At (callTime now) es := fun e inside stamp when => by
    rcases shown.timed e inside with none_ | some_
    · cases none_.symm.trans when
    · exact (Option.some.inj (some_.symm.trans when)).symm.trans nowT
  refine ⟨a, s', actual, by rcases post.arrival with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial, .inl ?_⟩
  rcases post.arrival with ⟨rfl, left⟩ | ⟨rfl, held, e, inside, stamped⟩
  · have sync : (q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ es)) ∨ s'.host.now.val = callTime now := by
      rcases clock with ⟨same, untimed⟩ | atNow
      · have still : q' = st.q := congrArg (·.q) (post.still untimed)
        have none_ : r.latest es = 0 := Nat.le_zero.mp (latest_le_of_at r 0 es fun e inside stamp when => by
          cases (untimed e inside).symm.trans when)
        refine .inl ⟨by rw [still, same]; exact atSt.aged, ?_⟩
        rw [IpLayerTop.latest_append, none_, Nat.max_zero, same]
        exact atSt.now_eq
      · exact .inr (by rw [atNow]; exact nowT)
    obtain ⟨extra, q, here, _, tail, at_, onTime⟩ := atSt.close_v6_fragment htail run shows left table six fit.2.1
      fit.limit4_eq redirect routes admitted timed sync
    exact ⟨es ++ extra, fun _ => ⟨⟨_, _, _, _, _, _, here⟩, tail⟩, by rw [clocked]; exact at_,
      by rw [clocked]; exact onTime, (fun no => by cases no), (fun _ no => by cases no)⟩
  · have atNow : s'.host.now = callNow now := clock.resolve_left fun ⟨_, untimed⟩ => by
      cases (untimed e inside).symm.trans stamped
    obtain ⟨bare, taken⟩ := atSt.routedAt.takes (callNow now) (wire p.val)
    obtain ⟨onTime, holds⟩ := atSt.held_v6_fragment htail now run shows held bare taken table six fit.2.1 fit.limit4_eq
      redirect routes admitted atNow timed
    exact ⟨es, fun no => absurd rfl no, by rw [clocked]; exact timed, by rw [clocked]; exact onTime, fun _ => holds,
      (fun _ no => by cases no)⟩

/-- Native fragment reception and its exact held continuations preserve
the real IPv6 address capacity and both reached route tables. -/
theorem IpNativeUnifiedAt.arrive_v6_fragment
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool) (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_fragment_quiet .refl now p mc admitted header offset decode fragment).imp (fun h => h.1)

theorem IpNativeUnifiedRel.arrive_v6_quiet
    {c₀ e4₀ g4 g6 six₀ ctor s l₀ l h}
    (now : U64) (p : Slice U8) (mc : Bool)
    (rel : IpQuietFrom (IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (admitted : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, htail⟩ := rel
  exact atSt.arrive_v6_of_fragment_quiet htail now p mc admitted
    (atSt.arrive_v6_fragment_quiet htail now p mc admitted)

theorem IpNativeUnifiedRel.arrive_v6
    {c₀ e4₀ g4 g6 six₀ ctor s l h}
    (now : U64) (p : Slice U8) (mc : Bool)
    (rel : IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h)
    (admitted : s.host.now.val ≤ callTime now) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (IpNativeUnifiedRel.arrive_v6_quiet now p mc ⟨rel, .refl⟩ admitted).imp (fun h => h.1)

#print axioms IpNativeUnifiedAt.arrive_v6_fragment_quiet
#print axioms IpNativeUnifiedRel.arrive_v6_quiet
#print axioms IpNativeUnifiedAt.arrive_v6_fragment
#print axioms IpNativeUnifiedRel.arrive_v6

end StackGlue.Poll
