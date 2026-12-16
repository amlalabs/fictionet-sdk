import StackProofs.Top.Glue.PollAnyIpV6ArrivalHost
import StackProofs.Top.Glue.PollNativeRoutedLiftIcmpV6
import StackProofs.Top.Glue.PollNativeRoutedLiftSettleOwed

/-! Native IPv6 ICMP delivery with the actual clock and owed-ring gates. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem icmpDeliveryBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- The exact timed IPv6 ICMP execution after any native owed-ring drops
and clock aging. -/
structure RoutedIcmpV6Delivery
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : RoutedV6IcmpArrival) (next : StackHost R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Type where
  drops : List StackBoundary.Frame
  qDrop : Whole.State
  dropShape : qDrop = { q with owed := qDrop.owed }
  dropRuns : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (drops.map (Whole.Ev.outTooBig (callTime now))) qDrop
  k4 : Nat → Bool
  k6 : PathEntry → Bool
  qAge : Whole.State
  ageStep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices qDrop (.age (callTime now) k4 k6) qAge
  ageShape : qAge = { qDrop with pmtu4 := qAge.pmtu4, paths := { qDrop.paths with paths := qAge.paths.paths }, aged := callTime now }
  clock : U64
  clockTime : clock.val = callTime now
  ticked : StackDriven.IpState R MB
  tickClock : ticked.host.now = clock
  tickHost : ticked = { s with host := ticked.host }
  checked : RoutedIcmpV6Post c e4 e6 r4 r6 g4 g6 ticked qAge clock link p wide
  result : a = checked.arrived ∧ next = checked.host

/-- Successful whole ICMPv6 takes the native tick and actual control call when
space is available, and returns the same full ring when nothing can settle. -/
theorem native_v6_deliver_icmp_routed_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {taken6 : Option U128} (fits : ({ v6 := taken6 } : TakenAddress).Fits6 e6)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) (wire p.val)) :
    ∃ a next, v6.deliver (ipMem R MB) s.host now header link false p = ok (a, next) ∧
      ((a = .Done ∧ next = s.host ∧ LeftOwed (ipMem R MB) s.host now) ∨
      Nonempty { delivery : RoutedIcmpV6Delivery c e4 e6 r4 r6 g4 g6 s q now link p a next
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) //
        redirOf delivery.checked.host = redirOf s.host }) := by
  let mem := ipMem R MB
  have largeFalse : ¬ header.end > UScalar.cast .Usize core.num.U32.MAX := by
    have maxVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    intro tooLarge
    have h : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < header.end.val := tooLarge
    rw [maxVal] at h
    omega
  have isIcmp : (58#u8 : U8) = v6.ICMP6 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
  have ready {host : StackHost R MB} {qs : Whole.State}
      (stable : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host } qs)
      (redir : redirOf host = redirOf s.host)
      (clock : host.now.val ≤ callTime now) (room : ¬ host.icmp.len ≥ host.icmp.count)
      (drops : List StackBoundary.Frame) (shape : qs = { q with owed := qs.owed })
      (models : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (drops.map (Whole.Ev.outTooBig (callTime now))) qs) :
      ∃ a next,
        (do let (time, ticked) ← Host.tick mem host now
            v6.icmp mem ticked time false p) = ok (a, next) ∧
        Nonempty { delivery : RoutedIcmpV6Delivery c e4 e6 r4 r6 g4 g6 s q now link p a next
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := taken6 }) //
        redirOf delivery.checked.host = redirOf s.host } := by
    obtain ⟨eff, _, tick⟩ := host_tick_val mem host now
    have effTime : eff.val = callTime now := by
      rw [tick.eff_val]
      change max host.now.val (callTime now) = _
      exact Nat.max_eq_right clock
    have bounded : eff.val < U64.max := by
      rw [effTime]
      have positive : 0 < U64.max := by rw [U64.max_eq]; decide
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    have clockLe : host.now.val ≤ eff.val := by rwa [effTime]
    have ticked := stable.with_now clockLe bounded
    have oldClock : qs.aged ≤ eff.val := stable.agedLe.trans clockLe
    obtain ⟨k4, k6, qa, step, invA, ageShape⟩ := ticked.age_step eff.val oldClock (le_refl _)
    have aged : qa.aged = eff.val := by rw [ageShape]
    obtain ⟨checked, checkedRedir⟩ := native_v6_icmp_routed_taking fits invA eff aged (Nat.lt_of_not_ge room) link p header offset
      decode tail bound addressed
    refine ⟨checked.arrived, checked.host, ?_, ⟨⟨{
      drops := drops, qDrop := qs, dropShape := shape, dropRuns := models
      k4 := k4, k6 := k6, qAge := qa, ageStep := by rw [← effTime]; exact step
      ageShape := ?_, clock := eff, clockTime := effTime
      ticked := { s with host := { host with now := eff } }, tickClock := rfl, tickHost := rfl
      checked := checked, result := ⟨rfl, rfl⟩ }, checkedRedir.trans redir⟩⟩⟩
    · rw [tick.run, bind_ok, tick.host_eq]
      exact checked.run
    · rw [← effTime]
      exact ageShape
  by_cases full : s.host.icmp.len ≥ s.host.icmp.count
  · obtain ⟨ring, clock, qs, drops, settle, owed, shape, models, staged, count, same, clockExact, left⟩ :=
      settle_owed_native_routed inv now
    have maxTime : max (callTime now) s.host.now.val = callTime now := Nat.max_eq_left admitted
    rw [maxTime] at models clockExact
    by_cases stillFull : ring.len ≥ ring.count
    · have dropsEmpty : drops = [] := by
        have queued := inv.owed.frames_len
        have retained := staged.owed.frames_len
        change qs.owed.length = ring.len.val at retained
        have counts := congrArg List.length owed
        rw [List.length_append, queued, retained] at counts
        have bounded := inv.owed.len_le
        have order : ring.count.val ≤ ring.len.val := stillFull
        rw [count] at order
        exact List.eq_nil_of_length_eq_zero (by omega)
      obtain ⟨clockSame, ringSame⟩ := same dropsEmpty
      have pos : 0 < ring.len.val := by
        have nonzero : 0 < s.host.icmp.count.val := inv.owed.count_pos
        have lenCount : ring.count.val ≤ ring.len.val := stillFull
        rw [count] at lenCount
        exact nonzero.trans_le lenCount
      refine ⟨.Done, s.host, ?_, Or.inl ⟨rfl, rfl, left pos⟩⟩
      unfold v6.deliver
      rw [tail]
      simp only [lift, bind_ok, largeFalse, isIcmp, full, ↓reduceIte, settle, clockSame, ringSame]
    · have clockLe : clock.val ≤ callTime now := by
        by_cases empty : drops = []
        · rw [(same empty).1]; exact admitted
        · exact (clockExact empty).le
      obtain ⟨a, next, run, checked⟩ := ready staged rfl clockLe stillFull drops shape models
      refine ⟨a, next, ?_, Or.inr checked⟩
      unfold v6.deliver
      rw [tail]
      simp only [lift, bind_ok, largeFalse, isIcmp, full, ↓reduceIte, settle, stillFull]
      exact run
  · obtain ⟨a, next, run, checked⟩ := ready inv rfl admitted full [] rfl (.nil rfl)
    refine ⟨a, next, ?_, Or.inr checked⟩
    unfold v6.deliver
    rw [tail]
    simp only [lift, bind_ok, largeFalse, isIcmp, full, ↓reduceIte]
    exact run

/-- The same with nothing taken in. -/
theorem native_v6_deliver_icmp_routed_redirect
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a next, v6.deliver (ipMem R MB) s.host now header link false p = ok (a, next) ∧
      ((a = .Done ∧ next = s.host ∧ LeftOwed (ipMem R MB) s.host now) ∨
      Nonempty { delivery : RoutedIcmpV6Delivery c e4 e6 r4 r6 g4 g6 s q now link p a next //
        redirOf delivery.checked.host = redirOf s.host }) := by
  have law := native_v6_deliver_icmp_routed_taking (TakenAddress.fits6_none e6)
    inv now admitted link p header offset decode tail bound
    (by rw [hostConfigTaking_none]; exact addressed)
  rwa [hostConfigTaking_none] at law

/-- Successful whole ICMPv6 takes the native tick and actual control call when
space is available, and returns the same full ring when nothing can settle. -/
theorem native_v6_deliver_icmp_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    ∃ a next, v6.deliver (ipMem R MB) s.host now header link false p = ok (a, next) ∧
      ((a = .Done ∧ next = s.host ∧ LeftOwed (ipMem R MB) s.host now) ∨
      Nonempty (RoutedIcmpV6Delivery c e4 e6 r4 r6 g4 g6 s q now link p a next)) := by
  obtain ⟨a, next, actual, blocked | ⟨delivery, _⟩⟩ :=
    native_v6_deliver_icmp_routed_redirect inv now admitted link p header offset decode tail bound addressed
  · exact ⟨a, next, actual, Or.inl blocked⟩
  · exact ⟨a, next, actual, Or.inr ⟨delivery⟩⟩

/-- The actual native IPv6 demultiplexer reaches the verified whole ICMP
delivery after exact fixed-endpoint classification. -/
theorem native_v6_arrive_icmp_dispatch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    {a : RoutedV6IcmpArrival} {next : StackHost R MB}
    (delivered : v6.deliver (ipMem R MB) s.host now header (if mc then .Multicast else .Unicast) false p =
      ok (a, next)) :
    v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = ok (a, { s with host := next }) := by
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
    v6_ends_hostTaking6 inv wf.1 source destination
  obtain ⟨rfl, rfl⟩ := meaning.1 (by rw [hostTaking6_plain inv]; exact addressed)
  rw [v6_arrive_delivers decode sourceRun destinationRun, tail]
  exact icmpDeliveryBind delivered rfl

end StackGlue.Poll
