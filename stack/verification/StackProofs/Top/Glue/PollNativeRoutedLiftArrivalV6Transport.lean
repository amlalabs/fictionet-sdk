import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core

/-! Actual ordinary whole IPv6 native transport arrival on the routed relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem transportBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- A successful native IPv6 decode gives the exact walked terminal, fixed
header endpoints, packet limit and well-formed input. -/
theorem native_v6_decode_ok_readback (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) :
    WellFormed6 (wire p.val) ∧
    header.end.val = limit6 (wire p.val) ∧ header.end.val ≤ p.length ∧
    header.source.val = v6Src (wire p.val) ∧ header.destination.val = v6Dst (wire p.val) ∧
    ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) ∧
    (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match header.tail with
           | .Upper pr at_ => .upper pr.val at_.val
           | .Ipsec pr at_ => .ipsec pr.val at_.val
           | .NoNext at_ => .noNext at_.val
           | .Fragment at_ => .fragmentData (at_.val + 8)) := by
  obtain ⟨dec, ran, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  rw [decode, ok.injEq] at ran
  subst dec
  obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := info
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean; by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [ite_eq_right hneg] at hmean; cases hmean
  have hend_w : header.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
  have hsrc_w : header.source.val = v6Src (wire p.val) := hsrc_eq
  have hdst_w : header.destination.val = v6Dst (wire p.val) := hdst_eq
  have hend_le : header.end.val ≤ p.length := by rw [hend_w]; simpa [wire_length] using hcond.2.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean; rw [ite_eq_left hcond', ite_eq_left hmj'] at hmean
    by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
        48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
    · rw [ite_eq_left h48] at hmean; dsimp only at hmean
      cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
          true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
          (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
        (rw [hws] at hmean; cases hmean)
    · rw [ite_eq_right h48] at hmean; cases hmean
  have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match header.tail with
           | .Upper pr a => .upper pr.val a.val | .Ipsec pr a => .ipsec pr.val a.val
           | .NoNext a => .noNext a.val | .Fragment a => .fragmentData (a.val + 8)) := by
    unfold ipv6Meaning at hmean
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    rw [ite_eq_left hcond'] at hmean
    cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
    | error _ =>
      change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
      rw [hw] at hmean; cases hmean
    | ok t0 =>
      change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
      rw [hw] at hmean; simp only [Option.some.injEq] at hmean; have ht0 : m.tail = t0 := by rw [← hmean]
      rw [← ht0, hmtail]; rfl
  exact ⟨⟨hcond.1, hcond.2.2, hcond.2.1⟩, hend_w, hend_le, hsrc_w, hdst_w, hno_mj, hcw_ok⟩

/-- Native IPv6 arrival passes the exact trimmed ordinary transport
datagram up without changing IP after the route clock prelude. -/
theorem native_v6_arrive_transport_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    ∃ u record, v6.arrive (ipMem R MB) s now link p = ok (.Up u, s) ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 g4 g6 header pr offset link p u record ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc (.transport pr.val record)) q := by
  dsimp only
  let cfg := hostOf c e4 e6 g4 g6
  let c1280 : Config := { c with mtu := 1280#usize }
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  let mem := ipMem R MB
  have cfgOk : ConfigOk c1280 e4 e6 g4 g6 := inv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨wf, limit, hend_le, hsrc_w, hdst_w, hno_mj, hcw_ok⟩ :=
    native_v6_decode_ok_readback p header decode
  have h40p : 40 ≤ p.length := by simpa [wire_length] using wf.1
  have walk : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val offset.val) := by
    rw [tail] at hcw_ok
    exact hcw_ok
  have bounds := chainUpperAt_bounds _ _ _ _ _
    (chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
      (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
      pr.val offset.val (by unfold ipv6Walk at walk; rw [ite_eq_right hno_mj] at walk; exact walk))
  have offsetBound : offset.val ≤ header.end.val := by
    have dataLen : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
      unfold v6Payload slice
      simp only [List.length_take, List.length_drop]
      have fit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := wf.2.2
      omega
    have := bounds.2
    rw [dataLen] at this
    change header.end.val = 40 + v6PacketPayloadLength (wire p.val) at limit
    omega
  have addressed1280 : Addressed6 (hostOf c1280 e4 e6 g4 g6) (wire p.val) :=
    (hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val)).mpr addressed
  have accepted : Accepted6 cfg (wire p.val) pr.val offset.val :=
    ⟨wf, addressed,
      (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 hno_mj).upper _ _ walk⟩
  obtain ⟨u, record, delivered⟩ :=
    v6_transport_spec c1280 e4 e6 g4 g6 cfgOk header pr offset link p h40p wf.2.1
      bounds.1 offsetBound hend_le bound limit hsrc_w hdst_w hno_mj walk addressed1280
      ((accepted6_with_mtu_iff c 1280#usize e4 e6 g4 g6 (wire p.val) pr.val offset.val).mpr accepted) transport
  have recv : Recv6 cfg (wire p.val) mc (.transport pr.val record) :=
    (recv6_with_mtu_iff c 1280#usize e4 e6 g4 g6 (wire p.val) _ _).mp
      (by cases mc <;> simpa [link, bne, BEq.beq] using delivered.recv)
  have noIcmp : ¬ ∃ pos', Accepted6 cfg (wire p.val) 58 pos' := by
    rintro ⟨pos', other⟩
    have equiv := other.2.2
    rw [accepted.2.2] at equiv
    injection equiv with protocol _
    exact transport protocol
  have notIcmp : pr ≠ v6.ICMP6 := by
    intro eq
    apply transport
    rw [eq]
    unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6
    rfl
  have leWord : ¬ header.end > UScalar.cast .Usize core.num.U32.MAX := by
    have maxVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    intro tooBig
    have tooBigVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < header.end.val := tooBig
    rw [maxVal] at tooBigVal
    omega
  have deliver : v6.deliver mem s.host now header link false p = ok (.Up u, s.host) := by
    unfold v6.deliver
    rw [tail]
    simp only [lift, bind_ok, leWord, ↓reduceIte, notIcmp, delivered.transport_ok]
  obtain ⟨valid, sourceRun, validIff⟩ := ok_of_spec (source_ok_spec header.source)
  obtain ⟨ours, destinationRun, oursEq⟩ := ok_of_spec
    (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff) inv.groups6Len inv.groups6Take
      (fun g member => (inv.cfgOk.groups6_ok g member).1) header.destination)
  rw [addressed6_iff c1280 e4 e6 g4 g6 cfgOk (wire p.val), source6_eq _ wf.1,
    destination6_eq _ wf.1, ← hsrc_w, ← hdst_w] at addressed1280
  have validTrue : valid = true := validIff.mpr addressed1280.1
  have oursTrue : ours = true := oursEq.trans addressed1280.2
  refine ⟨u, record, ?_, delivered, ⟨Or.inl ⟨recv, noIcmp⟩, rfl⟩⟩
  unfold v6.arrive
  refine transportBind decode (transportBind (a := some (header.source, header.destination)) rfl ?_)
  dsimp only
  refine transportBind sourceRun ?_
  rw [ite_eq_left validTrue]
  refine transportBind destinationRun ?_
  rw [ite_eq_left oursTrue, tail]
  exact transportBind deliver rfl

/-- Ordinary whole IPv6 transport arrival records the actual optional route
clock age and the returned native upper datagram in the routed history. -/
theorem ipNativeRoutedAt_arrive_v6_transport_up
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u record s1 q1 es,
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s1) ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 header pr offset link p u record ∧
      IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s1 (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q1 } ∧
      rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now) := by
  dsimp only
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hinv1, hq1Reasm, hq1Routes, hpreCase⟩ :=
    ipNativeRoutedAt_arrive_v6_clock_prelude now atSt hMono
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  obtain ⟨u, record, hv6Result, delivered, hstep6⟩ :=
    native_v6_arrive_transport_routed hinv1 (callNow now) p mc header pr offset decode tail bound addressed transport
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let c0 ← cast6 mc
               v6.arrive mem { s with host := h0 } (callNow now) c0 p) = _
    rw [hsetOk, bind_tc_ok, hcast6, bind_tc_ok, ← hs1Eq]; exact hv6Result
  let ev6 : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc (.transport pr.val record)))
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six
  have runNormal {qNext : Whole.State} {e : Whole.Ev}
      (ordinary : ¬ e.Reconfig) (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q e qNext) :
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ [.evolved (.normal e)]) { st with q := qNext } := by
    refine atSt.runs.snoc ⟨qNext, (Whole.hostStep_iff ordinary).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q e qNext
    rw [atSt.hostConfig_eq]
    exact step
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ (pre ++ [ev6])) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, hStepA⟩
    · simpa [ev6] using runNormal (by intro hr; cases hr) hstep6
    · rw [show l ++ ([.evolved (.normal (.age (callNow now).val k4 k6))] ++ [ev6]) =
          (l ++ [.evolved (.normal (.age (callNow now).val k4 k6))]) ++ [ev6] by simp]
      exact .snoc (runNormal (by intro hr; cases hr) hStepA)
        ⟨q1, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q1
          rw [hHost1]; exact hstep6), rfl⟩
  have hRunInit1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev6])) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev6]))
      (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
      exact kept_native_routed_append hRunInit1 atSt.kept
        (by simp [ipNativeRoutedBelow, ipEvolvedBelow, ev6, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by simp [ipNativeRoutedAbove, ipEvolvedAbove, ev6, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (.cons (readUp6_to_reading u _ delivered.read_up) .nil)
        (by simp [ipNativeRoutedDown, ipEvolvedDown, ev6, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt1 : r.At (r.clock l now) (pre ++ [ev6]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, hle, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (callNow now).val = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · cases htx
  have hNowAged : s1.host.now.val = r.latest (l ++ (pre ++ [ev6])) ∧ q1.aged = s1.host.now.val := by
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, hle, _⟩
    · exact ⟨by rw [List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero], atSt.aged⟩
    · refine ⟨?_, by rw [hq1ag, hs1n]⟩
      rw [show l ++ ([.evolved (.normal (.age (callNow now).val k4 k6))] ++ [ev6]) =
        (l ++ [.evolved (.normal (.age (callNow now).val k4 k6))]) ++ [ev6] by simp,
        IpLayerTop.latest_append, IpLayerTop.latest_append,
        latest_singleton_some _ _ (callNow now).val rfl, latest_singleton_none _ _ rfl,
        Nat.max_zero, ← atSt.now_eq, hs1n]
      omega
  have reached : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s1
      (l ++ (pre ++ [ev6])) (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q1 } :=
    { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRuns1, inv := hinv1, clean6 := atSt.clean6.of_same_routes hq1Routes
      v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
      kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }
  exact ⟨u, record, s1, q1, pre ++ [ev6], harr, delivered, reached, hAt1,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1⟩

end StackGlue.Poll
