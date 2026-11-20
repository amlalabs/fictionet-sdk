import IpRustEmit4
import IpRustTransmitFragments4Spec
import IpRustPortUnreachable

/-! # Sending the oldest waiting ICMP message in fragments, IPv4

An IPv4 message too large to go whole and marked to go in fragments
(`IcmpOutgoing.fragment`) goes through `transmit_fragments` with its ICMP
header and its charge (`emit_icmp`, `src/send.rs`), on RFC 791 3.2's one plan
(`fragmentPlan4`). `TransmitFragments4` (proved, `transmit_fragments4_spec`)
says what each of its three answers means; here they become the spec's
steps: `Sent` is `Transition.emitIcmp4Fragments`; `Busy` admits nothing;
`Unplanned` hands the message up refused (`refuse_first`,
`Transition.emitIcmpTooMany`) when that fits, and otherwise admits nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

/-- A `emitIcmp4Fragments` step that fits, for a message too large to go
whole, is planned: the host's plan has at least eight octets after each
header and no more fragments than the transmit queue has rows. A plan of one
fragment would carry the whole datagram, which does not fit EMTU_S; a plan of
more has a first fragment of at least eight octets, and a later header is no
longer than the first. -/
theorem emitFragments4_plannable {cfg : Config} {m : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} {hop : List UInt8} {rs : List Route}
    {rest : List IcmpOutgoing}
    (opts : (originOptions4 m req).length = 4 * ((req.options.length + 3) / 4))
    (large : emtuS4 cfg m req.source req.destination req.tos <
      20 + 4 * ((req.options.length + 3) / 4) + req.payload.length)
    (fragments : Fragments4 cfg m req id packets)
    (planned : packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start,
      (piece4 p).finish)) = fragmentPlan4 cfg m req req.payload.length)
    (fits : (({ m with icmpTransmitted := rest } : Machine).sentFragments4 cfg req id packets
      hop rs).Fits cfg) :
    Plannable4 cfg m req := by
  have count : (fragmentPlan4 cfg m req req.payload.length).length ≤ cfg.transmittedRows := by
    have := fits.2.2.1
    simp only [Machine.sentFragments4, List.length_append, List.length_map] at this
    rw [← planned, List.length_map]; omega
  have later := later_header_le m req (by rw [opts]; omega)
  generalize hE : emtuS4 cfg m req.source req.destination req.tos = E at *
  generalize hf : (originOptions4 m req).length = f at *
  generalize hl : 4 * (((copiedOptions4 m req).length + 3) / 4) = l at *
  -- The first fragment carries data.
  obtain ⟨p, rest, rfl⟩ : ∃ p rest, packets = p :: rest := by
    cases packets with
    | nil => exact absurd rfl fragments.2.1
    | cons p rest => exact ⟨p, rest, rfl⟩
  have pos := (fragments.2.2.2.1 p (by simp)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have unfoldPlan : fragmentPlan4 cfg m req req.payload.length =
      plan4 E (20 + f) (20 + l) req.payload.length := by
    unfold fragmentPlan4; rw [hE, hf, hl]
  rw [unfoldPlan] at planned
  unfold Plannable4
  rw [unfoldPlan, hE, hf, hl]
  by_cases one : req.payload.length ≤ E - (20 + f)
  · -- One fragment: it would carry the whole datagram, which does not fit,
    -- or no data at all, which a fragment never does.
    exfalso
    rw [plan4_one one] at planned
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at planned
    have fin := planned.1.2.2
    have st := planned.1.2.1
    simp only [Fragment.finish] at fin
    omega
  unfold plan4 at planned
  simp only [one, ↓reduceIte, List.map_cons, List.cons.injEq, Prod.mk.injEq] at planned
  have fin := planned.1.2.2
  have st := planned.1.2.1
  simp only [Fragment.finish] at fin
  have first8 : 8 ≤ (E - (20 + f)) / 8 * 8 := by omega
  refine ⟨first8, ?_, unfoldPlan ▸ count⟩
  have : E - (20 + f) ≤ E - (20 + l) := by omega
  have : (E - (20 + f)) / 8 ≤ (E - (20 + l)) / 8 := Nat.div_le_div_right this
  omega

/-- With a next hop for the IPv4 head `o` of the ICMP queue and a message too
large to go whole and marked to go in fragments, every admitted `emitIcmp`
sends it in fragments on the host's plan (`Transition.emitIcmp4Fragments`) or, when the plan cannot be
cut, hands it up refused (`Transition.emitIcmpTooMany`), with some encoding of
the message as the payload. -/
theorem admitted_emit4_frag {cfg : Config} {m m' : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : m.icmpTransmitted = o :: rest) (v4 : o.ipv6 = false)
    (frag : o.fragment = true)
    (routable : ∃ hop rs, IcmpRoute cfg m o hop rs)
    (large : ∀ payload, IcmpEncoded o payload →
      emtuS4 cfg m o.source o.destination o.tos <
        20 + 4 * ((o.options.length + 3) / 4) + payload.length)
    (h : Admitted cfg m .emitIcmp m') :
    ∃ payload, IcmpEncoded o payload ∧
      ((∃ id packets hop rs, Fragments4 cfg m (o.request payload) id packets ∧
          packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start,
            (piece4 p).finish)) = fragmentPlan4 cfg m (o.request payload) payload.length ∧
          NextHop cfg m false o.source o.destination o.tos hop rs ∧
          m' = ({ m with icmpTransmitted := rest } : Machine).sentFragments4 cfg
            (o.request payload) id packets hop rs ∧ m'.Fits cfg) ∨
        (¬ Plannable4 cfg m (o.request payload) ∧
          m' = ({ m with icmpTransmitted := rest } : Machine).emit
            (.refused (o.request payload)) ∧ m'.Fits cfg)) := by
  cases h with
  | accept t room =>
    cases t with
    | emitIcmp4 o2 rest2 payload P hop rs head2 _ encoded emits fits =>
      rw [head] at head2
      cases head2
      exfalso
      have h1 : P.length = 20 + 4 * ((o.options.length + 3) / 4) + payload.length := emits.1
      have := large payload encoded
      omega
    | emitIcmp4Fragments o2 rest2 payload packets id hop rs head2 _ encoded _ fragments planned
        route =>
      rw [head] at head2
      cases head2
      have nh := route.1
      rw [v4] at nh
      refine ⟨payload, encoded, .inl ⟨id, packets, hop, rs, fragments, planned, nh, ?_, room⟩⟩
      simp only [Machine.sentFragments4, request_protocol4 v4]
      rfl
    | emitIcmp6 o2 rest2 _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmp6Fragments o2 rest2 _ _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v4] at family
      cases family
    | emitIcmpTooMany o2 rest2 payload hop rs head2 _ encoded _ _ _ unplanned =>
      rw [head] at head2
      cases head2
      exact ⟨payload, encoded, .inr ⟨unplanned, rfl, room⟩⟩
    | emitIcmpTooLarge o2 rest2 _ hop rs head2 _ _ whole =>
      rw [head] at head2
      cases head2
      rw [frag] at whole
      cases whole
    | emitIcmpNoRoute o2 rest2 _ head2 _ missing =>
      rw [head] at head2
      cases head2
      exact absurd routable missing
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section FragmentArm

variable {B : Type} (bytes : B → List U8)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `encode_icmp` on an IPv4 message with a next hop that is too large to go
whole and is marked to go in fragments: no Identification is drawn here
(`transmit_fragments` draws its own), the ICMP header (`icmp_header`, an
encoding the spec accepts), the options as queued, the data and the
message's charge. -/
theorem encode_icmp4_frag {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o)
    (o40 : (held bytes o.options).length ≤ 40)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (clean : IpSpec.thisNetwork4 (a4 d) = false ∧ IpSpec.loopback4 (a4 d) = false)
    (big : IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
      20 + 4 * (((held bytes o.options).length + 3) / 4) +
        (8 + (held bytes o.message.data).length))
    (frag : o.fragment = true) :
    ∃ hdr body a len charge,
      IpSpec.IcmpEncoded (outgoing bytes o) (octets hdr.val ++ held bytes o.message.data) ∧
      held bytes body = held bytes o.message.data ∧ HeldIn bytes body ∧
      len.val ≤ 40 ∧ octets (a.val.take len.val) = held bytes o.options ∧
      charge.val = 1 + (outgoing bytes o).storage ∧
      send.Ip.encode_icmp inst s o = ok (some
        (({ source := o.source, destination := o.destination, protocol := 1#u8, tos := o.tos,
            hop_limit := o.hop_limit, dont_fragment := false, id := 0#u16, draws := 0#u32,
            options := a, options_len := len, ext6 := .None } : send.Head),
          body, hdr, charge, false, false)) := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data oin.2.1
  have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
  obtain ⟨size, hsize, hsizev⟩ := add_ok 8#u64 n (by
    rw [show (8#u64).val = 8 from rfl, hnv]; omega)
  have sizev : size.val = 8 + (held bytes o.message.data).length := by
    rw [hsizev, hnv]; rfl
  have goes := goes_whole4_spec bytes inst s m rel o oin o40 sa d hs hd size (by omega)
  rw [sizev, decide_eq_false (by omega)] at goes
  obtain ⟨y, hy, hyv⟩ := shift24 d
  obtain ⟨hdr, hhdr, enc⟩ := icmp_header_spec bytes laws o oin
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws o.options oin.1
  obtain ⟨a, len, ha, l40, hav⟩ := options_of_spec sl
  have sll : sl.val.length = (held bytes o.options).length := by rw [← hslv, octets_length]
  have aopts : octets (a.val.take len.val) = held bytes o.options := by
    rw [← hslv]
    simp only [octets, List.map_take, hav,
      List.take_of_length_le (by omega : sl.val.length ≤ 40)]
  obtain ⟨body, hbody, hbv, hbin⟩ := held_clone bytes laws o.message.data
  have la : (addr o.source).length ≤ 16 := by rw [length_addr]; split <;> omega
  have lb : (addr o.destination).length ≤ 16 := by rw [length_addr]; split <;> omega
  obtain ⟨oc, hoc, hocv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o oin.1
    oin.2.1 (by omega)
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 oc (by
    rw [hocv, show (1#u64).val = 1 from rfl]; omega)
  refine ⟨hdr, body, a, len, charge, enc, hbv, hbin oin.2.1, l40, aopts, ?_, ?_⟩
  · rw [hchv, hocv, outgoing_storage_eq bytes o oin]; rfl
  unfold send.Ip.encode_icmp
  simp only [hn, bind_ok, hsize, is_v6_spec, hd, hs, isV6, Bool.false_eq_true, ↓reduceIte, goes,
    hy, loopback4_spec, this_zero d y hyv, clean.1, clean.2, Bool.or_self, Bool.not_false,
    Bool.not_true, frag, Bool.true_and, Bool.false_and, hhdr, hsl, ha, hbody, hoc, hch]
  simp

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
/-- `emit_icmp` when the oldest message is IPv4, has a next hop, is too large
to go whole and is marked to go in fragments, two-sided: under `Rel`, `Kept`
(the head's `OptionsOk`, `Kept.optionsOk`) and the stream's room for the
eight draws of an Identification. `transmit_fragments` runs on the engine
with the message's charge to release (`TransmitFragments4`). Sent: the
fragments of the host's plan went (`Transition.emitIcmp4Fragments`) and the
message leaves the queue. Busy: nothing changes, and no step is admitted
(the plan can be cut, so the message is not refused, and no planned
successor fits). Unplanned: the plan cannot be cut, and the message goes back
up refused (`Transition.emitIcmpTooMany`) when that fits; otherwise nothing
changes and no step is admitted. -/
theorem emit_icmp_frag4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (big : IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
      20 + 4 * (((held bytes o.options).length + 3) / 4) +
        (8 + (held bytes o.message.data).length))
    (frag : o.fragment = true)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧ UpperStep bytes s m .emitIcmp r s' := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  have v4 : (outgoing bytes o).ipv6 = false := by rw [outgoing_ipv6, hd]; rfl
  have o40 : (held bytes o.options).length ≤ 40 := optOk.1
  obtain ⟨valid, sec, size⟩ := optOk.2 v4
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bt : b = true := biff.mpr routable
  subst bt
  obtain ⟨hop0, rs0, route0⟩ := routable
  have vd : (outgoing bytes o).destination = a4 d := by simp [outgoing, hd, addr]
  have vs : (outgoing bytes o).source = a4 sa := by simp [outgoing, hs, addr]
  have clean := route0.2.2 v4
  rw [vd] at clean
  obtain ⟨hdr, body, a, len, charge, enc, hbv, hbin, l40, aopts, chargev, henc⟩ :=
    encode_icmp4_frag bytes inst laws s m rel o oin o40 sa d hs hd clean big frag
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have tl := first_too_large_frag inst s o xs holds frag
  have src4 : ∀ p, ((outgoing bytes o).request p).source.length = 4 := by
    intro p; show (outgoing bytes o).source.length = 4; rw [vs]; exact length_a4 sa
  have opts : ∀ p, (IpSpec.originOptions4 m ((outgoing bytes o).request p)).length =
      4 * (((outgoing bytes o).options.length + 3) / 4) := fun p =>
    ((IpSpec.sendOptions4_iff m _ (src4 p) o40).mpr ⟨valid, sec⟩).1
  have largeSpec : ∀ p, IpSpec.IcmpEncoded (outgoing bytes o) p →
      IpSpec.emtuS4 (conf s.config Q S F H) m (outgoing bytes o).source
          (outgoing bytes o).destination (outgoing bytes o).tos <
        20 + 4 * (((outgoing bytes o).options.length + 3) / 4) + p.length := by
    intro p e
    have := encoded_length bytes laws o oin e
    rw [vs, vd]
    show IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
      20 + 4 * (((held bytes o.options).length + 3) / 4) + p.length
    omega
  have routable' : ∃ hop rs,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop rs :=
    ⟨hop0, rs0, route0⟩
  have fragS : (outgoing bytes o).fragment = true := frag
  set payload := octets hdr.val ++ held bytes o.message.data with hpay
  -- The engine with the head popped and its charge released, related to the
  -- spec state with the head taken out: `transmit_fragments` runs on `s`,
  -- which is that engine with the queue and the charge put back.
  obtain ⟨dq, hpop, hdq⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
  have st0 := storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have freedLe : charge.val ≤ s.storage.val := by rw [chargev, ← mst, st0]; omega
  obtain ⟨w, -, hwv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := charge) (by omega))
  have wv : w.val = s.storage.val - charge.val := hwv.1
  have relP := pop_rel bytes rel holds dq hdq w (by rw [wv, chargev])
  obtain ⟨f, s', run, cfgEq, icmpSame, handles, out⟩ :=
    transmit_fragments4_spec bytes inst laws { s with icmp := dq, storage := w } s
      { m with icmpTransmitted := xs.map (outgoing bytes) } relP charge rfl
      (by show s.storage.val = w.val + charge.val; omega)
      { source := o.source, destination := o.destination, protocol := 1#u8, tos := o.tos,
        hop_limit := o.hop_limit, dont_fragment := false, id := 0#u16, draws := 0#u32,
        options := a, options_len := len, ext6 := .None }
      body hbin (some hdr) sa d hs hd l40 ((outgoing bytes o).request payload) vs vd rfl
      (by rw [IpSpec.request_protocol4 v4]; rfl) rfl rfl aopts.symm valid
      (by rw [hbv]; rfl) (size payload enc) room
  have v6d : isV6 o.destination = false := by rw [hd]; rfl
  rcases f with _ | _ | _
  · -- Sent: the fragments went, and the message leaves the queue.
    obtain ⟨id, packets, hop, routes, -, fr, pl, nh, fits, rel', -⟩ := out
    have go : send.Ip.emit_icmp inst s = ok (true, { s' with icmp := dq }) := by
      unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
      simp [get0, hb, tl, henc, is_v6_spec, v6d, run, icmpSame, hpop]
    refine ⟨true, { s' with icmp := dq }, go, cfgEq,
      handles.then_same rfl rfl rfl rfl, ?_⟩
    simp only [↓reduceIte]
    have nhI : IpSpec.NextHop (conf s.config Q S F H) m (outgoing bytes o).ipv6
        (outgoing bytes o).source (outgoing bytes o).destination (outgoing bytes o).tos hop
        routes := by
      rw [v4]
      cases nh with
      | direct here => exact .direct here
      | cached _ c found => exact .cached _ c found
      | default _ c a u => exact .default _ c a u
    have succ : ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine).sentFragments4
        (conf s.config Q S F H) ((outgoing bytes o).request payload) id packets hop routes =
        { m with
          transmitted := m.transmitted ++ packets.map (fun p => ⟨hop, p⟩)
          icmpTransmitted := xs.map (outgoing bytes), routes := routes
          recent := m.recent ++ [(IpSpec.Key.v4 (outgoing bytes o).source
            (outgoing bytes o).destination 1 id, m.now + (conf s.config Q S F H).mdl)]
          sent := m.record (conf s.config Q S F H) false packets } := by
      simp only [IpSpec.Machine.sentFragments4, IpSpec.request_protocol4 v4]
      rfl
    rw [succ] at fits rel'
    exact ⟨_, .accept (.emitIcmp4Fragments m (outgoing bytes o) (xs.map (outgoing bytes))
      payload packets id hop routes head v4 enc fragS fr pl ⟨nhI, route0.2.1, route0.2.2⟩) fits,
      rel'⟩
  · -- Busy: the plan can be cut and no planned successor fits.
    obtain ⟨same, plannable, none⟩ := out
    have go : send.Ip.emit_icmp inst s = ok (false, s') := by
      unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
      simp [get0, hb, tl, henc, is_v6_spec, v6d, run]
    refine ⟨false, s', go, cfgEq, handles, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨p, encp, cases⟩ := IpSpec.admitted_emit4_frag head v4 fragS routable' largeSpec adm
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp enc
    subst pe
    rcases cases with ⟨id, packets, hop, rs, fr, pl, nh, rfl, fits⟩ | ⟨unplanned, -⟩
    · refine none id packets hop rs fr pl ?_ ?_
      · cases nh with
        | direct here => exact .direct here
        | cached _ c found => exact .cached _ c found
        | default _ c a u => exact .default _ c a u
      · exact fits
    · exact unplanned plannable
  · -- Unplanned: the message goes back up refused when that fits.
    obtain ⟨same, unplanned⟩ := out
    subst s'
    have notPlannable : ¬ IpSpec.Plannable4 (conf s.config Q S F H) m
        ((outgoing bytes o).request payload) := by
      rcases unplanned with no | no
      · exact no
      · exfalso
        apply no
        have nh := route0.1
        rw [v4] at nh
        exact (routable_routes (cfg := conf s.config Q S F H)
          (m' := { m with icmpTransmitted := xs.map (outgoing bytes) }) (m := m) rfl _ _ _ _).mpr
          (routable_of_nextHop nh)
    obtain ⟨r, s'', p, hr, cfgEq', handles', encp, cases⟩ :=
      refuse_first_spec bytes inst laws s m rel o xs holds o40
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp enc
    subst pe
    have go : send.Ip.emit_icmp inst s = send.Ip.refuse_first inst s := by
      unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
      simp [get0, hb, tl, henc, is_v6_spec, v6d, run]
    refine ⟨r, s'', by rw [go, hr], cfgEq', handles', ?_⟩
    cases r
    · simp only [Bool.false_eq_true, ↓reduceIte] at cases ⊢
      obtain ⟨same', nofit⟩ := cases
      refine ⟨same', fun ⟨m', adm⟩ => ?_⟩
      obtain ⟨p', encp', cases'⟩ := IpSpec.admitted_emit4_frag head v4 fragS routable' largeSpec adm
      have pe' := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp' enc
      subst pe'
      rcases cases' with ⟨id, packets, hop, rs, fr, pl, -, rfl, fits⟩ | ⟨-, rfl, fits⟩
      · exact notPlannable (IpSpec.emitFragments4_plannable (opts _) (largeSpec _ enc) fr pl fits)
      · exact nofit fits
    · simp only [↓reduceIte] at cases ⊢
      obtain ⟨fit, rel'⟩ := cases
      exact ⟨_, .accept (.emitIcmpTooMany m (outgoing bytes o) (xs.map (outgoing bytes))
        payload hop0 rs0 head v4 enc fragS route0 (largeSpec payload enc) notPlannable) fit, rel'⟩

end FragmentArm

end IpRust

#print axioms IpSpec.emitFragments4_plannable
#print axioms IpSpec.admitted_emit4_frag
#print axioms IpRust.encode_icmp4_frag
#print axioms IpRust.emit_icmp_frag4
