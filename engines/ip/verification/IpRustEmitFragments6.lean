import IpRustEmit6

/-! # Sending the oldest waiting ICMP message (`emitIcmp`), IPv6 fragments

An IPv6 message marked to go in fragments that does not fit EMTU_S whole,
of at most 65,535 octets, goes in RFC 8200 4.5's fragments
(`transmit_fragments6` with the ICMP header and the message's charge
released in the same step, `Transition.emitIcmp6Fragments`); an ICMPv6
error spends 1000 of the error send credit (RFC 4443 2.4(f)).

`TransmitIcmpFragments6` is the contract of that call, in the form
`TransmitFragments4` has for IPv4 (the ICMP header, `freed`, and the
engine `s0` that differs from the related `s` only in the ICMP queue and
the storage the call releases). It differs from `TransmitFragments6`, the
send's contract, in its premises: an ICMPv6 message (Next Header 58, so no
Per-Fragment headers) too large for EMTU_S whole and of at most 65,535
octets, not `Fragmentable6` (which also asks for the send's receiver
limit and the plan's size). Past the stream's room it answers false with
the engine as it was (`fresh_id6_past_end`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section EmitFragments6

variable {B : Type} (bytes : B → List U8)

/-- The contract of `send6.Ip.transmit_fragments6` for an ICMPv6 message:
the ICMP header `hdr` before the data `body`, the message's charge `freed`
released in the same step. Taken: fragments `Fragments6` admits, cut as
RFC 8200 4.5's plan cuts them (`Planned6`), went to the engine's next hop,
and the spec's successor from the state the related engine stands for
fits and is related to the new engine with that engine's ICMP queue.
Refused: the engine is unchanged, and inside the stream's room for an
Identification's draws no successor of any Identification, planned
fragments and next hop fits. -/
def TransmitIcmpFragments6 : Prop :=
  ∀ {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) {draft : Draft → List U8},
    BufferLaws bytes inst draft →
  ∀ (s s0 : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
  ∀ (freed : U64), s0 = { s with icmp := s0.icmp, storage := s0.storage } →
    s0.storage.val = s.storage.val + freed.val →
  ∀ (h : send.Head) (body : types.Held B), HeldIn bytes body →
  ∀ (hdr : Array U8 8#usize) (src dst : U128),
    h.source = .V6 src → h.destination = .V6 dst → h.protocol = 58#u8 → h.ext6 = .None →
  ∀ (req : IpSpec.Send), req.source = a16 src → req.destination = a16 dst →
    req.tos = h.tos.val → req.protocol = 58 →
    req.hopLimit.getD m.hopLimit = h.hop_limit.val →
    req.payload = octets hdr.val ++ held bytes body → req.payload.length ≤ 65535 →
    IpSpec.emtuS6 (conf s.config Q S F H) m req.source req.destination <
      40 + req.payload.length →
  ∃ r s', send6.Ip.transmit_fragments6 inst s0 h body (some hdr) freed = ok (r, s') ∧
    s'.config = s.config ∧ s'.icmp = s0.icmp ∧ HandlesStep s0 s' ∧
    if r = true then
      ∃ id packets hop routes, IpSpec.Fragments6 (conf s.config Q S F H) m req id packets ∧
        IpSpec.Planned6 (conf s.config Q S F H) m req packets ∧
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop routes ∧
        (sentFragments6 (conf s.config Q S F H) m req id packets hop routes).Fits
          (conf s.config Q S F H) ∧
        Rel bytes { s' with icmp := s.icmp }
          (sentFragments6 (conf s.config Q S F H) m req id packets hop routes)
    else s' = s0 ∧ ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength →
      ∀ id packets hop routes,
        IpSpec.Fragments6 (conf s.config Q S F H) m req id packets →
        IpSpec.Planned6 (conf s.config Q S F H) m req packets →
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop routes →
        ¬ (sentFragments6 (conf s.config Q S F H) m req id packets hop routes).Fits
          (conf s.config Q S F H))

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `emit_icmp` when the oldest message is IPv6, has a next hop, does not
fit EMTU_S whole, is marked to go in fragments, is at most 65,535 octets
and is not an ICMPv6 error short of send credit
(`Transition.emitIcmp6Fragments`), given the contract of
`transmit_fragments6`: inside the stream's room for an Identification's
draws, the frozen step; past it, nothing happens. Taken, the fragments
went and the message leaves the queue, an error spending 1000 of the send
credit; not taken, the engine is unchanged and (inside the room) no
successor fits: the whole packet does not fit EMTU_S, and no planned
fragments fit. -/
theorem emit_icmp_frag6 (tf : TransmitIcmpFragments6 bytes) {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (big : ¬ Whole6 bytes s m o sa d) (frag : o.fragment = true)
    (small : 8 + (held bytes o.message.data).length ≤ 65535)
    (credit : ¬ ((outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000)) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧
      Within bytes ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) s m
        .emitIcmp r s' := by
  obtain ⟨head, oin, v6, vs, vd, fr, tl, hdr, body, a, len, charge, enc, hbv, hbin, chargev,
    henc⟩ := arm6_start bytes inst laws s m rel o xs holds kept sa d hs hd routable
  have nr : ¬ Refused6 bytes s m o sa d := by
    rintro (⟨-, f | b⟩ | c)
    · rw [frag] at f; cases f
    · omega
    · exact credit c
  simp only [nr, ↓reduceIte, decide_eq_false big] at henc
  obtain ⟨hop0, rs0, route0⟩ := routable
  set payload := octets hdr.val ++ held bytes o.message.data with hpay
  have plen : payload.length = 8 + (held bytes o.message.data).length :=
    encoded_length bytes laws o oin enc
  set req := (outgoing bytes o).request payload with hreq
  have rproto : req.protocol = 58 := by
    simp only [hreq, IpSpec.IcmpOutgoing.request, v6, ↓reduceIte]
  have rlen : req.payload.length = 8 + (held bytes o.message.data).length := plen
  have ext : (if 65535 < 8 + (held bytes o.message.data).length then send.Ext6.Jumbo
      else send.Ext6.None) = .None := by simp only [show ¬ 65535 < 8 + (held bytes o.message.data).length by omega, ↓reduceIte]
  have large : IpSpec.emtuS6 (conf s.config Q S F H) m (outgoing bytes o).source
      (outgoing bytes o).destination < 40 + payload.length := by
    rw [vs, vd, plen]
    unfold Whole6 at big
    rw [ite_no (show ¬ 65535 < 8 + (held bytes o.message.data).length by omega)] at big
    omega
  -- `transmit_fragments6` runs on `s`, which is the engine with the head
  -- popped and its charge released, with the queue and the charge put back.
  obtain ⟨dq, hpop, hdq⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
  have st0 := storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have freedLe : charge.val ≤ s.storage.val := by rw [chargev, ← mst, st0]; omega
  obtain ⟨w, -, hwv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := charge) (by omega))
  have wv : w.val = s.storage.val - charge.val := hwv.1
  have relP := pop_rel bytes rel holds dq hdq w (by rw [wv, chargev])
  obtain ⟨t, s', run, cfgEq, icmpSame, handles, out⟩ :=
    tf inst laws { s with icmp := dq, storage := w } s
      { m with icmpTransmitted := xs.map (outgoing bytes) } relP charge rfl
      (by show s.storage.val = w.val + charge.val; omega)
      { source := o.source, destination := o.destination, protocol := 58#u8, tos := o.tos,
        hop_limit := o.hop_limit, dont_fragment := true, id := 0#u16, draws := 0#u32,
        options := a, options_len := len,
        ext6 := (if 65535 < 8 + (held bytes o.message.data).length then .Jumbo else .None) }
      body hbin hdr sa d hs hd rfl ext req vs vd rfl rproto rfl (by rw [hbv]; rfl)
      (by rw [rlen]; exact small) large
  have v6d : isV6 o.destination = true := by rw [hd]; rfl
  cases t
  · -- Not taken: the engine is as it was.
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, none⟩ := out
    subst s'
    have hr : send.Ip.emit_icmp inst s = ok (false, s) := by
      unfold send.Ip.emit_icmp; simp [fr, tl, henc, run, is_v6_spec, v6d]
    refine ⟨false, s, hr, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun room ⟨m', adm⟩ => ?_⟩
    obtain ⟨p, encp, -, cases⟩ := IpSpec.admitted_emit6 head v6 ⟨hop0, rs0, route0⟩ adm
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp enc
    subst pe
    rcases cases with ⟨P', -, -, e', fits', -⟩ | ⟨-, -, id, packets, hop, rs', fr', pl', nh', rfl,
      fits'⟩
    · have pl : P'.length = 40 + IpSpec.sendPayloadLength6 req := e'.1
      have spl := request6_length bytes o v6 payload plen
      rw [vs, vd, pl, spl] at fits'
      exact big (by unfold Whole6; omega)
    · refine none room id packets hop rs' fr' pl' ?_ fits'
      cases nh' with
      | direct here => exact .direct here
      | cached _ c found => exact .cached _ c found
      | default _ c a u => exact .default _ c a u
  · -- Taken: the fragments went.
    simp only [↓reduceIte] at out
    obtain ⟨id, packets, hop, routes, fr', pl', nh, fits, relq⟩ := out
    have relq' : Rel bytes { s' with icmp := dq }
        (sentFragments6 (conf s.config Q S F H)
          ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) req id packets
          hop routes) := relq
    have creditEq : (sentFragments6 (conf s.config Q S F H)
        ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) req id packets hop
        routes).errorSendCredit = s'.error_send_credit.val := relq'.errorSendCredit
    have enough : (outgoing bytes o).error6 = true → 1000 ≤ s'.error_send_credit.val := by
      intro e
      rw [← creditEq]
      show 1000 ≤ m.errorSendCredit
      rw [rel.errorSendCredit]; by_contra lt; exact credit ⟨e, by omega⟩
    obtain ⟨s2, hrun, c2, e1, e2, e3, e4, rel2⟩ :=
      pop_spend6 bytes s' _ o dq (by rw [icmpSame]; exact hpop) relq' creditEq enough
    have hr : send.Ip.emit_icmp inst s = ok (true, s2) := by
      unfold send.Ip.emit_icmp; simp [fr, tl, henc, run, is_v6_spec, v6d]; simpa using hrun
    refine ⟨true, s2, hr, by rw [c2, cfgEq], handles.then_same e1 e2 e3 e4, ?_⟩
    simp only [↓reduceIte]
    have nhI : IpSpec.NextHop (conf s.config Q S F H) m (outgoing bytes o).ipv6
        (outgoing bytes o).source (outgoing bytes o).destination (outgoing bytes o).tos hop
        routes := by
      rw [v6]
      cases nh with
      | direct here => exact .direct here
      | cached _ c found => exact .cached _ c found
      | default _ c a u => exact .default _ c a u
    have routeI : IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes :=
      ⟨nhI, route0.2.1, route0.2.2⟩
    have creditS : (outgoing bytes o).error6 = true → 1000 ≤ m.errorSendCredit := by
      intro e; rw [rel.errorSendCredit]; by_contra lt; exact credit ⟨e, by omega⟩
    exact ⟨_, .accept (.emitIcmp6Fragments m (outgoing bytes o) (xs.map (outgoing bytes))
      payload packets id hop routes head v6 enc frag large fr' pl' creditS routeI) fits, rel2⟩

end EmitFragments6

end IpRust

#print axioms IpRust.emit_icmp_frag6
