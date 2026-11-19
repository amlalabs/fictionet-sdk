import IpRustEmitFragments4
import IpRustIcmpFragments6

/-! # `emit_icmp`, every case (`emitIcmp`)

`emit_icmp_refines`: the step theorem of `Message.emitIcmp` in the form
`Steps.emitIcmp` takes, from any related state with the spec's `Kept`,
within the run limits (`Limits`). `emit_icmp_refines_of` is the case split
over the contract of `transmit_fragments6` for an ICMPv6 message
(`TransmitIcmpFragments6`), which `transmit_icmp_fragments6_spec`
discharges.

The case split follows the engine: nothing waits (`emit_icmp_empty`); the
oldest message has no next hop (`emit_icmp_no_route`); otherwise its
family, the same at both ends (`OutgoingIn`). IPv4: whole
(`emit_icmp_whole4`), too large and unmarked (`emit_icmp_big4`), too large
and marked (`emit_icmp_frag4`). IPv6: the engine gives up
(`emit_icmp_refused6`), whole (`emit_icmp_whole6`), in fragments
(`emit_icmp_frag6`). Past the stream's room for an Identification's draws
(a run limit), the IPv4 arms that draw one are taken here: a whole
datagram waits with the engine as it was, and fragments wait or go back
up refused as `transmit_fragments4_any` answers. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section EmitIcmp

variable {B : Type} (bytes : B → List U8)

variable {bytes} in
/-- `Within` under a limit holds under any stronger one. -/
theorem Within.mono {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    {msg : IpSpec.Message} {r : Bool} {lim lim' : Prop} (w : Within bytes lim s m msg r s')
    (le : lim' → lim) : Within bytes lim' s m msg r s' := by
  obtain ⟨cfg, hs, out⟩ := w
  refine ⟨cfg, hs, ?_⟩
  cases r
  · simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨out.1, fun l => out.2 (le l)⟩
  · simp only [↓reduceIte] at out ⊢
    exact out

set_option linter.unusedSimpArgs false in
/-- `emit_icmp` on an IPv4 message with a next hop that fits EMTU_S whole,
past the stream's room for an Identification's draws: `fresh_id` finds
none, and the engine is as it was. -/
theorem emit_icmp_whole4_past {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U32) (hs : o.source = .V4 sa) (hd : o.destination = .V4 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (whole : 20 + 4 * (((held bytes o.options).length + 3) / 4) +
      (8 + (held bytes o.message.data).length) ≤
        IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val)
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    send.Ip.emit_icmp inst s = ok (false, s) := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  have v4 : (outgoing bytes o).ipv6 = false := by rw [outgoing_ipv6, hd]; rfl
  have o40 : (held bytes o.options).length ≤ 40 := optOk.1
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bt : b = true := biff.mpr routable
  subst bt
  obtain ⟨hop0, rs0, route0⟩ := routable
  have vd : (outgoing bytes o).destination = a4 d := by simp [outgoing, hd, addr]
  have clean := route0.2.2 v4
  rw [vd] at clean
  obtain ⟨c, hdr, body, a, len, charge, hc, enc, hbv, hbin, l40, aopts, chargev, henc⟩ :=
    encode_icmp4_whole bytes inst laws s m rel o oin o40 sa d hs hd clean whole
  have cn : c = none := by
    rw [fresh_id_past_end inst s sa d 1#u8 past] at hc
    simp only [ok.injEq] at hc
    exact hc.symm
  subst cn
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  have tl : send.Ip.first_too_large inst s = ok false := by
    rw [first_too_large4_spec bytes inst s m rel o xs holds oin o40 sa d hs hd]
    simp [whole]
  unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
  simp [get0, hb, tl, henc]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `emit_icmp` on an IPv4 message with a next hop, too large to go whole
and marked to go in fragments, past the stream's room for an
Identification's draws: nothing goes, or, for a message the host cannot
cut into its plan (`transmit_fragments4_any`), it goes back up refused
(`Transition.emitIcmpTooMany`) when that fits. -/
theorem emit_icmp_frag4_past {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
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
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧
      Within bytes ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) s m
        .emitIcmp r s' := by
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
  have fragS : (outgoing bytes o).fragment = true := frag
  set payload := octets hdr.val ++ held bytes o.message.data with hpay
  obtain ⟨dq, hpop, hdq⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
  have st0 := storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have freedLe : charge.val ≤ s.storage.val := by rw [chargev, ← mst, st0]; omega
  obtain ⟨w, -, hwv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := charge) (by omega))
  have wv : w.val = s.storage.val - charge.val := hwv.1
  have relP := pop_rel bytes rel holds dq hdq w (by rw [wv, chargev])
  obtain ⟨f, s', run, cfgEq, -, handles, -, pastOut⟩ :=
    transmit_fragments4_any bytes inst laws { s with icmp := dq, storage := w } s
      { m with icmpTransmitted := xs.map (outgoing bytes) } relP charge rfl
      (by show s.storage.val = w.val + charge.val; omega)
      { source := o.source, destination := o.destination, protocol := 1#u8, tos := o.tos,
        hop_limit := o.hop_limit, dont_fragment := false, id := 0#u16, draws := 0#u32,
        options := a, options_len := len, ext6 := .None }
      body hbin (some hdr) sa d hs hd l40 ((outgoing bytes o).request payload) vs vd rfl
      (by rw [IpSpec.request_protocol4 v4]; rfl) rfl rfl aopts.symm valid
      (by rw [hbv]; rfl) (size payload enc)
  obtain ⟨same, notSent, unplanned⟩ := pastOut past
  subst s'
  have v6d : isV6 o.destination = false := by rw [hd]; rfl
  rcases f with _ | _ | _
  · exact absurd rfl notSent
  · -- Busy: nothing changes.
    have go : send.Ip.emit_icmp inst s = ok (false, s) := by
      unfold send.Ip.emit_icmp send.Ip.first_routable send.Ip.encode_first
      simp [get0, hb, tl, henc, is_v6_spec, v6d, run]
    exact ⟨false, s, go, rfl, HandlesStep.refl s, by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, fun room => absurd room past⟩⟩
  · -- Unplanned: the message goes back up refused when that fits.
    have notPlannable : ¬ IpSpec.Plannable4 (conf s.config Q S F H) m
        ((outgoing bytes o).request payload) := by
      rcases unplanned rfl with no | no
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
      exact ⟨cases.1, fun room => absurd room past⟩
    · simp only [↓reduceIte] at cases ⊢
      obtain ⟨fit, rel'⟩ := cases
      exact ⟨_, .accept (.emitIcmpTooMany m (outgoing bytes o) (xs.map (outgoing bytes))
        payload hop0 rs0 head v4 enc fragS route0 (largeSpec payload enc) notPlannable) fit, rel'⟩

set_option maxHeartbeats 4000000 in
/-- The step theorem of `Message.emitIcmp`, given the contract of
`transmit_fragments6` for an ICMPv6 message: from any related state with
`Kept`, `emit_icmp` returns, and within the run limits it is the spec's
`emitIcmp` step or, not taken, the engine is as it was and the spec admits
none. -/
theorem emit_icmp_refines_of (tf : TransmitIcmpFragments6 bytes) {Draft : Type}
    {draft : Draft → List U8} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (kept : IpSpec.Kept (conf s.config Q S F H) m) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧
      Within bytes (Limits s) s m .emitIcmp r s' := by
  have idsOf : Limits s → (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength :=
    fun l => l.ids
  obtain ⟨ixs, iheld, -, -⟩ := rel.icmp
  rcases ixs with _ | ⟨o, xs⟩
  · obtain ⟨run, up⟩ := emit_icmp_empty bytes inst s m rel iheld
    exact ⟨false, s, run, up.within _⟩
  obtain ⟨-, oin⟩ := head_view bytes rel iheld
  by_cases routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes
  swap
  · obtain ⟨r, s', run, up⟩ := emit_icmp_no_route bytes inst laws s m rel o xs iheld kept routable
    exact ⟨r, s', run, up.within _⟩
  have fam : isV6 o.source = isV6 o.destination := oin.2.2.2.2.1
  rcases hd : o.destination with d | d
  · -- IPv4.
    obtain ⟨sa, hs⟩ : ∃ sa, o.source = .V4 sa := by
      rw [hd] at fam
      cases h : o.source with
      | V4 sa => exact ⟨sa, rfl⟩
      | V6 _ => rw [h] at fam; cases fam
    by_cases whole : 20 + 4 * (((held bytes o.options).length + 3) / 4) +
        (8 + (held bytes o.message.data).length) ≤
          IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val
    · by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
      · obtain ⟨r, s', run, up⟩ := emit_icmp_whole4 bytes inst laws s m rel o xs iheld kept sa d
          hs hd routable whole room
        exact ⟨r, s', run, up.within _⟩
      · refine ⟨false, s, emit_icmp_whole4_past bytes inst laws s m rel o xs iheld kept sa d hs hd
          routable whole room, rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun l => absurd (idsOf l) room⟩
    · have big : IpSpec.emtuS4 (conf s.config Q S F H) m (a4 sa) (a4 d) o.tos.val <
          20 + 4 * (((held bytes o.options).length + 3) / 4) +
            (8 + (held bytes o.message.data).length) := by omega
      cases frag : o.fragment
      · obtain ⟨r, s', run, up⟩ := emit_icmp_big4 bytes inst laws s m rel o xs iheld kept sa d
          hs hd routable big frag
        exact ⟨r, s', run, up.within _⟩
      · by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
        · obtain ⟨r, s', run, up⟩ := emit_icmp_frag4 bytes inst laws s m rel o xs iheld kept sa d
            hs hd routable big frag room
          exact ⟨r, s', run, up.within _⟩
        · obtain ⟨r, s', run, w⟩ := emit_icmp_frag4_past bytes inst laws s m rel o xs iheld kept
            sa d hs hd routable big frag room
          exact ⟨r, s', run, w.mono idsOf⟩
  · -- IPv6.
    obtain ⟨sa, hs⟩ : ∃ sa, o.source = .V6 sa := by
      rw [hd] at fam
      cases h : o.source with
      | V6 sa => exact ⟨sa, rfl⟩
      | V4 _ => rw [h] at fam; cases fam
    by_cases refused : Refused6 bytes s m o sa d
    · obtain ⟨run, up⟩ := emit_icmp_refused6 bytes inst laws s m rel o xs iheld kept sa d hs hd
        routable refused
      exact ⟨false, s, run, up.within _⟩
    have credit : ¬ ((outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000) :=
      fun c => refused (.inr c)
    by_cases whole : Whole6 bytes s m o sa d
    · obtain ⟨r, s', run, up⟩ := emit_icmp_whole6 bytes inst laws s m rel o xs iheld kept sa d
        hs hd routable whole credit
      exact ⟨r, s', run, up.within _⟩
    · have frag : o.fragment = true := by
        cases f : o.fragment
        · exact absurd (.inl ⟨whole, .inl f⟩) refused
        · rfl
      have small : 8 + (held bytes o.message.data).length ≤ 65535 := by
        by_contra b
        exact refused (.inl ⟨whole, .inr (by omega)⟩)
      obtain ⟨r, s', run, w⟩ := emit_icmp_frag6 bytes tf inst laws s m rel o xs iheld kept sa d
        hs hd routable whole frag small credit
      exact ⟨r, s', run, w.mono idsOf⟩

/-- The step theorem of `Message.emitIcmp`: from any related state with
`Kept`, `emit_icmp` returns, and within the run limits it is the spec's
`emitIcmp` step or, not taken, the engine is as it was and the spec admits
none. -/
theorem emit_icmp_refines {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (kept : IpSpec.Kept (conf s.config Q S F H) m) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧
      Within bytes (Limits s) s m .emitIcmp r s' :=
  emit_icmp_refines_of bytes (transmit_icmp_fragments6_spec bytes) laws s m rel kept

end EmitIcmp

end IpRust

#print axioms IpRust.Within.mono
#print axioms IpRust.emit_icmp_whole4_past
#print axioms IpRust.emit_icmp_frag4_past
#print axioms IpRust.emit_icmp_refines_of
#print axioms IpRust.emit_icmp_refines
