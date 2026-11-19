import IpRustTransmitFragments6
import IpRustSend4Within
import IpRustSendMixed

/-! # Every send, inside the stream's room and past it

`send_refines` is `Steps.send`: the engine's `step` on `Message.send` for
every request is the spec's step under `Rel`, with the run limits `Limits`.
It is cases on the address families: both IPv4 (`send4_within`), both IPv6
(`send6_within`), or mixed (`send_mixed_refines`, refused). For IPv6,
`send6_within` is `send6_sendable_refines` for a `Sendable6` request and
`send6_fragments_within` for one that is not: inside the stream's room for
an Identification over `transmit_fragments6_spec`, past it with the engine
as it was (`transmit_fragments6_past_end`, `fresh_id6_past_end`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Send6Within

variable {B : Type} (bytes : B → List U8)

/-- A step with a run limit is a step with any limit that implies it. -/
theorem Within.mono {lim lim' : Prop} (imp : lim' → lim) {Q S F H : Usize}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} {msg : IpSpec.Message} {t : Bool}
    (w : Within bytes lim s m msg t s') : Within bytes lim' s m msg t s' := by
  obtain ⟨cfg, hs, out⟩ := w
  refine ⟨cfg, hs, ?_⟩
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨out.1, fun l => out.2 (imp l)⟩
  · simpa using out

/-- Past the stream's room for an Identification's draws,
`transmit_fragments6` finds no Identification (`fresh_id6_past_end`) and
sends nothing, with the engine as it was. -/
theorem transmit_fragments6_past_end {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (h : send.Head) (body : types.Held B) (src dst : U128)
    (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    send6.Ip.transmit_fragments6 inst s h body none 0#u64 = ok (false, s) := by
  obtain ⟨o, ho, -⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  unfold send6.Ip.transmit_fragments6
  rw [hs, hd] at ho
  simp only [hs, hd, ho, bind_ok]
  rcases o with _ | hp
  · rfl
  · simp only [fresh_id6_past_end s src dst past, bind_ok]

set_option maxHeartbeats 4000000 in
/-- `send` on a request from an IPv6 source to an IPv6 destination that is
not `Sendable6`, clipped to its buffers as `step` does: the spec's step for
`Message.send` under `Rel`, with the stream's room for an Identification's
draws as the run limit (`Within`). A request the host can fragment goes in
fragments or waits (`transmit_fragments6_spec`); past the limit
`fresh_id6` finds none and it waits with the engine as it was. One it
cannot fragment is refused (RFC 1122 3.4), and when the refusal does not fit
either, no step is admitted (`sendFragments6_fragmentable`). -/
theorem send6_fragments_within {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U128) (hs : r.source = .V6 src) (hd : r.destination = .V6 dst)
    (nsb : ¬ IpSpec.Sendable6 (conf s.config Q S F H) m (send bytes r)) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧
      Within bytes ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
        s m (.send (send bytes r)) b s' := by
  -- Clip the request to its buffers.
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hs' : r'.source = .V6 src := by rw [hr']; exact hs
  have hd' : r'.destination = .V6 dst := by rw [hr']; exact hd
  refine ⟨r', ?_⟩
  rw [← hsame] at nsb ⊢
  clear hr' ho hp
  have v6 : (send bytes r').ipv6 = true := by simp [send, hd', isV6]
  have not4 : ¬ IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r') :=
    fun h4 => absurd h4.1 (by rw [v6]; simp)
  have notF4 : ¬ IpSpec.Fragmentable4 (conf s.config Q S F H) m (send bytes r') :=
    fun f => absurd f.1 (by rw [v6]; simp)
  have rsrc : (send bytes r').source = a16 src := by simp [send, hs', addr]
  have rdst : (send bytes r').destination = a16 dst := by simp [send, hd', addr]
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · -- Uncountable: busy, and the spec admits nothing.
    refine ⟨false, s, hc, by unfold send.Ip.send; rw [hu]; simp only [decide_eq_true big, bind_ok,
      ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun _ ⟨m', adm⟩ => ?_⟩
    rcases IpSpec.admitted_send6_fragments v6 nsb adm with
      ⟨-, valid, -, -, _, _, _, _, fr, -⟩ | ⟨-, rfl, fits⟩
    · have l := fr.1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, opts, -⟩ := valid
      rw [heldP] at l
      rw [heldO] at opts
      have l1 := length_addr r'.source
      have l2 := length_addr r'.destination
      rw [refusedStorage, opts] at big
      simp only [List.length_nil] at big
      split at l1 <;> split at l2 <;> omega
    · have := fits.1
      rw [storage_emit, rel.storage, bv] at this
      simp only [output] at big
      omega
  have small : (output bytes (.Refused r')).storage < 2 ^ 64 := by omega
  have big' : ¬ 18446744073709551616 ≤ 1 + (output bytes (.Refused r')).storage := big
  have small8 : (send bytes r').payload.length + 8 < 2 ^ 64 := by
    rw [refusedStorage] at small; rw [heldP]
    have l1 := length_addr r'.source
    have l2 := length_addr r'.destination
    split at l1 <;> split at l2 <;> omega
  -- The refusal, when the request cannot be fragmented.
  have refused : ¬ IpSpec.Fragmentable6 (conf s.config Q S F H) m (send bytes r') →
      ∃ t s', engine.Ip.emit inst s (engine.Output.Refused r') = ok (t, s') ∧
        UpperStep bytes s m (.send (send bytes r')) t s' := by
    intro notF
    obtain ⟨c, hch, hcv⟩ := output_charge bytes laws (.Refused r') hin small
    obtain ⟨t, s', run, cfg, handles, out⟩ := emit_spec bytes inst s m rel (.Refused r') c hch
      hcv (by omega) hin trivial
    refine ⟨t, s', run, cfg, handles, ?_⟩
    by_cases taken : t = true
    · rw [ite_yes taken] at out ⊢
      obtain ⟨fits, rel'⟩ := out
      exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.refuse m _ ⟨not4, nsb⟩ notF4 notF)
        fits, rel'⟩
    · rw [ite_no taken] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
      rcases IpSpec.admitted_send6_fragments v6 nsb adm with
        ⟨large, valid, nd, assured, id, packets, hop, rs, fr, pl, -, rfl, fits⟩ |
          ⟨-, rfl, fits⟩
      · refine notF (IpSpec.sendFragments6_fragmentable v6 large valid nd assured fr pl ?_)
        have := fits.2.2.1
        simp only [List.length_append, List.length_map] at this
        omega
      · exact nofit fits
  -- The engine's tests.
  obtain ⟨emtu, he, hev⟩ := emtu_s6_spec inst bytes s m rel src dst
  obtain ⟨b, hb, hbiff⟩ := sendable6_at bytes inst laws s m m rel rfl r' hin src dst hs' hd' emtu
    hev.symm small8 ⟨_, supplied_jumbo_ok_spec bytes inst laws r' hin.2, Iff.rfl⟩
  have plainOk := held_is_empty_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r'.options hin.1
  have whole : (decide (held bytes r'.options = []) && b) = false := by
    cases b
    · simp
    · simp only [Bool.and_true, decide_eq_false_iff_not]
      intro e
      exact nsb (hbiff.mp ⟨rfl, by rw [heldO]; exact e⟩)
  obtain ⟨b1, hb1, hb1iff⟩ := fragmentable6_spec bytes inst laws s m rel r' hin src dst hs' hd'
    small8
  have go : send.Ip.send inst s r' = (if (decide (held bytes r'.options = []) && b1) = true then do
        let head ← send.Ip.head_of inst s r' 0#u16 0#u32
        send6.Ip.transmit_fragments6 inst s head r'.payload none 0#u64
      else engine.Ip.emit inst s (engine.Output.Refused r')) := by
    unfold send.Ip.send
    rw [hu]
    simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte, hs', hd']
    unfold send6.Ip.send6
    rw [plainOk, he, bind_ok, bind_ok, hb, bind_ok, whole]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hb1, bind_ok]
  by_cases fragOk : IpSpec.Fragmentable6 (conf s.config Q S F H) m (send bytes r')
  · obtain ⟨b1t, opts⟩ := hb1iff.mpr fragOk
    have plainTrue : (decide (held bytes r'.options = []) && b1) = true := by
      rw [b1t]; simp only [Bool.and_true, decide_eq_true_eq]; rw [← heldO]; exact opts
    rw [ite_yes plainTrue] at go
    obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, hext⟩ :=
      head_of6_spec bytes inst laws s r' hin dst hd'
    rw [hh, bind_ok] at go
    have rhop : (send bytes r').hopLimit.getD m.hopLimit = h.hop_limit.val := by
      rw [hhop, rel.hopLimit]; simp only [send]; cases r'.hop_limit <;> rfl
    by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
    swap
    · -- Past the stream's room: no Identification, the engine as it was.
      have past6 := transmit_fragments6_past_end bytes inst s m rel h r'.payload src dst
        (by rw [hsrc, hs']) (by rw [hdst, hd']) room
      refine ⟨false, s, hc, by rw [go]; exact past6, rfl, HandlesStep.refl s, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun inside => absurd inside room⟩
    obtain ⟨t, s', run, cfg, handles, out⟩ := transmit_fragments6_spec bytes inst laws s m rel h
      r'.payload hin.2 src dst (by rw [hsrc, hs']) (by rw [hdst, hd']) hext (send bytes r')
      rsrc rdst (by rw [htos]; rfl) (by rw [hproto]; rfl) rhop rfl fragOk room
    refine ⟨t, s', hc, by rw [go]; exact run, cfg, handles, ?_⟩
    by_cases taken : t = true
    · rw [ite_yes taken] at out ⊢
      obtain ⟨id, packets, hop, routes, fr, pl, nh, fits, rel'⟩ := out
      obtain ⟨-, large, valid, nd, assured, -⟩ := fragOk
      exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.sendFragments6 m _ id packets hop
        routes v6 large valid nd assured fr pl nh) fits, rel'⟩
    · rw [ite_no taken] at out ⊢
      obtain ⟨same, none_⟩ := out
      refine ⟨same, fun _ ⟨m', adm⟩ => ?_⟩
      rcases IpSpec.admitted_send6_fragments v6 nsb adm with
        ⟨-, -, -, -, id, packets, hop, rs, fr, pl, nh, rfl, fits⟩ | ⟨notF, -⟩
      · exact none_ id packets hop rs fr pl nh fits
      · exact notF fragOk
  · have plainFalse : ¬ (decide (held bytes r'.options = []) && b1) = true := by
      intro e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      exact fragOk (hb1iff.mp ⟨e.2, by rw [heldO]; exact e.1⟩)
    rw [ite_no plainFalse] at go
    obtain ⟨t, s', run, up⟩ := refused fragOk
    exact ⟨t, s', hc, by rw [go]; exact run, up.within _⟩


/-- `send` on any request from an IPv6 source to an IPv6 destination,
clipped to its buffers as `step` does: the spec's step for `Message.send`
under `Rel`, with the stream's room for an Identification as the run limit.
No premise and no contract is left. -/
theorem send6_within {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U128) (hs : r.source = .V6 src) (hd : r.destination = .V6 dst) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧
      Within bytes ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
        s m (.send (send bytes r)) b s' := by
  by_cases sb : IpSpec.Sendable6 (conf s.config Q S F H) m (send bytes r)
  · obtain ⟨r', b, s', hc, run, up⟩ := send6_sendable_refines bytes inst laws s m rel r src dst
      hs hd sb
    exact ⟨r', b, s', hc, run, up.within _⟩
  · exact send6_fragments_within bytes inst laws s m rel r src dst hs hd sb

/-- `Steps.send`: the engine's `step` on `Message.send`, for every request,
is the spec's step for it under `Rel` with the run limits `Limits`. -/
theorem send_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft) (r : engine.Send B) :
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Send r) (.send (send bytes r)) := by
  intro s m rel _
  have finish : ∀ (lim : Prop), (Limits s → lim) → (∃ r' b s',
      engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ Within bytes lim s m (.send (send bytes r)) b s') →
      ∃ b s', engine.Ip.step inst s (.Send r) = ok (b, s') ∧
        Within bytes (Limits s) s m (.send (send bytes r)) (taken (.Send r) b) s' := by
    intro lim imp ⟨r', b, s', hc, run, w⟩
    exact ⟨b, s', by simp only [engine.Ip.step, hc, bind_ok]; exact run, w.mono bytes imp⟩
  cases hs : r.source with
  | V4 src =>
    cases hd : r.destination with
    | V4 dst => exact finish _ (fun l => l.ids) (send4_within bytes inst laws s m rel r src dst hs hd)
    | V6 dst =>
      obtain ⟨r', b, s', hc, run, up⟩ := send_mixed_refines bytes inst laws s m rel r
        (by rw [hs, hd]; simp [isV6])
      exact finish True (fun _ => trivial) ⟨r', b, s', hc, run, up.within _⟩
  | V6 src =>
    cases hd : r.destination with
    | V4 dst =>
      obtain ⟨r', b, s', hc, run, up⟩ := send_mixed_refines bytes inst laws s m rel r
        (by rw [hs, hd]; simp [isV6])
      exact finish True (fun _ => trivial) ⟨r', b, s', hc, run, up.within _⟩
    | V6 dst => exact finish _ (fun l => l.ids) (send6_within bytes inst laws s m rel r src dst hs hd)

end Send6Within

end IpRust

#print axioms IpRust.Within.mono
#print axioms IpRust.transmit_fragments6_past_end
#print axioms IpRust.send6_fragments_within
#print axioms IpRust.send6_within
#print axioms IpRust.send_refines
