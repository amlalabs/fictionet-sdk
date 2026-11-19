import IpRustTransmitFragments4Spec
import IpRustEngine

/-! # Every IPv4 send, inside the stream's room and past it

`send4_within`: the engine's `send` on any request from an IPv4 source to an
IPv4 destination, clipped to its buffers as `step` does, is the spec's step
for `Message.send` with the stream's room for an Identification
(`(view s.ids).pos + 32 ≤ keystreamLength`) as its run limit (`Within`): when
`send` takes the request the spec admits it to a related state, and when it
does not the engine is as it was and, inside the limit, the spec admits
nothing. Past the limit `fresh_id` finds no Identification
(`fresh_id_past_end`), so a non-atomic send is refused with the engine as it
was; an atomic one draws nothing and goes as inside it.

`send4_fragments_within` is the arm for a request with Don't Fragment clear
that is not `Sendable4`, over `transmit_fragments4_any`; `send4_whole_past_end`
the whole arm past the limit; inside it the arms are `send4_whole_refines` and
`send4_df_refines`. `send4_refines` is `send4_within` inside the limit, as
`UpperStep`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section SendWithin

variable {B : Type} (bytes : B → List U8)

set_option maxHeartbeats 4000000 in
/-- `send` on a request from an IPv4 source to an IPv4 destination with
Don't Fragment clear that is not `Sendable4`, clipped to its buffers as
`step` does: the spec's step for `Message.send` under `Rel`, with the
stream's room for an Identification as the run limit. -/
theorem send4_fragments_within {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (df : r.dont_fragment = false)
    (nsb : ¬ IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r)) :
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
  have hs' : r'.source = .V4 src := by rw [hr']; exact hs
  have hd' : r'.destination = .V4 dst := by rw [hr']; exact hd
  have df' : r'.dont_fragment = false := by rw [hr']; exact df
  refine ⟨r', ?_⟩
  rw [← hsame] at nsb ⊢
  clear hr' ho hp
  have v4 : (send bytes r').ipv6 = false := by simp [send, hd', isV6]
  have dfs : (send bytes r').dontFragment = false := by simp [send, df']
  have not6 : ¬ IpSpec.Sendable6 (conf s.config Q S F H) m (send bytes r') :=
    fun h6 => absurd h6.1 (by rw [v4]; simp)
  have rsrc : (send bytes r').source = a4 src := by simp [send, hs', addr]
  have rdst : (send bytes r').destination = a4 dst := by simp [send, hd', addr]
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  have setTos : (send bytes r').tos = r'.tos.val := rfl
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · -- Uncountable: busy, and the spec admits nothing.
    refine ⟨false, s, hc, ?_, UpperStep.within ⟨rfl, HandlesStep.refl s, ?_⟩ _⟩
    · unfold send.Ip.send; rw [hu]; simp only [decide_eq_true big, bind_ok, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
    rcases IpSpec.admitted_send4_fragments v4 nsb adm with ⟨ok, -⟩ | ⟨-, rfl, fits⟩
    · obtain ⟨o40, -, size⟩ := sendable4_facts ok
      rw [heldO] at o40; rw [heldP] at size
      have l1 := length_addr r'.source
      have l2 := length_addr r'.destination
      rw [refusedStorage] at big
      split at l1 <;> split at l2 <;> omega
    · have := fits.1
      rw [storage_emit, rel.storage, bv] at this
      simp only [output] at big
      omega
  · have small : (output bytes (.Refused r')).storage < 2 ^ 64 := by omega
    have big' : ¬ 18446744073709551616 ≤ 1 + (output bytes (.Refused r')).storage := big
    obtain ⟨emtu, b1, he, hb1, hiff⟩ :=
      sendable4_whole bytes inst laws s m rel r' hin src dst hs' hd'
    have b1f : b1 = false := by
      cases hb : b1
      · rfl
      · exact absurd (hiff.mp hb) nsb
    obtain ⟨b2, hb2, hiff2⟩ := sendable4_set bytes inst laws s m rel r' hin src dst hs' hd'
      65535#u64
    rw [← rsrc, ← rdst, ← setTos] at hiff2
    -- The refusal, when the request cannot be fragmented.
    have refused : ¬ IpSpec.Fragmentable4 (conf s.config Q S F H) m (send bytes r') →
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
        exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.refuse m _ ⟨nsb, not6⟩ notF
          (fun f => absurd f.1 (by rw [v4]; simp))) fits,
          rel'⟩
      · rw [ite_no taken] at out ⊢
        obtain ⟨same, nofit⟩ := out
        refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
        rcases IpSpec.admitted_send4_fragments v4 nsb adm with
          ⟨ok, _, _, _, _, fr, pl, -, rfl, fits⟩ | ⟨-, rfl, fits⟩
        · exact notF ⟨v4, dfs, ok, IpSpec.sendFragments4_plannable nsb ok fr pl fits⟩
        · exact nofit fits
    cases hb2v : b2
    · -- Not fragmentable: refused, when the refusal fits.
      have notF : ¬ IpSpec.Fragmentable4 (conf s.config Q S F H) m (send bytes r') :=
        fun f => absurd (hiff2.mpr f.2.2.1) (by rw [hb2v]; simp)
      obtain ⟨t, s', run, up⟩ := refused notF
      refine ⟨t, s', hc, ?_, up.within _⟩
      unfold send.Ip.send; rw [hu]
      simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, run]
    · have sb2 := hiff2.mp hb2v
      obtain ⟨o40, sender, total⟩ := sendable4_facts sb2
      obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, -, -, -, hlen, hopts⟩ :=
        head_of4_spec bytes inst laws s r' hin dst hd' 0#u16 0#u32
      obtain ⟨pl, hpl, hspan, hbuf⟩ := held_clone_spec bytes laws r'.payload
      have plIn : HeldIn bytes pl := by
        unfold HeldIn; rw [hspan, hbuf]; exact hin.2
      have plHeld : held bytes pl = held bytes r'.payload := by
        unfold held; rw [hspan, hbuf]
      have rttl : (send bytes r').hopLimit.getD m.ttl = h.hop_limit.val := by
        rw [hhop, rel.ttl]; simp only [send]; cases r'.hop_limit <;> rfl
      obtain ⟨f, s', run, cfg, icmpSame, handles, inside, past⟩ := transmit_fragments4_any bytes
        inst laws s s m rel 0#u64 rfl (by simp) h pl plIn none src dst (by rw [hsrc, hs'])
        (by rw [hdst, hd']) hlen (send bytes r') rsrc rdst (by rw [htos]; rfl)
        (by rw [hproto]; rfl) dfs rttl (head_options bytes r' h o40 hopts) sender
        (by show _ = [] ++ _; rw [plHeld]; rfl) total
      have sameIcmp : { s' with icmp := s.icmp } = s' := by rw [← icmpSame]
      rcases f with _ | _ | _
      · -- Sent: only inside the stream's room.
        by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
        swap
        · exact absurd rfl (past room).2.1
        obtain ⟨id, packets, hop, routes, -, fr, pl', nh, fits, rel', -⟩ := inside room
        rw [sameIcmp] at rel'
        have go : send.Ip.send inst s r' = ok (true, s') := by
          unfold send.Ip.send; rw [hu]
          simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, df', hh, hpl, run]
        refine ⟨true, s', hc, go, UpperStep.within ⟨cfg, handles, ?_⟩ _⟩
        simp only [↓reduceIte]
        exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.sendFragments4 m _ id packets hop
          routes v4 dfs sb2 fr pl' nh) fits, rel'⟩
      · -- Busy: inside the stream's room the request is fragmentable, so never refused,
        -- and no fragments fit; past it the engine is as it was.
        have hss : s' = s := by
          by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
          · exact (inside room).1
          · exact (past room).1
        have go : send.Ip.send inst s r' = ok (false, s') := by
          unfold send.Ip.send; rw [hu]
          simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, df', hh, hpl, run]
        rw [hss] at go
        refine ⟨false, s, hc, go, rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, fun room ⟨m', adm⟩ => ?_⟩
        obtain ⟨-, plannable, none⟩ := inside room
        rcases IpSpec.admitted_send4_fragments v4 nsb adm with
          ⟨-, id, packets, hop, rs, fr, pl', nh, rfl, fits⟩ | ⟨notF, -⟩
        · exact none id packets hop rs fr pl' nh fits
        · exact notF ⟨v4, dfs, sb2, plannable⟩
      · -- Unplanned: the request cannot be fragmented, so it is refused.
        obtain ⟨hss, unplanned⟩ : s' = s ∧ (¬ IpSpec.Plannable4 (conf s.config Q S F H) m
            (send bytes r') ∨ ¬ IpSpec.Routable (conf s.config Q S F H) m false
              (send bytes r').source (send bytes r').destination (send bytes r').tos) := by
          by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
          · exact inside room
          · exact ⟨(past room).1, (past room).2.2 rfl⟩
        have go : send.Ip.send inst s r' = engine.Ip.emit inst s' (engine.Output.Refused r') := by
          unfold send.Ip.send; rw [hu]
          simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, df', hh, hpl, run]
        rw [hss] at go
        have notF : ¬ IpSpec.Fragmentable4 (conf s.config Q S F H) m (send bytes r') := by
          rintro ⟨-, -, ok, plannable⟩
          rcases unplanned with no | no
          · exact no plannable
          · exact no ((routable_routes rfl _ _ _ _).mp ok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        obtain ⟨t, s', run', up⟩ := refused notF
        exact ⟨t, s', hc, by rw [go]; exact run', up.within _⟩

/-- Past the stream's room for an Identification, `send` on a `Sendable4`
request from an IPv4 source to an IPv4 destination with Don't Fragment clear
finds none (`fresh_id_past_end`) and refuses it with the engine as it was. -/
theorem send4_whole_past_end {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (df : r.dont_fragment = false)
    (sb : IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r))
    (past : ¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (false, s) := by
  -- Clip the request to its buffers.
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hs' : r'.source = .V4 src := by rw [hr']; exact hs
  have hd' : r'.destination = .V4 dst := by rw [hr']; exact hd
  have df' : r'.dont_fragment = false := by rw [hr']; exact df
  refine ⟨r', hc, ?_⟩
  rw [← hsame] at sb
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  have small : ¬ 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage := by
    obtain ⟨o40, -, size⟩ := sendable4_facts sb
    rw [heldO] at o40; rw [heldP] at size
    have l1 := length_addr r'.source
    have l2 := length_addr r'.destination
    rw [refused_storage_eq bytes r']
    split at l1 <;> split at l2 <;> omega
  obtain ⟨emtu, b1, he, hb1, hiff⟩ := sendable4_whole bytes inst laws s m rel r' hin src dst hs' hd'
  have b1t : b1 = true := hiff.mpr sb
  unfold send.Ip.send
  rw [hu]; simp only [decide_eq_false small, bind_ok, Bool.false_eq_true, ↓reduceIte]
  simp [hs', hd', he, hb1, b1t, df', fresh_id_past_end inst s src dst r'.protocol past]

/-- `send` on any request from an IPv4 source to an IPv4 destination, clipped
to its buffers as `step` does: the spec's step for `Message.send` under
`Rel`, with the stream's room for an Identification as the run limit. No
premise and no contract is left. -/
theorem send4_within {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧
      Within bytes ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
        s m (.send (send bytes r)) b s' := by
  cases df : r.dont_fragment
  · by_cases sb : IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r)
    · by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
      · obtain ⟨r', b, s', hc, run, up, -⟩ :=
          send4_whole_refines bytes inst laws s m rel r src dst hs hd df sb room
        exact ⟨r', b, s', hc, run, up.within _⟩
      · obtain ⟨r', hc, run⟩ :=
          send4_whole_past_end bytes inst laws s m rel r src dst hs hd df sb room
        refine ⟨r', false, s, hc, run, rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun inside => absurd inside room⟩
    · exact send4_fragments_within bytes inst laws s m rel r src dst hs hd df sb
  · obtain ⟨r', b, s', hc, run, up⟩ := send4_df_refines bytes inst laws s m rel r src dst hs hd df
    exact ⟨r', b, s', hc, run, up.within _⟩

/-- Inside the stream's room for an Identification, `send4_within` as the
spec's `UpperStep`: when `send` does not take the request, the spec admits
no step. -/
theorem send4_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' := by
  obtain ⟨r', b, s', hc, run, cfg, handles, out⟩ :=
    send4_within bytes inst laws s m rel r src dst hs hd
  refine ⟨r', b, s', hc, run, cfg, handles, ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨out.1, out.2 room⟩
  · simpa using out

end SendWithin

end IpRust

#print axioms IpRust.send4_fragments_within
#print axioms IpRust.send4_whole_past_end
#print axioms IpRust.send4_within
#print axioms IpRust.send4_refines
