import IpRustSend4Whole
import IpRustDeliver

/-! # An IPv4 send in fragments, and every IPv4 send

`TransmitFragments4` is the contract of `send.Ip.transmit_fragments` on RFC
791 3.2's one plan (`IpSpec.fragmentPlan4`), for any eight octets `icmp`
leading the data and any storage `freed` in the same step: the engine `s0`
it runs on is a related engine `s` with another ICMP queue and `freed` more
storage (what `emit_icmp` hands it before it pops the message the fragments
replace). It says:

* `Sent`: fragments `Fragments4` admits, cut as the plan cuts them, went to
  the engine's next hop, the spec's `sentFragments4` successor fits and is
  related to the new engine (with `s`'s ICMP queue), and the Identification
  is the engine spec's choice from the stream (RFC 6864 4.3, RFC 7739 5);
* `Busy`: the engine is unchanged, the request is `Plannable4`, and no
  successor of any Identification, fragments of the plan and next hop fits;
* `Unplanned`: the engine is unchanged and the request is not `Plannable4`
  or has no next hop.

`send4_fragments_refines_of`: given the contract, `send` on an IPv4 request
with Don't Fragment clear that is not `Sendable4` is the spec's `UpperStep`.
`send4_refines_of`: with the two arms already proved (`send4_df_refines`,
`send4_whole_refines`), every IPv4 send. Both take the stream's room for
the eight draws of an Identification, as `send4_whole_refines` does. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

/-- Every admitted step of an IPv4 send with Don't Fragment clear that is
not `Sendable4`: the host's fragments on its plan through a next hop
(`Transition.sendFragments4`), or the refusal of a request it cannot
fragment (`Transition.refuse`). -/
theorem admitted_send4_fragments {cfg : Config} {m m' : Machine} {req : Send}
    (v4 : req.ipv6 = false) (whole : ¬ Sendable4 cfg m req)
    (h : Admitted cfg m (.send req) m') :
    (Sendable4 cfg (m.setPathMtu false req.source req.destination req.tos 65535) req ∧
        ∃ id packets hop rs, Fragments4 cfg m req id packets ∧
        packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start,
          (piece4 p).finish)) = fragmentPlan4 cfg m req req.payload.length ∧
        NextHop cfg m false req.source req.destination req.tos hop rs ∧
        m' = m.sentFragments4 cfg req id packets hop rs ∧ m'.Fits cfg) ∨
      (¬ Fragmentable4 cfg m req ∧ m' = m.emit (.refused req) ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | send4 _ _ _ _ ok => exact absurd ok whole
    | send6 _ _ _ _ ok6 => exact absurd ok6.1 (by rw [v4]; simp)
    | sendFragments4 _ id packets hop rs _ _ valid fragments planned route =>
      exact .inl ⟨valid, id, packets, hop, rs, fragments, planned, route, rfl, room⟩
    | sendFragments6 _ _ _ _ _ family => exact absurd family (by rw [v4]; simp)
    | refuse _ _ notF => exact .inr ⟨notF, rfl, room⟩
  | congested lower => exact lower.elim

/-- The options `optionList` frames are at most the area they come from. -/
theorem optionList_flatten_le : ∀ (fuel : Nat) (area : List UInt8),
    (optionList fuel area).flatten.length ≤ area.length
  | _, [] => by simp [optionList]
  | 0, _ :: _ => by simp [optionList]
  | fuel + 1, kind :: rest => by
    unfold optionList
    split
    · simp
    · split
      · have := optionList_flatten_le fuel rest; simp only [List.length_cons]; omega
      · split
        · simp
        · rename_i length data
          have := optionList_flatten_le fuel (data.drop (length.toNat - 2))
          simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_take,
            List.length_drop] at this ⊢
          omega

theorem flatten_filter_le {α : Type} (p : List α → Bool) :
    ∀ xs : List (List α), (xs.filter p).flatten.length ≤ xs.flatten.length
  | [] => by simp
  | x :: xs => by
    have := flatten_filter_le p xs
    rw [List.filter_cons]
    split <;> simp only [List.flatten_cons, List.length_append] <;> omega

/-- A later fragment's header is no longer than the first's: its options
are some of the first's, padded. -/
theorem later_header_le (s : Machine) (req : Send)
    (padded : (originOptions4 s req).length % 4 = 0) :
    4 * (((copiedOptions4 s req).length + 3) / 4) ≤ (originOptions4 s req).length := by
  have h1 : (copiedOptions4 s req).length ≤
      (optionList 40 (originOptions4 s req)).flatten.length := by
    unfold copiedOptions4; exact flatten_filter_le _ _
  have h2 := optionList_flatten_le 40 (originOptions4 s req)
  omega

/-- The successor of a `sendFragments4` step that fits, for a request that
does not go whole (`Sendable4` fails), is planned: the host's plan has at
least eight octets after each header and no more fragments than the
transmit queue has rows. A plan of one fragment would be the whole
datagram, which is `Sendable4`; a plan of more has a first fragment of at
least eight octets, and a later header is no longer than the first. -/
theorem sendFragments4_plannable {cfg : Config} {m : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} {hop : List UInt8} {rs : List Route}
    (whole : ¬ Sendable4 cfg m req)
    (valid : Sendable4 cfg (m.setPathMtu false req.source req.destination req.tos 65535) req)
    (fragments : Fragments4 cfg m req id packets)
    (planned : packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start,
      (piece4 p).finish)) = fragmentPlan4 cfg m req req.payload.length)
    (fits : (m.sentFragments4 cfg req id packets hop rs).Fits cfg) :
    Plannable4 cfg m req := by
  have count : (fragmentPlan4 cfg m req req.payload.length).length ≤ cfg.transmittedRows := by
    have := fits.2.2.1
    simp only [Machine.sentFragments4, List.length_append, List.length_map] at this
    rw [← planned, List.length_map]; omega
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, sopts, g14, g15, size, g17, g18⟩ :=
    valid
  have opts : (originOptions4 m req).length = 4 * ((req.options.length + 3) / 4) := sopts.1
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
  · rw [plan4_one one] at planned
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at planned
    have fin := planned.1.2.2
    have st := planned.1.2.1
    simp only [Fragment.finish] at fin
    refine absurd ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, sopts, g14, g15, ?_, g17,
      (IpRust.routable_routes rfl _ _ _ _).mp g18⟩ whole
    rw [hE]
    have := le_trans size (Nat.min_le_right _ _)
    exact Nat.le_min.mpr ⟨by omega, this⟩
  · unfold plan4 at planned
    simp only [one, ↓reduceIte, List.map_cons, List.cons.injEq, Prod.mk.injEq] at planned
    have fin := planned.1.2.2
    have st := planned.1.2.1
    simp only [Fragment.finish] at fin
    have first8 : 8 ≤ (E - (20 + f)) / 8 * 8 := by omega
    refine ⟨first8, ?_, unfoldPlan ▸ count⟩
    have : E - (20 + f) ≤ E - (20 + l) := by omega
    have : (E - (20 + f)) / 8 ≤ (E - (20 + l)) / 8 := Nat.div_le_div_right this
    omega

end IpSpec

namespace IpRust

section SendFragments4
variable {B : Type} (bytes : B → List U8)

/-- The contract of `transmit_fragments` on the named plan, for any ICMP
header and any storage freed in the same step (module docstring). -/
def TransmitFragments4 : Prop :=
  ∀ {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) {draft : Draft → List U8},
    BufferLaws bytes inst draft →
  ∀ (s s0 : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
  ∀ (freed : U64), s0 = { s with icmp := s0.icmp, storage := s0.storage } →
    s0.storage.val = s.storage.val + freed.val →
  ∀ (h : send.Head) (body : types.Held B), HeldIn bytes body →
  ∀ (icmp : Option (Array U8 8#usize)) (src dst : U32),
    h.source = .V4 src → h.destination = .V4 dst → h.options_len.val ≤ 40 →
  ∀ (req : IpSpec.Send), req.source = a4 src → req.destination = a4 dst →
    req.tos = h.tos.val → req.protocol = h.protocol.val → req.dontFragment = false →
    req.hopLimit.getD m.ttl = h.hop_limit.val →
    req.options = octets (h.options.val.take h.options_len.val) →
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true) →
    req.payload = (icmp.map (fun a => octets a.val)).getD [] ++ held bytes body →
    20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535 →
    (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength →
  ∃ r s', send.Ip.transmit_fragments inst s0 h body icmp freed = ok (r, s') ∧
    s'.config = s.config ∧ s'.icmp = s0.icmp ∧ HandlesStep s0 s' ∧
    match r with
    | .Sent => ∃ id packets hop routes draws,
        IpSpec.Fragments4 (conf s.config Q S F H) m req id packets ∧
        packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (IpSpec.piece4 p).start,
          (IpSpec.piece4 p).finish)) =
          IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length ∧
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop routes ∧
        (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes).Fits
          (conf s.config Q S F H) ∧
        Rel bytes { s' with icmp := s.icmp }
          (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes) ∧
        IpSpec.idChoice .chacha20 (EntropyProofs.view s.ids) (IpSpec.IdTaken m req) =
          some (id, draws) ∧
        EntropyProofs.view s'.ids = (EntropyProofs.view s.ids).skip (4 * draws)
    | .Busy => s' = s0 ∧ IpSpec.Plannable4 (conf s.config Q S F H) m req ∧
        ∀ id packets hop routes, IpSpec.Fragments4 (conf s.config Q S F H) m req id packets →
          packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (IpSpec.piece4 p).start,
            (IpSpec.piece4 p).finish)) =
            IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length →
          IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
            hop routes →
          ¬ (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes).Fits
            (conf s.config Q S F H)
    | .Unplanned => s' = s0 ∧ (¬ IpSpec.Plannable4 (conf s.config Q S F H) m req ∨
        ¬ IpSpec.Routable (conf s.config Q S F H) m false req.source req.destination req.tos)

/-- A send's request for a `Sendable4` request at any path estimate: its
options are the head's, as `transmit_fragments` reads them. -/
theorem head_options (r : engine.Send B)
    (h : send.Head) (o40 : (send bytes r).options.length ≤ 40)
    (hopts : octets (h.options.val.take h.options_len.val) = (held bytes r.options).take 40) :
    (send bytes r).options = octets (h.options.val.take h.options_len.val) := by
  rw [hopts]
  exact (List.take_of_length_le o40).symm

set_option maxHeartbeats 4000000 in
/-- `send` on any request from an IPv4 source to an IPv4 destination with
Don't Fragment clear that is not `Sendable4`, clipped to its buffers as
`step` does, given the contract of `transmit_fragments`: the spec's
`UpperStep` for `Message.send`, under `Rel` and the stream's room for the
eight draws of an Identification. -/
theorem send4_fragments_refines_of (tf : TransmitFragments4 bytes) {Draft : Type}
    {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (df : r.dont_fragment = false)
    (nsb : ¬ IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r))
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' := by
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
    refine ⟨false, s, hc, by unfold send.Ip.send; rw [hu]; simp only [decide_eq_true big, bind_ok, ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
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
    obtain ⟨emtu, b1, he, hb1, hiff⟩ := sendable4_whole bytes inst laws s m rel r' hin src dst hs' hd'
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
      refine ⟨t, s', hc, ?_, up⟩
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
      obtain ⟨f, s', run, cfg, icmpSame, handles, out⟩ := tf inst laws s s m rel 0#u64 rfl
        (by simp) h pl plIn none src dst (by rw [hsrc, hs']) (by rw [hdst, hd']) hlen
        (send bytes r') rsrc rdst (by rw [htos]; rfl) (by rw [hproto]; rfl) dfs rttl
        (head_options bytes r' h o40 hopts) sender
        (by show _ = [] ++ _; rw [plHeld]; rfl) total room
      have sameIcmp : { s' with icmp := s.icmp } = s' := by rw [← icmpSame]
      rcases f with _ | _ | _
      · -- Sent.
        obtain ⟨id, packets, hop, routes, -, fr, pl', nh, fits, rel', -⟩ := out
        rw [sameIcmp] at rel'
        have go : send.Ip.send inst s r' = ok (true, s') := by
          unfold send.Ip.send; rw [hu]
          simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, df', hh, hpl, run]
        refine ⟨true, s', hc, go, cfg, handles, ?_⟩
        simp only [↓reduceIte]
        exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.sendFragments4 m _ id packets hop
          routes v4 dfs sb2 fr pl' nh) fits, rel'⟩
      · -- Busy: the request is fragmentable, so never refused, and no fragments fit.
        obtain ⟨hss, plannable, none⟩ := out
        have go : send.Ip.send inst s r' = ok (false, s') := by
          unfold send.Ip.send; rw [hu]
          simp [big', hs', hd', he, hb1, b1f, hb2, hb2v, df', hh, hpl, run]
        rw [hss] at go
        refine ⟨false, s, hc, go, rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
        rcases IpSpec.admitted_send4_fragments v4 nsb adm with
          ⟨-, id, packets, hop, rs, fr, pl', nh, rfl, fits⟩ | ⟨notF, -⟩
        · exact none id packets hop rs fr pl' nh fits
        · exact notF ⟨v4, dfs, sb2, plannable⟩
      · -- Unplanned: the request cannot be fragmented, so it is refused.
        obtain ⟨hss, unplanned⟩ := out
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
        exact ⟨t, s', hc, by rw [go]; exact run', up⟩

/-- `send` on any request from an IPv4 source to an IPv4 destination, clipped
to its buffers as `step` does, given the contract of `transmit_fragments`:
the spec's `UpperStep` for `Message.send`, under `Rel` and the stream's room
for the eight draws of an Identification. -/
theorem send4_refines_of (tf : TransmitFragments4 bytes) {Draft : Type}
    {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (src dst : U32) (hs : r.source = .V4 src) (hd : r.destination = .V4 dst)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.send inst s r' = ok (b, s') ∧ UpperStep bytes s m (.send (send bytes r)) b s' := by
  cases df : r.dont_fragment
  · by_cases sb : IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r)
    · obtain ⟨r', b, s', hc, run, up, -⟩ :=
        send4_whole_refines bytes inst laws s m rel r src dst hs hd df sb room
      exact ⟨r', b, s', hc, run, up⟩
    · exact send4_fragments_refines_of bytes tf inst laws s m rel r src dst hs hd df sb room
  · exact send4_df_refines bytes inst laws s m rel r src dst hs hd df

end SendFragments4

end IpRust

#print axioms IpSpec.admitted_send4_fragments
#print axioms IpSpec.sendFragments4_plannable
#print axioms IpRust.send4_fragments_refines_of
#print axioms IpRust.send4_refines_of
