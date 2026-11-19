import IpRustSend4Whole
import IpRustDeliver

/-! # The contract of an IPv4 send in fragments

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

`transmit_fragments4_spec` (`IpRustTransmitFragments4Spec.lean`) discharges
it; `send4_within` (`IpRustSend4Within.lean`) is every IPv4 send over it. -/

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

end SendFragments4

end IpRust

#print axioms IpSpec.admitted_send4_fragments
#print axioms IpSpec.sendFragments4_plannable
