import IpRustFragmentable6
import IpRustSendFragments4

/-! # An IPv6 send that does not go whole

For a request from an IPv6 source to an IPv6 destination that is not
`Sendable6`, the spec admits two steps: the host's fragments on RFC 8200
4.5's plan (`Transition.sendFragments6`) or the refusal of a request the
host cannot fragment (`Transition.refuse`, `¬ Fragmentable6`).
`admitted_send6_fragments` says so. `sendFragments6_fragmentable` says a
`sendFragments6` step whose fragments fit the transmit queue is only taken
for a `Fragmentable6` request, so a request that is not `Fragmentable6` has
the refusal as its only step: the first fragment holds every header through
the upper-layer header as the receiver walks it (RFC 7112 5), and the walk
over the packet's octets is the walk over the payload's. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpSpec

open FictionetSpec.Ip (byteAt slice)

theorem extSize_ge8 (p : List UInt8) (nh pos : Nat) :
    8 ≤ (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (pos + 1) + 2)
      else 8 * (byteAt p (pos + 1) + 1)) := by
  split
  · omega
  · split <;> omega

/-- `firstHeaderEnd` advances at least eight octets a step, so any fuel past
the octets left over eight gives one answer. -/
theorem firstHeaderEnd_fuel (cfg : Config) (p : List UInt8) (limit : Nat) :
    ∀ (f g nh pos : Nat), (limit - pos) / 8 < f → (limit - pos) / 8 < g →
      firstHeaderEnd cfg p limit f nh pos = firstHeaderEnd cfg p limit g nh pos
  | 0, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, hg => absurd hg (Nat.not_lt_zero _)
  | f + 1, g + 1, nh, pos, hf, hg => by
    simp only [firstHeaderEnd]
    by_cases c1 : pos > limit
    · simp [c1]
    simp only [c1, ↓reduceIte]
    by_cases c2 : nh = 59
    · simp [c2]
    simp only [c2, ↓reduceIte]
    by_cases c3 : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
    · simp only [c3, ↓reduceIte]
      have s8 := extSize_ge8 p nh pos
      generalize (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt p (pos + 1) + 2)
        else 8 * (byteAt p (pos + 1) + 1)) = size at s8 ⊢
      by_cases c4 : pos + 2 > limit ∨ pos + size > limit
      · simp [c4]
      simp only [c4, ↓reduceIte]
      by_cases c5 : nh = 51 ∧ (size < 12 ∨ size % 8 ≠ 0)
      · simp [c5]
      simp only [c5, ↓reduceIte]
      exact firstHeaderEnd_fuel cfg p limit f g _ _ (by omega) (by omega)
    · simp only [c3, ↓reduceIte]

/-- `firstHeaderEnd` reads only the octets from the position to the limit:
two lists that agree there walk alike. -/
theorem firstHeaderEnd_shift (cfg : Config) (p q : List UInt8) (a b L : Nat)
    (hpq : (p.drop a).take L = (q.drop b).take L) :
    ∀ (fuel nh j : Nat), j ≤ L →
      (firstHeaderEnd cfg p (a + L) fuel nh (a + j)).isSome =
        (firstHeaderEnd cfg q (b + L) fuel nh (b + j)).isSome := by
  have octet : ∀ i, i < L → byteAt p (a + i) = byteAt q (b + i) := by
    intro i hi
    have := congrArg (fun l => l[i]?) hpq
    simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop] at this
    simp only [byteAt, this]
  have window : ∀ j, j ≤ L →
      slice p (a + j) (a + L - (a + j)) = slice q (b + j) (b + L - (b + j)) := by
    intro j hj
    have := congrArg (fun l => l.drop j) hpq
    simp only [List.drop_take, List.drop_drop] at this
    simp only [slice, show a + L - (a + j) = L - j by omega,
      show b + L - (b + j) = L - j by omega]
    exact this
  intro fuel
  induction fuel with
  | zero => intro nh j _; rfl
  | succ fuel ih =>
    intro nh j hj
    simp only [firstHeaderEnd]
    have np : ¬ a + j > a + L := by omega
    have nq : ¬ b + j > b + L := by omega
    simp only [np, nq, ↓reduceIte]
    by_cases e59 : nh = 59
    · simp [e59]
    simp only [e59, ↓reduceIte]
    by_cases ext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 44 ∨ nh = 51
    · simp only [ext, ↓reduceIte]
      by_cases short : L < j + 2
      · have c1 : a + j + 2 > a + L := by omega
        have c2 : b + j + 2 > b + L := by omega
        simp [c1, c2]
      have o1 := octet (j + 1) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at o1
      rw [o1]
      generalize (if nh = 44 then 8 else if nh = 51 then 4 * (byteAt q (b + j + 1) + 2)
        else 8 * (byteAt q (b + j + 1) + 1)) = size
      by_cases big : L < j + size
      · have c1 : a + j + size > a + L := by omega
        have c2 : b + j + size > b + L := by omega
        simp [c1, c2]
      have c1 : ¬ (a + j + 2 > a + L ∨ a + j + size > a + L) := by omega
      have c2 : ¬ (b + j + 2 > b + L ∨ b + j + size > b + L) := by omega
      simp only [c1, c2, ↓reduceIte]
      by_cases c5 : nh = 51 ∧ (size < 12 ∨ size % 8 ≠ 0)
      · simp [c5]
      simp only [c5, ↓reduceIte]
      have o0 := octet j (by omega)
      rw [o0, Nat.add_assoc, Nat.add_assoc]
      exact ih _ _ (by omega)
    · simp only [ext, ↓reduceIte]
      rw [window j hj]
      generalize FictionetSpec.Ip.upperHeaderSize (Interface.protocolConfig6 cfg) nh
        (slice q (b + j) (b + L - (b + j))) = u
      by_cases fits : u ≤ L - j
      · have c1 : a + j + u ≤ a + L := by omega
        have c2 : b + j + u ≤ b + L := by omega
        simp [c1, c2]
      · have c1 : ¬ a + j + u ≤ a + L := by omega
        have c2 : ¬ b + j + u ≤ b + L := by omega
        simp [c1, c2]

/-- The first fragment of a `Fragments6` send, at offset zero, carries the
payload's octets after the Per-Fragment headers from their start: every
payload octet lies in some piece (`Reassembles`), and the pieces do not
overlap. -/
theorem fragments6_first_bytes {req : Send} {k : Nat}
    {p : List UInt8} {rest : List (List UInt8)}
    (pair : (p :: rest).Pairwise (fun a b =>
      (piece6 a a.length (40 + k)).finish ≤ (piece6 b b.length (40 + k)).start ∨
      (piece6 b b.length (40 + k)).finish ≤ (piece6 a a.length (40 + k)).start))
    (reass : Reassembles ((p :: rest).map (fun p => piece6 p p.length (40 + k)))
      (req.payload.length - k) (req.payload.drop k))
    (start0 : (piece6 p p.length (40 + k)).start = 0)
    (inside : (piece6 p p.length (40 + k)).finish ≤ req.payload.length - k) :
    (piece6 p p.length (40 + k)).bytes =
      (req.payload.drop k).take (piece6 p p.length (40 + k)).bytes.length := by
  generalize hg : piece6 p p.length (40 + k) = g at pair reass start0 inside
  have gfin : g.finish = g.bytes.length := by simp [Fragment.finish, start0]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < g.bytes.length
  · have lt : i < (req.payload.drop k).length := by simp only [List.length_drop]; omega
    obtain ⟨x, hx⟩ : ∃ x, (req.payload.drop k)[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem lt⟩
    obtain ⟨f', mem, hf'⟩ := reass.2 i x hx
    rw [List.getElem?_take, IpRust.ite_yes hi, hx]
    simp only [List.mem_map, List.mem_cons] at mem
    obtain ⟨q, hq, rfl⟩ := mem
    rcases hq with rfl | hq
    · rw [hg] at hf'
      simpa [Fragment.byteAt, start0] using hf'
    · have disj := (List.pairwise_cons.mp pair).1 q hq
      rw [hg] at disj
      simp only [Fragment.byteAt] at hf'
      split at hf'
      · rename_i le
        obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hf'
        have : i < (piece6 q q.length (40 + k)).finish := by
          simp only [Fragment.finish]; omega
        rcases disj with d | d <;> omega
      · cases hf'
  · rw [List.getElem?_eq_none (by omega), List.getElem?_take]
    simp [hi]

/-- The premises of `Transition.sendFragments6`, with the successor's
fragments fitting the transmit queue, make the request `Fragmentable6`: a
planned send of more than one fragment (a request that fits whole is not
`large`) has a first fragment of the plan's chunk, a positive multiple of
eight that fits after the headers, holding every header through the
upper-layer header (RFC 7112 5) as the receiver reads it, and the plan has
no more fragments than the queue has rows. -/
theorem sendFragments6_fragmentable {cfg : Config} {m : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)}
    (family : req.ipv6 = true)
    (large : emtuS6 cfg m req.source req.destination < 40 + req.payload.length)
    (valid : Sendable6 cfg (m.setPathMtu true req.source req.destination req.tos 65575) req)
    (nd : neighborMessage6 req = false)
    (assured : 1500 < 40 + req.payload.length →
      40 + req.payload.length ≤ req.receiverLimit.getD 1500)
    (fragments : Fragments6 cfg m req id packets) (planned : Planned6 cfg m req packets)
    (rows : m.transmitted.length + packets.length ≤ cfg.transmittedRows) :
    Fragmentable6 cfg m req := by
  obtain ⟨small, jumbo, -, nonempty, -, -, chain, k, f, hk, each, pair, reass⟩ := fragments
  obtain ⟨p, rest, rfl⟩ : ∃ p rest, packets = p :: rest := by
    cases packets with
    | nil => exact absurd rfl nonempty
    | cons p rest => exact ⟨p, rest, rfl⟩
  have pl := planned k f hk
  generalize hE : emtuS6 cfg m req.source req.destination = E at *
  obtain ⟨l1, l2, -, -, -, -, -, -, -, -, fn, -, -, -, gfin, -, -, gpos, gfirst⟩ :=
    each p (List.mem_cons_self ..)
  generalize hg : piece6 p p.length (40 + k) = g at gfin gpos gfirst
  have glen : g.bytes.length = p.length - (48 + k) := by
    rw [← hg]; simp [piece6, slice]; omega
  have head := congrArg List.head? pl
  rw [IpRust.fragmentPlan6_head] at head
  simp only [List.map_cons, List.head?_cons, Option.some.injEq, Prod.mk.injEq, hg] at head
  obtain ⟨st, fin⟩ := head
  have count := congrArg List.length pl
  simp only [List.length_map] at count
  -- More than one fragment.
  have two : (fragmentPlan6 E k (req.payload.length - k)).length ≠ 1 := by
    intro one
    rw [one, IpRust.ite_yes rfl] at fin
    simp only [Fragment.finish, st, Nat.zero_add] at fin
    omega
  rw [IpRust.ite_no two] at fin
  simp only [Fragment.finish, st, Nat.zero_add] at fin
  have chunk8 : 8 ≤ (E - 48 - k) / 8 * 8 := by omega
  have kE : 48 + k < E := by omega
  have kn : k < req.payload.length := by omega
  -- The first fragment's headers, walked on the payload.
  have walk := gfirst st
  unfold headersIncluded at walk
  rw [fn] at walk
  have firstBytes := fragments6_first_bytes pair reass (by rw [hg]; exact st)
    (by rw [hg]; exact gfin)
  rw [hg] at firstBytes
  have hpq : (p.drop (48 + k)).take ((E - 48 - k) / 8 * 8) =
      (req.payload.drop k).take ((E - 48 - k) / 8 * 8) := by
    have gb : g.bytes = p.drop (48 + k) := by
      rw [← hg]
      show (p.drop (40 + k + 8)).take (p.length - (40 + k + 8)) = p.drop (48 + k)
      rw [show 40 + k + 8 = 48 + k by omega]
      exact List.take_of_length_le (by simp)
    rw [← gb, ← fin, List.take_of_length_le (le_refl _)]
    exact firstBytes
  have plen : p.length = 48 + k + (E - 48 - k) / 8 * 8 := by omega
  have fuel1 := firstHeaderEnd_fuel cfg p p.length (p.length + 1)
    (k + (E - 48 - k) / 8 * 8 + 1) (if k = 0 then req.protocol else byteAt req.payload f)
    (40 + k + 8) (by omega) (by omega)
  have shift := firstHeaderEnd_shift cfg p req.payload (48 + k) k ((E - 48 - k) / 8 * 8) hpq
    (k + (E - 48 - k) / 8 * 8 + 1) (if k = 0 then req.protocol else byteAt req.payload f) 0
    (by omega)
  rw [fuel1, plen, show 40 + k + 8 = 48 + k + 0 by omega, shift] at walk
  simp only [Nat.add_zero] at walk
  subst hE
  refine ⟨family, by omega, valid, nd, assured, jumbo, small, chain, k, f, hk, kE, kn, chunk8,
    ?_, ?_⟩
  · rw [IpRust.fragmentPlan6_head]
    simp only [Option.map_some, Option.getD_some, IpRust.ite_no two]
    exact walk
  · simp only [List.length_cons] at count rows
    omega

/-- Every admitted step of an IPv6 send that is not `Sendable6`: the host's
fragments on its plan through a next hop (`Transition.sendFragments6`), or
the refusal of a request it cannot fragment (`Transition.refuse`). -/
theorem admitted_send6_fragments {cfg : Config} {m m' : Machine} {req : Send}
    (v6 : req.ipv6 = true) (whole : ¬ Sendable6 cfg m req)
    (h : Admitted cfg m (.send req) m') :
    (emtuS6 cfg m req.source req.destination < 40 + req.payload.length ∧
        Sendable6 cfg (m.setPathMtu true req.source req.destination req.tos 65575) req ∧
        neighborMessage6 req = false ∧
        (1500 < 40 + req.payload.length →
          40 + req.payload.length ≤ req.receiverLimit.getD 1500) ∧
        ∃ id packets hop rs, Fragments6 cfg m req id packets ∧ Planned6 cfg m req packets ∧
          NextHop cfg m true req.source req.destination req.tos hop rs ∧
          m' = { m with
            transmitted := m.transmitted ++ packets.map (fun p => ⟨hop, p⟩), routes := rs
            recent := m.recent ++
              [(Key.v6 req.source req.destination id, m.now + max cfg.mdl 60000)]
            sent := m.record cfg true packets } ∧ m'.Fits cfg) ∨
      (¬ Fragmentable6 cfg m req ∧ m' = m.emit (.refused req) ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | send4 _ _ _ _ ok => exact absurd ok.1 (by rw [v6]; simp)
    | send6 _ _ _ _ ok6 => exact absurd ok6 whole
    | sendFragments4 _ _ _ _ _ family => exact absurd family (by rw [v6]; simp)
    | sendFragments6 _ id packets hop rs _ large valid nd assured fragments planned route =>
      exact .inl ⟨large, valid, nd, assured, id, packets, hop, rs, fragments, planned, route,
        rfl, room⟩
    | refuse _ _ _ notF => exact .inr ⟨notF, rfl, room⟩
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section SendFragments6
variable {B : Type} (bytes : B → List U8)

/-- The state after `Transition.sendFragments6` with Identification `id`,
fragments `packets`, next hop `hop` and route cache `routes`. -/
def sentFragments6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send) (id : Nat)
    (packets : List (List UInt8)) (hop : List UInt8) (routes : List IpSpec.Route) :
    IpSpec.Machine :=
  { m with
    transmitted := m.transmitted ++ packets.map (fun p => ⟨hop, p⟩), routes := routes
    recent := m.recent ++ [(IpSpec.Key.v6 req.source req.destination id, m.now + max cfg.mdl 60000)]
    sent := m.record cfg true packets }

/-- The contract of `send6.Ip.transmit_fragments6` for a send (no ICMP
header, nothing freed) of a request the host can fragment
(`Fragmentable6`), under the stream's room for an Identification's draws
(RFC 7739 5). Taken: fragments `Fragments6` admits (RFC 8200 4.5, the same
Flow Label in each, RFC 6437 2), cut as RFC 8200 4.5's plan cuts them
(`Planned6`), went to the engine's next hop, and the spec's
`sendFragments6` successor fits and is related to the new engine. Busy: the
engine is unchanged and no successor of any Identification, planned
fragments and next hop fits. -/
def TransmitFragments6 : Prop :=
  ∀ {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) {draft : Draft → List U8},
    BufferLaws bytes inst draft →
  ∀ (s : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
  ∀ (h : send.Head) (body : types.Held B), HeldIn bytes body →
  ∀ (src dst : U128), h.source = .V6 src → h.destination = .V6 dst → h.ext6 = .None →
  ∀ (req : IpSpec.Send), req.source = a16 src → req.destination = a16 dst →
    req.tos = h.tos.val → req.protocol = h.protocol.val →
    req.hopLimit.getD m.hopLimit = h.hop_limit.val → req.payload = held bytes body →
    IpSpec.Fragmentable6 (conf s.config Q S F H) m req →
    (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength →
  ∃ r s', send6.Ip.transmit_fragments6 inst s h body none 0#u64 = ok (r, s') ∧
    s'.config = s.config ∧ HandlesStep s s' ∧
    if r = true then
      ∃ id packets hop routes, IpSpec.Fragments6 (conf s.config Q S F H) m req id packets ∧
        IpSpec.Planned6 (conf s.config Q S F H) m req packets ∧
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop routes ∧
        (sentFragments6 (conf s.config Q S F H) m req id packets hop routes).Fits
          (conf s.config Q S F H) ∧
        Rel bytes s' (sentFragments6 (conf s.config Q S F H) m req id packets hop routes)
    else s' = s ∧ ∀ id packets hop routes,
      IpSpec.Fragments6 (conf s.config Q S F H) m req id packets →
      IpSpec.Planned6 (conf s.config Q S F H) m req packets →
      IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
        hop routes →
      ¬ (sentFragments6 (conf s.config Q S F H) m req id packets hop routes).Fits
        (conf s.config Q S F H)

end SendFragments6

end IpRust

#print axioms IpSpec.firstHeaderEnd_fuel
#print axioms IpSpec.firstHeaderEnd_shift
#print axioms IpSpec.fragments6_first_bytes
#print axioms IpSpec.sendFragments6_fragmentable
#print axioms IpSpec.admitted_send6_fragments
