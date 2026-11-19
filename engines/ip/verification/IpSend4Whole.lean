import IpSend4Cost

/-! # A whole IPv4 send that may be fragmented

A request that is `Sendable4` with Don't Fragment clear has two kinds of
admitted step: the whole datagram (`Transition.send4`) and the host's
fragments (`Transition.sendFragments4`). The host's plan (`fragmentPlan4`)
cuts data that fits after the original header into one fragment with that
header, so the fragment transition queues one packet as long as the whole
datagram. `admitted_send4_whole`: every admitted step of such a send is one
of the two, the second with one packet of the whole datagram's length.
`fragment_one_fits`: such a successor fits exactly when the whole
datagram's successor through the same next hop fits. So an engine that
sends the whole datagram and finds no room has no other admitted step. -/

namespace IpSpec

open FictionetSpec.Ip (v4DF v4Identification v4TotalLength v4Ihl)

/-- RFC 791 3.2: data that fits after the first header goes as one
fragment. -/
theorem plan4_one {emtu first later length : Nat} (fits : length ≤ emtu - first) :
    plan4 emtu first later length = [(first, 0, length)] := by
  simp [plan4, fits]

/-- The successor of `sendFragments4` for `packets`, Identification `id`,
next hop `hop` and route cache `rs`. -/
def Machine.sentFragments4 (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) (hop : List UInt8) (rs : List Route) : Machine :=
  { s with
    transmitted := s.transmitted ++ packets.map (fun p => ⟨hop, p⟩), routes := rs
    recent := s.recent ++ [(Key.v4 req.source req.destination req.protocol id, s.now + cfg.mdl)]
    sent := s.record cfg false packets }

/-- One fragment of the host's plan for data that fits after the original
header is as long as the whole datagram. -/
theorem fragment_one_length {cfg : Config} {s : Machine} {req : Send} {id : Nat} {p : List UInt8}
    (frag : Fragments4 cfg s req id [p])
    (header : v4Ihl p * 4 = 20 + (originOptions4 s req).length)
    (whole : (piece4 p).start = 0 ∧ (piece4 p).finish = req.payload.length)
    (opts : (originOptions4 s req).length = 4 * ((req.options.length + 3) / 4)) :
    p.length = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length := by
  obtain ⟨_, _, _, each, _⟩ := frag
  obtain ⟨_, total, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, pos⟩ := each p (by simp)
  have fin := whole.2
  simp only [Fragment.finish, piece4] at fin pos
  have pl : (payload4 p).length = req.payload.length := by
    simp only [piece4] at whole; omega
  simp only [payload4, FictionetSpec.Ip.slice, List.length_take, List.length_drop] at pl pos
  rw [header] at pl pos
  omega

/-- Every admitted step of a `Sendable4` IPv4 send: the whole datagram
through a next hop, or, with Don't Fragment clear, the host's one fragment
of the whole datagram's length through a next hop. -/
theorem admitted_send4_whole {cfg : Config} {m m' : Machine} {req : Send}
    (v4 : req.ipv6 = false) (ok : Sendable4 cfg m req)
    (h : Admitted cfg m (.send req) m') :
    (∃ P hop rs, Emits4 m req P ∧ FreshId m req P ∧
        NextHop cfg m false req.source req.destination req.tos hop rs ∧
        m' = m.sent4 cfg req P hop rs ∧ m'.Fits cfg) ∨
      (req.dontFragment = false ∧ ∃ id p hop rs, Fragments4 cfg m req id [p] ∧
        p.length = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ∧
        NextHop cfg m false req.source req.destination req.tos hop rs ∧
        m' = m.sentFragments4 cfg req id [p] hop rs ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | send4 _ P hop rs _ emits fresh route => exact .inl ⟨P, hop, rs, emits, fresh, route, rfl, room⟩
    | send6 _ _ _ _ ok6 => exact absurd ok6.1 (by rw [v4]; simp)
    | sendFragments4 _ id packets hop rs _ enabled _ fragments planned route =>
      right
      obtain ⟨_, src4, _, _, _, _, _, _, _, _, _, o40, sopts, _, _, size, _⟩ := ok
      have opts : (originOptions4 m req).length = 4 * ((req.options.length + 3) / 4) :=
        sopts.1
      have fits : req.payload.length ≤ emtuS4 cfg m req.source req.destination req.tos -
          (20 + (originOptions4 m req).length) := by
        rw [opts]; have := le_trans size (Nat.min_le_left _ _); omega
      rw [fragmentPlan4, plan4_one fits] at planned
      obtain ⟨p, rfl⟩ : ∃ p, packets = [p] := by
        cases packets with
        | nil => simp at planned
        | cons p rest =>
          cases rest with
          | nil => exact ⟨p, rfl⟩
          | cons _ _ => simp at planned
      simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
        at planned
      exact ⟨enabled, id, p, hop, rs, fragments,
        fragment_one_length fragments planned.1 ⟨planned.2.1, planned.2.2⟩ opts, route, rfl,
        room⟩
    | sendFragments6 _ _ _ _ _ family => exact absurd family (by rw [v4]; simp)
    | refuse _ bad => exact absurd ok bad.1
  | congested lower => exact lower.elim

/-- The host's one fragment of a whole datagram's length, through a next
hop, has a successor that fits exactly when the whole datagram's successor
through that next hop fits, for any datagram `Emits4` admits with Don't
Fragment clear. -/
theorem fragment_one_fits {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {p P hop : List UInt8} {rs : List Route}
    (df : req.dontFragment = false) (emits : Emits4 s req P)
    (len : p.length = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length) :
    (s.sentFragments4 cfg req id [p] hop rs).Fits cfg ↔ (s.sent4 cfg req P hop rs).Fits cfg := by
  have lp : p.length = P.length := by rw [len, emits.1]
  have dP : v4DF P = false := by rw [emits.2.2.2.2.2.1, df]
  obtain ⟨rsame, rlen⟩ := record_one_same cfg s p P lp
  have rem : remember cfg s req P = s.recent ++
      [(Key.v4 req.source req.destination req.protocol (v4Identification P), s.now + cfg.mdl)] := by
    simp [remember, dP]
  have st : (s.sentFragments4 cfg req id [p] hop rs).storage = (s.sent4 cfg req P hop rs).storage := by
    simp only [Machine.storage, Machine.sentFragments4, Machine.sent4, rem, storageList_append_one,
      List.map_cons, List.map_nil, rsame, lp, Key.storage]
  unfold Machine.Fits
  rw [st]
  simp only [Machine.sentFragments4, Machine.sent4, rem, List.length_append, List.length_map,
    List.length_cons, List.length_nil]

end IpSpec

#print axioms IpSpec.plan4_one
#print axioms IpSpec.fragment_one_length
#print axioms IpSpec.admitted_send4_whole
#print axioms IpSpec.fragment_one_fits
