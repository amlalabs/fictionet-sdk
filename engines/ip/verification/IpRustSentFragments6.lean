import IpRustSendFragments6
import IpRustTransmitFragments4Spec

/-! # The state after an IPv6 packet goes in fragments

`sentFragments6` (`IpRustSendFragments6.lean`) is the spec state after
`Transition.sendFragments6` or `emitIcmp6Fragments`: the fragments
queued, the history recorded, the Identification taken for one MDL and
the route cache as the next hop leaves it. This file holds what an
assembly of `transmit_fragments6` reads of it, for a send and for an
ICMPv6 message alike:

* `sentFragments6_storage_sum` and `fragments6_storage`: its storage, as
  the engine's charge counts it (the rows the history drops released).
* `fragments6_length` and `sentFragments6_fits_iff`: every two choices of
  Identification, planned fragments and next hop fit alike, so the
  engine's one room check answers for all of them.
* `sentFragments6_rel`: the engine after the commit is related to it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

set_option linter.unusedSimpArgs false

namespace IpSpec

/-- The storage of `sentFragments6`: the frames, the history, the recent
Identifications and the route cache as they become. -/
theorem sentFragments6_storage_sum (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) (hop : List UInt8) (rs : List Route) :
    (IpRust.sentFragments6 cfg s req id packets hop rs).storage +
        storageList (fun p => p.bytes.length) s.sent +
        storageList (fun r => r.destination.length + r.gateway.length) s.routes =
      s.storage + storageList (fun p => hop.length + p.length) packets +
        storageList (fun p => p.bytes.length) (s.record cfg true packets) +
        (1 + (Key.v6 req.source req.destination id).storage) +
        storageList (fun r => r.destination.length + r.gateway.length) rs := by
  have tx : storageList (fun f => f.nextHop.length + f.bytes.length)
      (packets.map (fun p => (⟨hop, p⟩ : Frame))) =
      storageList (fun p => hop.length + p.length) packets := by
    simp [storageList, Admission.charge, Function.comp_def]
  simp only [Machine.storage, IpRust.sentFragments6, storageList_append, tx, storageList_cons,
    storageList_nil, storageList_append_one]
  omega

/-- A fragment `Fragments6` admits is its headers, the `k` octets of
Per-Fragment headers and its piece. -/
theorem fragments6_length {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (frag : Fragments6 cfg s req id packets) {k f : Nat}
    (split : split6 req = some (k, f)) {p : List UInt8} (mem : p ∈ packets) :
    p.length = 48 + k + ((piece6 p p.length (40 + k)).finish - (piece6 p p.length (40 + k)).start) := by
  obtain ⟨-, -, -, -, -, -, -, k', f', split', each, -⟩ := frag
  rw [split] at split'
  obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using split'
  have long := (each p mem).1
  simp only [Fragment.finish, piece6, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
  omega

/-- Every two choices of an IPv6 packet in fragments on one plan fit alike:
their packets have the plan's lengths, their next hops sixteen octets and
their route caches one length and cost, and an Identification costs the
same whatever its value. -/
theorem sentFragments6_fits_iff {cfg : Config} {s : Machine} {req : Send}
    (d16 : req.destination.length = 16)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg true, g.length = 16)
    {k f : Nat} (split : split6 req = some (k, f))
    {id1 id2 : Nat} {P1 P2 : List (List UInt8)} {h1 h2 : List UInt8} {r1 r2 : List Route}
    (f1 : Fragments6 cfg s req id1 P1) (f2 : Fragments6 cfg s req id2 P2)
    (p1 : Planned6 cfg s req P1) (p2 : Planned6 cfg s req P2)
    (n1 : NextHop cfg s true req.source req.destination req.tos h1 r1)
    (n2 : NextHop cfg s true req.source req.destination req.tos h2 r2) :
    (IpRust.sentFragments6 cfg s req id1 P1 h1 r1).Fits cfg ↔
      (IpRust.sentFragments6 cfg s req id2 P2 h2 r2).Fits cfg := by
  obtain ⟨l1, l2, rows, cost⟩ := IpRust.nextHop6_same d16 fam defaults n1 n2
  have lens : P1.map List.length = P2.map List.length := by
    have e := (p1 k f split).trans (p2 k f split).symm
    have m1 : P1.map List.length = (P1.map (fun p => ((piece6 p p.length (40 + k)).start,
        (piece6 p p.length (40 + k)).finish))).map (fun e => 48 + k + (e.2 - e.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p mem
      exact fragments6_length f1 split mem
    have m2 : P2.map List.length = (P2.map (fun p => ((piece6 p p.length (40 + k)).start,
        (piece6 p p.length (40 + k)).finish))).map (fun e => 48 + k + (e.2 - e.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p mem
      exact fragments6_length f2 split mem
    rw [m1, m2, e]
  have count : P1.length = P2.length := by
    have := congrArg List.length lens; simpa using this
  have txCost : storageList (fun p => h1.length + p.length) P1 =
      storageList (fun p => h2.length + p.length) P2 := by
    rw [l1, l2]
    have : P1.map (fun p => 16 + p.length) = P2.map (fun p => 16 + p.length) := by
      have := congrArg (List.map (fun n => 16 + n)) lens
      simpa [List.map_map, Function.comp_def] using this
    simp only [storageList, Admission.charge]
    have := congrArg (fun l => (l.map (fun x => 1 + x)).sum) this
    simpa [Function.comp_def] using this
  have rowsSame : (P1.map (fun p => (⟨true, p.take (quoteRoom true), s.now + 2 * cfg.mdl⟩ :
      SentPacket))).map (fun x => x.bytes.length) =
      (P2.map (fun p => (⟨true, p.take (quoteRoom true), s.now + 2 * cfg.mdl⟩ :
      SentPacket))).map (fun x => x.bytes.length) := by
    have := congrArg (List.map (fun n => min n (quoteRoom true))) lens
    simpa [List.map_map, Function.comp_def, Nat.min_comm] using this
  obtain ⟨recCost, recLen⟩ : storageList (fun p => p.bytes.length) (s.record cfg true P1) =
        storageList (fun p => p.bytes.length) (s.record cfg true P2) ∧
      (s.record cfg true P1).length = (s.record cfg true P2).length := by
    unfold Machine.record
    by_cases d : cfg.discover6 = true
    · simp only [↓reduceIte, d]
      exact keepNewest_cost_same _ _ _ _ _ rowsSame
    · simp [d]
  have st : (IpRust.sentFragments6 cfg s req id1 P1 h1 r1).storage =
      (IpRust.sentFragments6 cfg s req id2 P2 h2 r2).storage := by
    have a1 := sentFragments6_storage_sum cfg s req id1 P1 h1 r1
    have a2 := sentFragments6_storage_sum cfg s req id2 P2 h2 r2
    simp only [Key.storage] at a1 a2
    omega
  unfold Machine.Fits
  rw [st]
  simp only [IpRust.sentFragments6, List.length_append, List.length_map, List.length_singleton,
    count, recLen, rows]

end IpSpec

namespace IpRust

section Sent6

variable {B : Type} (bytes : B → List U8)

/-- The storage of `sentFragments6` in the engine's terms, with the `old`
rows the history drops counted back: the old storage, each packet's
transmit queue row, the prefixes the history keeps of all but the first
`new` packets (with discovery on), the Identification taken and the route
cache as it becomes. `old` and `new` are what `dropped` computes. -/
theorem fragments6_storage (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (id : Nat) (packets : List (List UInt8)) (hop : List UInt8) (rs : List IpSpec.Route)
    (ys : List (engine.Sent B)) (life : Nat) (hmys : m.sent = ys.map (sentRow bytes life))
    (hy : ys.length ≤ cfg.historyRows) (old new : Nat)
    (hold : old = min (if cfg.discover6 = true then
      ys.length + packets.length - cfg.historyRows else 0) ys.length)
    (hnew : new = (if cfg.discover6 = true then
      ys.length + packets.length - cfg.historyRows else 0) - old) :
    (sentFragments6 cfg m req id packets hop rs).storage +
        ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes =
      m.storage + (packets.map (fun p => 1 + (hop.length + p.length))).sum +
        (if cfg.discover6 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum
          else 0) +
        (1 + (IpSpec.Key.v6 req.source req.destination id).storage) +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) rs := by
  have base := IpSpec.sentFragments6_storage_sum cfg m req id packets hop rs
  have sentSum : IpSpec.storageList (fun p => p.bytes.length) m.sent =
      (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [hmys, storageList_sum, List.map_map]; rfl
  have split : (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum =
      ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have txSum : IpSpec.storageList (fun p => hop.length + p.length) packets =
      (packets.map (fun p => 1 + (hop.length + p.length))).sum := storageList_sum _ _
  have recSum : IpSpec.storageList (fun p => p.bytes.length) (m.record cfg true packets) =
      ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        (if cfg.discover6 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum
          else 0) := by
    unfold IpSpec.Machine.record
    by_cases d : cfg.discover6 = true
    · simp only [↓reduceIte, d] at hold hnew ⊢
      have ly : (m.sent).length = ys.length := by rw [hmys, List.length_map]
      rw [IpSpec.keepNewest_split _ _ _ (by rw [ly]; exact hy)]
      simp only [List.length_map, ly, ← hold, ← hnew]
      rw [storageList_sum, List.map_append, List.sum_append, hmys, ← List.map_drop,
        List.map_map, ← List.map_drop, List.map_map]
      congr 1
      apply congrArg
      apply List.map_congr_left
      intro p _
      simp [sentRow, Nat.min_comm]
    · simp only [Bool.false_eq_true, ↓reduceIte, d] at hold hnew ⊢
      simp only [Nat.min_eq_left (Nat.zero_le _)] at hold
      rw [hold, List.drop_zero, ← sentSum]
      omega
  rw [sentSum, split, txSum, recSum] at base
  omega

/-- The engine after an IPv6 packet goes in fragments is related to the
spec state of `sentFragments6`: the frames queued, the history recorded,
the Identification taken and the route cache as given. -/
theorem sentFragments6_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (req : IpSpec.Send) (id : Nat) (packets : List (List UInt8))
    (hop : List UInt8) (rs : List IpSpec.Route) (rts : types.Rows engine.Route H)
    (rc : fictionet_core.deque.Deque engine.Recent H) (u : engine.IdStamps H)
    (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (oneRoute : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (routeFamily : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4)
    (hrec : ∃ xs, (DequeProofs.Holds rc xs ∧ IdsStamped u xs) ∧
      m.recent ++ [(IpSpec.Key.v6 req.source req.destination id,
        m.now + max (conf s.config Q S F H).mdl 60000)] =
        xs.map (recentRow (conf s.config Q S F H).mdl) ∧
      xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val)
    (hids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids ∧
      (EntropyProofs.view ids).seed = EntropyProofs.seedOf s.config.id_seed)
    (hsent : ∃ ys, DequeProofs.Holds snt ys ∧
      m.record (conf s.config Q S F H) true packets =
        ys.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ys.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ ys, SentIn bytes p) ∧
      ∀ p ∈ ys, p.at.val ≤ s.now.val)
    (ht : ∃ xs, QueueProofs.Holds tx xs ∧
      m.transmitted ++ packets.map (fun p => ⟨hop, p⟩) = xs.map (frame bytes) ∧
      ∀ f ∈ xs, FrameIn bytes f)
    (hv : (sentFragments6 (conf s.config Q S F H) m req id packets hop rs).storage = v.val)
    (fit : (sentFragments6 (conf s.config Q S F H) m req id packets hop rs).Fits
      (conf s.config Q S F H)) :
    Rel bytes
      { s with routes := rts, recent := rc, id_stamps := u, ids := ids, sent := snt, transmitted := tx,
               storage := v }
      (sentFragments6 (conf s.config Q S F H) m req id packets hop rs) :=
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := ht
    icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots
    recent := hrec, sent := hsent, paths := rel.paths, routes := hr
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := hv, fits := fit, distinct := rel.distinct
    oneRoute := oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := routeFamily, oneFailed := rel.oneFailed, freshSlots := rel.freshSlots
    zeroHeaders := rel.zeroHeaders, valid := rel.valid, issued := rel.issued, ids := hids }

/-- The engine's MDL is at least a minute (`Config.mdl_beyond_minute`), so
the Identification row `take_id` adds lives as long as `sentFragments6`'s. -/
theorem mdl_max {Q S F H : Usize} (c : config.Config) :
    max (conf c Q S F H).mdl 60000 = (conf c Q S F H).mdl := by
  simp only [conf]; omega

end Sent6

end IpRust

#print axioms IpSpec.sentFragments6_storage_sum
#print axioms IpSpec.fragments6_length
#print axioms IpSpec.sentFragments6_fits_iff
#print axioms IpRust.fragments6_storage
#print axioms IpRust.sentFragments6_rel
#print axioms IpRust.mdl_max
