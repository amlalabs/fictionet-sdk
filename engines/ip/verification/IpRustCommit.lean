import IpRustTransmit
import IpRustIds
import IpRustFail
import IpSend4Cost

/-! # The commit of a send, for both families

`transmit` and the fragment senders (`src/send.rs`, `src/send6.rs`) check
the room for a send with `room_for` and then commit it with `add_route`,
`take_id`, `keep_sent`, the transmit queue's push and `account`. This file
states each of those once, for either family:

* `room_for_spec`: under `Rel`, `room_for` decides the storage budget after
  the release and the charge, the transmit queue's rows for the frames, the
  identification history's rows when an Identification is taken and the
  route cache's rows when a route is added: the conjuncts of
  `IpSpec.Machine.Fits` a send changes.
* `add_route_spec`, `take_id_spec`, `keep_sent_spec`, `account_spec`: what
  each commit step leaves.
* `taken_key_spec`, `key_charge_spec`, `route_charge_spec`: the
  Identification a head takes (`IpSpec.remember`) and the charges of the
  rows a send adds.
* `sent_rel`: the engine after the commit of one frame is related to the
  spec state with that frame queued, the history recorded, the route cache
  and identification history as given. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Commit

variable {B : Type} (bytes : B → List U8)

theorem usize_lt_u64 (x : Usize) : x.val < 2 ^ 64 := by
  have := x.hBounds
  rcases System.Platform.numBits_eq with e | e <;>
    simp only [UScalarTy.numBits, e] at this <;> omega

theorem cast_u64_usize (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using usize_lt_u64 x)

/-! ## The rows and charges a send adds -/

/-- The Identification a head takes: its tuple and Identification for a
non-atomic IPv4 datagram, none for an atomic one or IPv6. -/
theorem taken_key_spec (h : send.Head) :
    send.taken_key h = ok (match h.source, h.destination with
      | .V4 s, .V4 d => if h.dont_fragment then none else some (.V4 s d h.protocol h.id)
      | _, _ => none) := by
  unfold send.taken_key
  rcases h.source with s | s <;> rcases h.destination with d | d <;> simp
  split <;> rfl

theorem key_charge_spec (k : Option engine.Key) :
    ∃ c, send.key_charge k = ok c ∧
      c.val = (k.map (fun k => 1 + (key k).storage)).getD 0 := by
  rcases k with _ | k
  · exact ⟨0#u64, rfl, rfl⟩
  · rcases k with ⟨s, d, p, i⟩ | ⟨s, d, i⟩
    · obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 8#u64) (by scalar_tac))
      refine ⟨c, by simp [send.key_charge, engine.Key.storage, hc], ?_⟩
      rw [hcv]; simp [key, IpSpec.Key.storage, length_a4]
    · obtain ⟨c, hc, hcv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 32#u64) (by scalar_tac))
      refine ⟨c, by simp [send.key_charge, engine.Key.storage, hc], ?_⟩
      rw [hcv]; simp [key, IpSpec.Key.storage, length_a16]

theorem route_charge_spec (r : Option engine.Route) :
    ∃ c, send.route_charge r = ok c ∧
      c.val = (r.map (fun r => 1 + ((route r).destination.length +
        (route r).gateway.length))).getD 0 := by
  rcases r with _ | r
  · exact ⟨0#u64, rfl, rfl⟩
  · obtain ⟨o1, h1, v1⟩ := octets_addr r.destination
    obtain ⟨o2, h2, v2⟩ := octets_addr r.gateway
    have l1 := length_addr r.destination
    have l2 := length_addr r.gateway
    obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := o1)
      (by rw [v1]; split at l1 <;> scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.add_spec (x := a) (y := o2)
      (by rw [hav, v1, v2]; split at l1 <;> split at l2 <;> scalar_tac))
    refine ⟨b, by simp [send.route_charge, h1, h2, ha, hb], ?_⟩
    simp only [Option.map_some, Option.getD_some, route]
    rw [hbv, hav, v1, v2]; simp; omega

/-! ## The room check -/

/-- `recent_full`: the identification history holds `min H 65536` rows
(the spec's `recentRows`). -/
theorem recent_full_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List engine.Recent) (h : DequeProofs.Holds s.recent xs) :
    send.Ip.recent_full inst s = ok (decide (min H.val 65536 ≤ xs.length)) := by
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.recent xs h
  unfold send.Ip.recent_full
  simp only [hn, bind_ok, ok.injEq]
  have e1 : (n ≥ H) ↔ H.val ≤ n.val := UScalar.le_equiv _ _
  have e2 : (n ≥ 65536#usize) ↔ 65536 ≤ n.val := (UScalar.le_equiv (65536#usize) n).trans (by simp)
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [e1, e2, hnv]
  omega

/-- Under `Rel`, `room_for` decides the conjuncts of `Machine.Fits` a send
of `frames` frames changes: the storage after `released` goes and `charge`
comes, the transmit queue, the identification history when the send takes
an Identification and the route cache when it adds a route. -/
theorem room_for_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (charge released frames : U64) (takes adds : Bool) (le : released.val ≤ s.storage.val) :
    send.Ip.room_for inst s charge released frames takes adds =
      ok (decide (s.storage.val - released.val + charge.val ≤ s.config.state_budget.val ∧
        m.transmitted.length + frames.val ≤ Q.val ∧
        (takes = true → m.recent.length < min H.val 65536) ∧
        (adds = true → m.routes.length < H.val))) := by
  obtain ⟨txs, htx, hmtx, -⟩ := rel.transmitted
  obtain ⟨rxs, ⟨hrx, -⟩, hmr, -, -⟩ := rel.recent
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec s.transmitted txs htx
  have nQ : n.val ≤ Q.val := by rw [hnv]; exact htx.2.1
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) nQ)
  have dv : (UScalar.cast .U64 d).val = Q.val - txs.length := by
    rw [cast_u64_usize, hdv.1, hnv]
  have lt : m.transmitted.length = txs.length := by rw [hmtx, List.length_map]
  have lr : m.recent.length = rxs.length := by rw [hmr, List.length_map]
  have lro : m.routes.length = s.routes.len.val := by rw [hmxs, List.length_map, hxs.1]
  have isFull : s.routes.is_full = ok (decide (s.routes.len ≥ H)) := rfl
  have fullv : (s.routes.len ≥ H) ↔ H.val ≤ s.routes.len.val := UScalar.le_equiv _ _
  have gt : (frames > UScalar.cast .U64 d) ↔ Q.val - txs.length < frames.val := by
    rw [gt_iff_lt, UScalar.lt_equiv, dv]
  unfold send.Ip.room_for
  rw [fits_after_spec inst s charge released le rel.room]
  simp only [hn, bind_ok, hd, lift, recent_full_spec inst s rxs hrx, isFull]
  by_cases fit : s.storage.val - released.val + charge.val ≤ s.config.state_budget.val
  · simp only [fit, true_and]
    by_cases q : Q.val - txs.length < frames.val
    · have : ¬ m.transmitted.length + frames.val ≤ Q.val := by rw [lt]; omega
      simp [gt.mpr q, this]
    · have q' : m.transmitted.length + frames.val ≤ Q.val := by rw [lt]; omega
      have ng : ¬ frames > UScalar.cast .U64 d := fun g => q (gt.mp g)
      simp only [ng, ↓reduceIte, q', true_and]
      cases takes <;> cases adds <;> simp [lr, lro, fullv]
      all_goals (split <;> simp <;> try omega)
      all_goals simp only [show rxs.length < H.val by omega, show rxs.length < 65536 by omega,
        decide_true, Bool.true_and]
  · simp [fit]

/-! ## The commit steps -/

theorem add_route_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List engine.Route) (h : RowsHolds s.routes xs)
    (r : Option engine.Route) (room : r.isSome = true → xs.length < H.val) :
    ∃ rts, send.Ip.add_route inst s r = ok { s with routes := rts } ∧
      RowsHolds rts (xs ++ r.toList) := by
  rcases r with _ | r
  · exact ⟨s.routes, rfl, by simpa using h⟩
  · obtain ⟨r1, hr1, h1⟩ := rows_push_spec h (room rfl) r
    exact ⟨r1, by simp [send.Ip.add_route, hr1], by simpa using h1⟩

/-- `take_id`: an Identification taken is the last row of the history,
taken now, and stamped in `id_stamps`; the stream moves on by the draws it
took; none taken changes nothing. -/
theorem take_id_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (xs : List engine.Recent) (h : DequeProofs.Holds s.recent xs)
    (hc : IdsStamped s.id_stamps xs)
    (k : Option engine.Key) (draws : U32)
    (room : k.isSome = true → xs.length < H.val)
    (inv : EntropyProofs.Inv EntropySpec.Generator.chacha20 () s.ids)
    (stream : k.isSome = true →
      (EntropyProofs.view s.ids).pos + 4 * draws.val ≤ EntropySpec.keystreamLength) :
    ∃ rc u ids, send.Ip.take_id inst s k draws = ok { s with recent := rc, id_stamps := u, ids := ids } ∧
      (DequeProofs.Holds rc (xs ++ (k.map (fun k => ({ key := k, «at» := s.now } : engine.Recent))).toList) ∧
        IdsStamped u (xs ++ (k.map (fun k => ({ key := k, «at» := s.now } : engine.Recent))).toList)) ∧
      EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids ∧
      EntropyProofs.view ids =
        (if k.isSome then (EntropyProofs.view s.ids).skip (4 * draws.val) else EntropyProofs.view s.ids) := by
  rcases k with _ | k
  · exact ⟨s.recent, s.id_stamps, s.ids, rfl, ⟨by simpa using h, by simpa using hc⟩, inv, rfl⟩
  · obtain ⟨r, d, hd, cases⟩ := DequeProofs.push_back_spec s.recent xs h
      ({ key := k, «at» := s.now } : engine.Recent)
    rcases cases with ⟨_, rfl, hh⟩ | ⟨ge, -, -⟩
    swap; · have := room rfl; omega
    obtain ⟨u, hu, hcu⟩ := stamp_id_spec inst { s with recent := d } xs
      ({ key := k, «at» := s.now } : engine.Recent) (by have := room rfl; omega) hc
    obtain ⟨ids', hs, hi, hv⟩ := skip_ids_spec inst { s with recent := d, id_stamps := u } draws inv
      (stream rfl)
    refine ⟨d, u, ids', ?_, ⟨by simpa using hh, by simpa using hcu⟩, hi, by simpa using hv⟩
    simp only [send.Ip.take_id, hd, bind_ok, core.result.Result.is_ok]
    simp [hu, hs]

theorem keep_sent_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (ys : List (engine.Sent B)) (h : DequeProofs.Holds s.sent ys)
    (f : engine.Frame B) (hin : FrameIn bytes f) (ipv6 : Bool) :
    ∃ snt p, send.Ip.keep_sent inst s f ipv6 = ok { s with sent := snt } ∧
      DequeProofs.Holds snt ((ys ++ [p]).drop (ys.length + 1 - H.val)) ∧
      SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = ipv6 ∧
      sentBytes bytes p = (frameBytes bytes f).take (IpSpec.quoteRoom ipv6) := by
  obtain ⟨p, hp, pin, pat, pv6, pbytes⟩ := sent_prefix_spec bytes inst laws f hin ipv6 s.now
  obtain ⟨r0, d', hpush, hholds, -⟩ := push_over_spec s.sent ys h p
  exact ⟨d', p, by simp [send.Ip.keep_sent, hp, hpush], hholds, pin, pat, pv6, pbytes⟩

theorem account_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (released charge : U64) (le : released.val ≤ s.storage.val)
    (fits : s.storage.val - released.val + charge.val ≤ s.config.state_budget.val) :
    ∃ v : U64, send.Ip.account inst s released charge = ok { s with storage := v } ∧
      v.val = s.storage.val - released.val + charge.val := by
  obtain ⟨w, hw, hwv⟩ := release_storage_spec inst s released le
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.add_spec (x := w) (y := charge)
    (by have hb := s.config.state_budget.hBounds; rw [hwv]; clear * - fits hb; scalar_tac))
  exact ⟨v, by simp [send.Ip.account, hw, hv], by rw [hvv, hwv]⟩

/-! ## The state after one frame is committed -/
/-- The spec state after a send of one frame `fr`: the frame queued, the
history recorded (`Machine.record`), the identification history `R` and
the route cache `rs`. `Machine.sent4` is the IPv4 case. -/
def sentOne (cfg : IpSpec.Config) (m : IpSpec.Machine) (ipv6 : Bool) (fr : IpSpec.Frame)
    (R : List (IpSpec.Key × Nat)) (rs : List IpSpec.Route) : IpSpec.Machine :=
  { m with transmitted := m.transmitted ++ [fr], recent := R, routes := rs,
           sent := m.record cfg ipv6 [fr.bytes] }

theorem sent4_sentOne (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (P hop : List UInt8) (rs : List IpSpec.Route) :
    m.sent4 cfg req P hop rs = sentOne cfg m false ⟨hop, P⟩ (IpSpec.remember cfg m req P) rs :=
  rfl


/-- The engine after a send of one frame is related to the spec state with
the frame queued, the history recorded and the identification history and
route cache as given: those four, the stream and the storage are as stated,
every other field is as it was. -/
theorem sent_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (ipv6 : Bool) (fr : IpSpec.Frame) (R : List (IpSpec.Key × Nat))
    (rs : List IpSpec.Route) (rts : types.Rows engine.Route H)
    (rc : fictionet_core.deque.Deque engine.Recent H) (u : engine.IdStamps H)
    (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (oneRoute : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (routeFamily : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4)
    (hrec : ∃ xs, (DequeProofs.Holds rc xs ∧ IdsStamped u xs) ∧ R = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
      xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val)
    (hids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids ∧
      (EntropyProofs.view ids).seed = EntropyProofs.seedOf s.config.id_seed)
    (hsent : ∃ ys, DequeProofs.Holds snt ys ∧
      m.record (conf s.config Q S F H) ipv6 [fr.bytes] =
        ys.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ys.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ ys, SentIn bytes p) ∧
      ∀ p ∈ ys, p.at.val ≤ s.now.val)
    (ht : ∃ xs, QueueProofs.Holds tx xs ∧ m.transmitted ++ [fr] = xs.map (frame bytes) ∧
      ∀ f ∈ xs, FrameIn bytes f)
    (hv : (sentOne (conf s.config Q S F H) m ipv6 fr R rs).storage = v.val)
    (fit : (sentOne (conf s.config Q S F H) m ipv6 fr R rs).Fits (conf s.config Q S F H)) :
    Rel bytes
      { s with routes := rts, recent := rc, id_stamps := u, ids := ids, sent := snt, transmitted := tx,
               storage := v }
      (sentOne (conf s.config Q S F H) m ipv6 fr R rs) :=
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

/-- The identification history after `take_id`, as the spec's rows: the
old rows, then the row the send takes, which expires one MDL from now and
is the newest. -/
theorem taken_rows {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (xs : List engine.Recent) (hx : DequeProofs.Holds s.recent xs)
    (k : Option engine.Key) :
    (m.recent ++ (k.map (fun k => (key k, m.now + (conf s.config Q S F H).mdl))).toList =
      (xs ++ (k.map (fun k => ({ key := k, «at» := s.now } : engine.Recent))).toList).map
        (recentRow (conf s.config Q S F H).mdl)) ∧
    (xs ++ (k.map (fun k => ({ key := k, «at» := s.now } : engine.Recent))).toList).Pairwise
      (fun a b => a.at.val ≤ b.at.val) ∧
    ∀ e ∈ xs ++ (k.map (fun k => ({ key := k, «at» := s.now } : engine.Recent))).toList,
      e.at.val ≤ s.now.val := by
  obtain ⟨ys, ⟨hy, -⟩, hm, ordered, before⟩ := rel.recent
  have same := DequeProofs.holds_unique s.recent xs ys hx hy
  subst same
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, List.map_append, rel.now]
    rcases k with _ | k <;> simp [recentRow]
  · rw [List.pairwise_append]
    refine ⟨ordered, by rcases k with _ | k <;> simp, ?_⟩
    intro a ha b hb
    rcases k with _ | k
    · simp at hb
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hb
      rw [hb]; exact before a ha
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact before e he
    · rcases k with _ | k
      · simp at he
      · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at he
        rw [he]

end Commit

end IpRust

#print axioms IpRust.taken_key_spec
#print axioms IpRust.key_charge_spec
#print axioms IpRust.route_charge_spec
#print axioms IpRust.recent_full_spec
#print axioms IpRust.room_for_spec
#print axioms IpRust.add_route_spec
#print axioms IpRust.take_id_spec
#print axioms IpRust.keep_sent_spec
#print axioms IpRust.account_spec
#print axioms IpRust.sent_rel
#print axioms IpRust.taken_rows
