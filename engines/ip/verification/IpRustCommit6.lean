import IpRustFrame6
import IpRustFreshId6
import IpRustTransmitFragments4Spec

/-! # `commit_fragments6`: the charge, the frames and the successor

`commit_fragments6` charges and commits a send in fragments with the
helpers `transmit_fragments` uses (`dropped`, `key_charge`,
`route_charge`, `fragment_charge`, `oldest_sent_charges`, `room_for`,
`add_route`, `take_id`, `keep_sent`). Here: its charge loop
(`commit_fragments6_loop0_spec`) and frame loop
(`commit_fragments6_loop1_spec`); the storage of the spec's
`sentFragments6` successor (`sentFragments6_storage_sum`,
`fragments6_storage`); every two choices on one plan fit alike
(`sentFragments6_fits_iff`); and the engine after the commit is related
to that successor (`sentFragments6_rel`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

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

/-- A fragment `Fragments6` admits is as long as its headers and its piece. -/
theorem planned6_length {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (frag : Fragments6 cfg s req id packets) {k f : Nat}
    (split : split6 req = some (k, f)) {p : List UInt8} (mem : p ∈ packets) :
    p.length = 48 + k + ((piece6 p p.length (40 + k)).finish - (piece6 p p.length (40 + k)).start) := by
  obtain ⟨-, -, -, -, -, -, -, k', f', split', each, -⟩ := frag
  rw [split] at split'
  obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using split'
  obtain ⟨long, -⟩ := each p mem
  simp only [Fragment.finish, piece6, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
  omega

/-- Every two choices of a send in fragments on one plan fit alike: their
packets have the plan's lengths, their next hops one length and their
route caches one length and cost, and an Identification costs the same
whatever its value. -/
theorem sentFragments6_fits_iff {cfg : Config} {s : Machine} {req : Send}
    (d16 : req.destination.length = 16)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg true, g.length = 16) {k f : Nat}
    (split : split6 req = some (k, f))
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
      exact planned6_length f1 split mem
    have m2 : P2.map List.length = (P2.map (fun p => ((piece6 p p.length (40 + k)).start,
        (piece6 p p.length (40 + k)).finish))).map (fun e => 48 + k + (e.2 - e.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p mem
      exact planned6_length f2 split mem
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

section Commit6

variable {B : Type} (bytes : B → List U8)

/-- An IPv6 fragment's charge (`fragment_charge`, ipv6 true): its transmit
queue row and, when the history keeps it, its prefix up to 1,232 octets. -/
theorem fragment_charge6_spec (next : types.Address) (wire : U64) (kept : Bool)
    (small : wire.val < 2 ^ 32) :
    ∃ c, send.fragment_charge next wire kept true = ok c ∧
      c.val = 1 + (addr next).length + wire.val +
        (if kept then 1 + min wire.val 1232 else 0) := by
  obtain ⟨a, ha, av⟩ := octets_addr next
  have al : (addr next).length ≤ 16 := by rw [length_addr]; split <;> omega
  obtain ⟨x, hx, xv⟩ := add_ok 1#u64 a (by simp; omega)
  obtain ⟨row, hr, rv⟩ := add_ok x wire (by simp at xv; omega)
  cases kept
  · refine ⟨row, by simp [send.fragment_charge, ha, hx, hr], ?_⟩
    simp only [rv, xv, av]; simp
  · obtain ⟨y, hy, yv⟩ := add_ok row 1#u64 (by simp; simp at xv; omega)
    let w : U64 := if wire < 1232#u64 then wire else 1232#u64
    have wv : w.val = min wire.val 1232 := by
      dsimp only [w]
      split <;> rename_i hc
      · have := (UScalar.lt_equiv _ _).mp hc
        simp at this
        exact (Nat.min_eq_left (by omega)).symm
      · have hc' : ¬ wire.val < 1232 := by
          simpa only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq] using hc
        simp; omega
    obtain ⟨c, hc, cv⟩ := add_ok y w (by simp at xv yv; omega)
    refine ⟨c, ?_, ?_⟩
    · simp only [send.fragment_charge, ha, hx, hr, bind_ok, ↓reduceIte, hy]
      have pick : (if wire < 1232#u64 then ok wire else ok 1232#u64) = ok w := by
        dsimp [w]; split <;> rfl
      rw [pick, bind_ok, hc]
    · simp only [cv, yv, rv, xv, av, wv]; simp; omega

/-- `Plan6::start` and `Plan6::end` of fragment `j` of a plan with chunk
`C`, count `c` and length `L`. -/
theorem plan6_ends_spec (plan : send6.Plan6) (j : U64) (C c L : Nat)
    (pc : plan.chunk.val = C) (pn : plan.count.val = c) (pl : plan.length.val = L)
    (small : j.val * C ≤ 65535) (next : j.val + 1 ≠ c → (j.val + 1) * C ≤ 65535)
    (hjs : j.val < 65536) :
    (∃ a : U64, send6.Plan6.start plan j = ok a ∧ a.val = j.val * C) ∧
    ∃ b : U64, send6.Plan6.«end» plan j = ok b ∧
      b.val = if j.val + 1 = c then L else (j.val + 1) * C := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.mul_spec (x := j) (y := plan.chunk) (by
    rw [pc]; scalar_tac))
  refine ⟨⟨a, ha, by rw [hav, pc]⟩, ?_⟩
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := j) (y := 1#u64) (by
    have := hjs; scalar_tac))
  have iv : i.val = j.val + 1 := by simpa using hiv
  unfold send6.Plan6.«end»
  rw [hi, bind_ok]
  by_cases last : j.val + 1 = c
  · have e : i = plan.count := UScalar.eq_of_val_eq (by rw [iv, pn, last])
    exact ⟨plan.length, by simp [e], by rw [ite_yes last, pl]⟩
  · have ne : ¬ i = plan.count := fun e => last (by rw [← pn, ← e, iv])
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := plan.chunk) (by
      have := next last; rw [iv, pc]; scalar_tac))
    exact ⟨p, by simp [ne, hp], by rw [hpv, iv, pc, ite_no last]⟩

/-- The charge of fragment `j` of a plan: its transmit queue row (the next
hop, the 48 octets of IPv6 and Fragment headers, the `k` octets of
Per-Fragment headers and its data) and, when the history keeps it, its
prefix up to the quote room. -/
def cost6 (next : types.Address) (k C c L : Nat) (history : Bool) (new j : Nat) : Nat :=
  1 + (addr next).length + (48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C)) +
    (if history ∧ new ≤ j then 1 + min (48 + k + ((if j + 1 = c then L else (j + 1) * C) -
      j * C)) 1232 else 0)

/-- The charge loop of `commit_fragments6` from fragment `j`: every
fragment from `j` on adds its charge. -/
theorem commit_fragments6_loop0_spec (next : types.Address) (pre fld len ch cnt : U64)
    (history : Bool) (d : send.Dropped) (k C c L : Nat) (pk : pre.val = k) (pc : ch.val = C)
    (pn : cnt.val = c) (pl : len.val = L) (k65 : k ≤ 65535) (c65 : c ≤ 65535)
    (pieces : ∀ j, j < c → j * C < (if j + 1 = c then L else (j + 1) * C) ∧
      (if j + 1 = c then L else (j + 1) * C) ≤ L) (L65 : L ≤ 65535) :
    ∀ (j : U64) (charge : U64), j.val ≤ c →
      charge.val + ((List.range' j.val (c - j.val)).map
        (cost6 next k C c L history d.new.val)).sum < 2 ^ 64 →
      ∃ charge', send6.Ip.commit_fragments6_loop0 next pre fld len ch cnt history d charge j =
          ok (d, charge') ∧
        charge'.val = charge.val + ((List.range' j.val (c - j.val)).map
          (cost6 next k C c L history d.new.val)).sum := by
  intro j charge hj small
  induction rem : c - j.val using Nat.strong_induction_on generalizing j charge with
  | h rem ih =>
    rw [← rem]
    rw [send6.Ip.commit_fragments6_loop0]
    have cmp : (j < cnt) ↔ j.val < c := by rw [UScalar.lt_equiv, pn]
    by_cases lt : j.val < c
    · have range : List.range' j.val (c - j.val) =
          j.val :: List.range' (j.val + 1) (c - (j.val + 1)) := by
        conv_lhs => rw [show c - j.val = (c - (j.val + 1)) + 1 by omega]
        rw [List.range'_succ]
      rw [range] at small ⊢
      simp only [List.map_cons, List.sum_cons] at small ⊢
      obtain ⟨plt, ple⟩ := pieces j.val lt
      obtain ⟨⟨a, ha, av⟩, ⟨b, hb, bv⟩⟩ := plan6_ends_spec
        { «prefix» := pre, field := fld, length := len, chunk := ch, count := cnt } j C c L
        pc pn pl (by by_cases h : j.val + 1 = c <;> simp only [h, ↓reduceIte] at plt ple <;> omega)
        (fun nl => by rw [ite_no nl] at ple; omega) (by omega)
      obtain ⟨i5, hi5, i5v⟩ := add_ok send6.FRAGMENT_HEADERS pre (by
        rw [fragment_headers_eq, pk]; simp; omega)
      have i5v' : i5.val = 48 + k := by rw [i5v, fragment_headers_eq, pk]; rfl
      obtain ⟨i7, hi7, i7v⟩ := add_ok i5 b (by rw [i5v', bv]; omega)
      obtain ⟨wire, hwire, wirev⟩ := ok_of_spec (U64.sub_spec (x := i7) (y := a) (by
        rw [i7v, i5v', bv, av]; omega))
      have wv : wire.val = 48 + k + ((if j.val + 1 = c then L else (j.val + 1) * C) -
          j.val * C) := by rw [wirev.1, i7v, i5v', bv, av]; omega
      obtain ⟨cost, hcost, cv⟩ := fragment_charge6_spec next wire
        (history && (j >= d.new)) (by rw [wv]; omega)
      have kept : (history && (j >= d.new)) = true ↔ history ∧ d.new.val ≤ j.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]
      have cv' : cost.val = cost6 next k C c L history d.new.val j.val := by
        rw [cv, wv]; unfold cost6
        by_cases kk : history ∧ d.new.val ≤ j.val
        · rw [ite_yes (kept.mpr kk), ite_yes kk]
        · rw [ite_no (fun e => kk (kept.mp e)), ite_no kk]
      obtain ⟨charge1, hcharge, chargev⟩ := add_ok charge cost (by rw [cv']; omega)
      obtain ⟨j1, hj1, j1v⟩ := ok_of_spec (U64.add_spec (x := j) (y := 1#u64) (by scalar_tac))
      have jv : j1.val = j.val + 1 := by simpa using j1v
      obtain ⟨out, hout, outv⟩ := ih (c - j1.val) (by omega) j1 charge1 (by omega)
        (by rw [chargev, cv', jv]; omega) rfl
      refine ⟨out, ?_, ?_⟩
      · simp only [cmp, lt, ↓reduceIte, hi5, ha, hb, hi7, hwire, hcost, hcharge, hj1, bind_ok]
        exact hout
      · rw [outv, chargev, cv', jv]; omega
    · have eq : j.val = c := by omega
      refine ⟨charge, by simp only [cmp, lt, ↓reduceIte], ?_⟩
      simp [eq]

/-- The frame loop of `commit_fragments6` from fragment `j`: each
fragment's frame goes on the transmit queue and, from the first the history
keeps (`history` and at least `new`), its prefix into the sent history, the
oldest going when it is full. Nothing else changes. -/
theorem commit_fragments6_loop1_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (a : types.Address) (body : types.Held B) (icmp : Option (Array U8 8#usize))
    (pre fld len ch cnt : U64) (history : Bool) (new : U64) (a1 a2 : types.Address)
    (i6 i7 i8 : U8) (bf : Bool) (i9 : U16) (i10 : U32) (a3 : Array U8 40#usize) (i11 : Usize)
    (i12 : U32) (frs : Nat → engine.Frame B)
    (hfr : ∀ j : U64, j.val < cnt.val →
      send6.fragment_frame6 inst
        { source := a1, destination := a2, protocol := i6, tos := i7, hop_limit := i8,
          dont_fragment := bf, id := i9, draws := i10, options := a3, options_len := i11,
          ext6 := send.Ext6.Fragment i12 } a icmp body
        { «prefix» := pre, field := fld, length := len, chunk := ch, count := cnt } j =
        ok (frs j.val))
    (fin : ∀ j, j < cnt.val → FrameIn bytes (frs j)) :
    ∀ n (k : U64) (s : engine.Ip B Q S F H) (txs : List (engine.Frame B))
      (ys : List (engine.Sent B)), cnt.val - k.val = n → k.val ≤ cnt.val →
      QueueProofs.Holds s.transmitted txs → txs.length + (cnt.val - k.val) ≤ Q.val →
      DequeProofs.Holds s.sent ys →
      ∃ q D ps, send6.Ip.commit_fragments6_loop1 inst s a body icmp pre fld len ch cnt history new
          a1 a2 i6 i7 i8 bf i9 i10 a3 i11 i12 k = ok { s with transmitted := q, sent := D } ∧
        QueueProofs.Holds q (txs ++ (List.range' k.val (cnt.val - k.val)).map frs) ∧
        DequeProofs.Holds D (IpSpec.keepNewest H.val (ys ++ ps)) ∧
        (∀ p ∈ ps, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = true) ∧
        ps.map (sentBytes bytes) = ((List.range' k.val (cnt.val - k.val)).filter
          (fun j => history && decide (new.val ≤ j))).map
            (fun j => (frameBytes bytes (frs j)).take (IpSpec.quoteRoom true))
  | n, k, s, txs, ys, hn, hk, htx, room, hys => by
    rw [send6.Ip.commit_fragments6_loop1]
    by_cases lt : k < cnt
    · have lt' : k.val < cnt.val := (UScalar.lt_equiv _ _).mp lt
      have hf := hfr k lt'
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64)
        (by have := cnt.hBounds; scalar_tac))
      have k1v : k1.val = k.val + 1 := by simpa using hk1v
      have ge : (k >= new) ↔ new.val ≤ k.val := UScalar.le_equiv _ _
      have range : List.range' k.val (cnt.val - k.val) =
          k.val :: List.range' k1.val (cnt.val - k1.val) := by
        rw [k1v, show cnt.val - k.val = (cnt.val - (k.val + 1)) + 1 by omega, List.range'_succ]
      obtain ⟨snt, hs1, ys1, hys1, p1, hp1, inp1, bp1⟩ :
          ∃ snt : fictionet_core.deque.Deque (engine.Sent B) H,
          (if (history && decide (k >= new)) = true then
            send.Ip.keep_sent inst s (frs k.val) true else ok s) = ok { s with sent := snt } ∧
          ∃ ys1,
          DequeProofs.Holds snt ys1 ∧
          ∃ p1 : List (engine.Sent B), ys1 = IpSpec.keepNewest H.val (ys ++ p1) ∧
            (∀ p ∈ p1, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = true) ∧
            p1.map (sentBytes bytes) = (if (history && decide (new.val ≤ k.val)) = true then
              [(frameBytes bytes (frs k.val)).take (IpSpec.quoteRoom true)] else []) := by
        by_cases kept : (history && decide (new.val ≤ k.val)) = true
        · obtain ⟨snt, p, hk', hd, pin, pat, pv6, pb⟩ := keep_sent_spec bytes inst laws s ys hys
            (frs k.val) (fin _ lt') true
          have kk : (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at kept ⊢
            exact ⟨kept.1, ge.mpr kept.2⟩
          refine ⟨snt, by simp only [kk, ↓reduceIte, hk'], _, hd,
            [p], by simp [IpSpec.keepNewest], ?_, ?_⟩
          · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨pin, pat, pv6⟩
          · simp only [kept, ↓reduceIte, List.map_cons, List.map_nil, pb]
        · have kk : ¬ (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at kept ⊢
            exact fun h g => kept h (ge.mp g)
          refine ⟨s.sent, by simp only [show (history && decide (k >= new)) = false from
              by simpa using kk,
              Bool.false_eq_true, ↓reduceIte], ys, hys, [],
            ?_, by simp, by simp only [kept, Bool.false_eq_true, ↓reduceIte, List.map_nil]⟩
          simp only [List.append_nil, IpSpec.keepNewest]
          rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]
      have htx1 : QueueProofs.Holds { s with sent := snt }.transmitted txs := htx
      obtain ⟨r0, q0, hpush, cases⟩ := QueueProofs.push_spec { s with sent := snt }.transmitted
        txs htx1 (frs k.val)
      rcases cases with ⟨_, rfl, hq0⟩ | ⟨full, -, -⟩
      swap; · omega
      obtain ⟨q, D, ps, hrec, hq, hD, inps, bps⟩ := commit_fragments6_loop1_spec inst laws a body
        icmp pre fld len ch cnt history new a1 a2 i6 i7 i8 bf i9 i10 a3 i11 i12 frs hfr fin
        (n - 1) k1 { { s with sent := snt } with transmitted := q0 } (txs ++ [frs k.val]) ys1
        (by omega) (by omega) hq0
        (by simp only [List.length_append, List.length_singleton]; omega) hys1
      refine ⟨q, D, p1 ++ ps, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hf, bind_ok, hs1, hpush, hk1]
        exact hrec
      · rw [range, List.map_cons]
        simpa using hq
      · rw [hp1, IpSpec.keepNewest_append, List.append_assoc] at hD; exact hD
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inp1 p hp
        · simpa using inps p hp
      · rw [List.map_append, bp1, bps, range, List.filter_cons]
        by_cases kept : (history && decide (new.val ≤ k.val)) = true <;> simp [kept]
    · have ge : k.val = cnt.val := by
        have : ¬ k.val < cnt.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨s.transmitted, s.sent, [], ?_, ?_, ?_, by simp, by simp [ge]⟩
      · simp only [lt, ↓reduceIte]
      · rw [ge, Nat.sub_self]; simpa using htx
      · simp only [List.append_nil, IpSpec.keepNewest]
        rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]; exact hys

end Commit6

end IpRust

#print axioms IpSpec.sentFragments6_storage_sum
#print axioms IpSpec.planned6_length
#print axioms IpSpec.sentFragments6_fits_iff
#print axioms IpRust.fragment_charge6_spec
#print axioms IpRust.plan6_ends_spec
#print axioms IpRust.commit_fragments6_loop0_spec
#print axioms IpRust.commit_fragments6_loop1_spec
