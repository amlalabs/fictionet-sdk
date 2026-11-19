import IpRustCommit6

/-! # `transmit_fragments6` meets its contract

`transmit_fragments6_spec` discharges `IpRust.TransmitFragments6`
(`IpRustSendFragments6.lean`), the contract of `send6.Ip.transmit_fragments6`
for a send the host can fragment. The engine draws a free Identification
(`fresh_id6_spec`), finds the plan `Fragmentable6` names (`plan_for6_spec`),
and commits (`commit_fragments6_spec`): the frames it writes are the
planned fragments (`fragment_frame6_spec`), which `Fragments6` admits and
`Planned6` names (`planned_fragments6`); its charge is the storage the
spec's `sentFragments6` successor adds (`fragments6_storage`), so its room
check is that successor's `Fits`, the same for every choice on the plan
(`sentFragments6_fits_iff`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

section Transmit6

variable {B : Type} (bytes : B → List U8)

/-- The storage of the spec's `sentFragments6` successor, with the oldest
`old` rows the history drops counted back: the old storage, each packet's
transmit queue row, the prefixes the history keeps of all but the first
`new` packets (with discovery on), the Identification taken and the route
cache as it becomes. -/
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

/-- The engine after a send in fragments is related to the spec state of
`sentFragments6`: the frames queued, the history recorded, the
Identification taken for one MDL and the route cache as given. -/
theorem sentFragments6_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (req : IpSpec.Send) (id : Nat) (packets : List (List UInt8))
    (hop : List UInt8) (rs : List IpSpec.Route) (rts : types.Rows engine.Route H)
    (rc : fictionet_core.deque.Deque engine.Recent H)
    (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (oneRoute : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (routeFamily : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4)
    (hrec : ∃ xs, DequeProofs.Holds rc xs ∧
      m.recent ++ [(IpSpec.Key.v6 req.source req.destination id,
        m.now + (conf s.config Q S F H).mdl)] = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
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
      { s with routes := rts, recent := rc, ids := ids, sent := snt, transmitted := tx,
               storage := v }
      (sentFragments6 (conf s.config Q S F H) m req id packets hop rs) := by
  have life : max (conf s.config Q S F H).mdl 60000 = (conf s.config Q S F H).mdl := by
    simp only [conf]; omega
  exact
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := ht
    icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots
    recent := by simpa only [sentFragments6, life] using hrec
    sent := hsent, paths := rel.paths, routes := hr
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := hv, fits := fit, distinct := rel.distinct
    oneRoute := oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := routeFamily, oneFailed := rel.oneFailed, freshSlots := rel.freshSlots
    zeroHeaders := rel.zeroHeaders, valid := rel.valid, issued := rel.issued, ids := hids }

set_option maxHeartbeats 16000000 in
/-- `commit_fragments6` on the plan of a request the host can fragment, under
a free Identification and the engine's next hop: Taken, the planned
fragments went to the next hop and the spec's `sentFragments6` successor
fits and is related; Busy, nothing changed and no successor on the plan
fits, whatever its Identification and next hop. -/
theorem commit_fragments6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (src dst : U128)
    (hs : h.source = .V6 src) (hd : h.destination = .V6 dst) (req : IpSpec.Send)
    (rs : req.source = a16 src) (rd : req.destination = a16 dst) (rtos : req.tos = h.tos.val)
    (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val) (rpay : req.payload = held bytes body)
    (frag : IpSpec.Fragmentable6 (conf s.config Q S F H) m req) {k f : Nat}
    (split : IpSpec.split6 req = some (k, f)) (hp : send.Hop)
    (nh : IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
      (addr hp.next) (m.routes ++ (hp.added.map route).toList))
    (nfam : isV6 hp.next = true) (id draws : U32)
    (free : Taken6 m (a16 src) (a16 dst) id.val = false) (d8 : draws.val ≤ 8)
    (room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength)
    (pl : send6.Plan6) (pk : pl.«prefix».val = k) (pf : pl.field.val = f)
    (pL : pl.length.val = req.payload.length - k)
    (pc : pl.chunk.val = IpSpec.plan6Chunk
      (IpSpec.emtuS6 (conf s.config Q S F H) m req.source req.destination) k)
    (pn : pl.count.val = IpSpec.plan6Count
      (IpSpec.emtuS6 (conf s.config Q S F H) m req.source req.destination) k
      (req.payload.length - k)) :
    ∃ r s', send6.Ip.commit_fragments6 inst s h src dst (id, draws) hp body none pl 0#u64 =
        ok (r, s') ∧ s'.config = s.config ∧ HandlesStep s s' ∧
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
          (conf s.config Q S F H) := by
  have fragS := frag
  obtain ⟨-, large, -, -, -, -, small, -, k', f', split', kE, kn, chunk8, -, -⟩ := frag
  rw [split] at split'
  obtain ⟨rfl, rfl⟩ : k = k' ∧ f = f' := by simpa using split'
  generalize hE : IpSpec.emtuS6 (conf s.config Q S F H) m req.source req.destination = E at *
  generalize hL : req.payload.length - k = L at *
  generalize hC : IpSpec.plan6Chunk E k = C at *
  generalize hc : IpSpec.plan6Count E k L = c at *
  have c8 : 8 ≤ C := by rw [← hC]; exact chunk8
  have Lpos : 0 < L := by omega
  have L65 : L ≤ 65535 := by omega
  have E65 : E < 65575 := by omega
  have cpos : 0 < c := by rw [← hc]; unfold IpSpec.plan6Count; split <;> simp
  have room' : IpSpec.plan6Room E k = E - 48 - k := rfl
  have facts : ∀ j, j < c → j * C < (if j + 1 = c then L else (j + 1) * C) ∧
      (if j + 1 = c then L else (j + 1) * C) ≤ L ∧
      (if j + 1 = c then L else (j + 1) * C) - j * C ≤ E - 48 - k ∧ j * C % 8 = 0 := by
    intro j hj
    have pf6 := IpSpec.plan6_facts (E := E) (k := k) (L := L) (by rw [hC]; exact c8) Lpos
      (j := j) (by rw [hc]; exact hj)
    simp only [IpSpec.plan6Start, IpSpec.plan6End, hC, hc, room'] at pf6
    exact ⟨pf6.1, pf6.2.1, pf6.2.2.1, pf6.2.2.2.1⟩
  have c65 : c ≤ 65535 := by
    have := (facts (c - 1) (by omega)).1
    have : (c - 1) * 8 ≤ (c - 1) * C := Nat.mul_le_mul_left _ c8
    split at *  <;> omega
  -- The planned fragments.
  have lsrc : req.source.length = 16 := by rw [rs]; exact length_a16 src
  have ldst : req.destination.length = 16 := by rw [rd]; exact length_a16 dst
  have htos : req.tos < 256 := by rw [rtos]; scalar_tac
  have hproto : req.protocol < 256 := by rw [rproto]; scalar_tac
  have hhop : req.hopLimit.getD m.hopLimit < 256 := by rw [rhop]; scalar_tac
  have freeSpec := taken6_false free
  rw [← rs, ← rd] at freeSpec
  obtain ⟨frag6, planned⟩ := planned_fragments6 (conf s.config Q S F H) m req id.val fragS
    freeSpec (by scalar_tac) lsrc ldst htos hproto hhop split
  have hpk : planned6Packets (conf s.config Q S F H) m req k f id.val = (List.range c).map
      (fun j => fragment6Packet req h.hop_limit.val k f id.val (j * C)
        (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c))) := by
    unfold planned6Packets
    simp only [hE, hL, hc, IpSpec.plan6Start, IpSpec.plan6End, hC, rhop]
  rw [hpk] at frag6 planned
  generalize hpkt : (List.range c).map (fun j => fragment6Packet req h.hop_limit.val k f id.val
    (j * C) (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c))) = packets at frag6 planned
  -- Each planned packet is the frame `fragment_frame6` writes.
  have kf := perFragment6_bounds req.payload k f req.protocol split
  let first : send.Head := ⟨h.source, h.destination, h.protocol, h.tos, h.hop_limit,
    h.dont_fragment, h.id, h.draws, h.options, h.options_len, send.Ext6.Fragment id⟩
  have frames : ∀ j, j < c → ∃ fr : engine.Frame B,
      (∀ (jj : U64), jj.val = j →
        send6.fragment_frame6 inst first hp.next none body pl jj = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧
      frameBytes bytes fr = fragment6Packet req h.hop_limit.val k f id.val (j * C)
        (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c)) := by
    intro j hj
    let jj : U64 := UScalar.ofNatCore j (by scalar_tac)
    obtain ⟨lt, le, rm, st8⟩ := facts j hj
    obtain ⟨fr, run, fin, nx, octs⟩ := fragment_frame6_spec bytes inst laws first hp.next body hb
      pl jj src dst id hs hd rfl req rs rd rtos rproto rpay k f C c pk pf pc pn kf.2 hj
      (by rw [← rpay]; exact small) (by rw [pL, ← rpay]; omega) (j * C)
      (if j + 1 = c then L else (j + 1) * C) rfl (by rw [pL]; rfl) lt (by rw [pL]; exact le) st8
      (by omega)
    refine ⟨fr, fun jj' e => ?_, fin, nx, octs⟩
    have : jj' = jj := UScalar.eq_of_val_eq (by rw [e]; rfl)
    rw [this]; exact run
  obtain ⟨fr0, -⟩ := frames 0 cpos
  have allFrames : ∀ j, ∃ fr : engine.Frame B, j < c →
      (∀ (jj : U64), jj.val = j →
        send6.fragment_frame6 inst first hp.next none body pl jj = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧
      frameBytes bytes fr = fragment6Packet req h.hop_limit.val k f id.val (j * C)
        (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c)) := by
    intro j
    by_cases hj : j < c
    · obtain ⟨fr, hf⟩ := frames j hj
      exact ⟨fr, fun _ => hf⟩
    · exact ⟨fr0, fun e => (hj e).elim⟩
  choose frs hfrs using allFrames
  have packetLength : ∀ j, j < c → (fragment6Packet req h.hop_limit.val k f id.val (j * C)
      (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c))).length =
      48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C) := by
    intro j hj
    obtain ⟨lt, le, rm, st8⟩ := facts j hj
    exact (fragment6Packet_facts req _ k f id.val _ _ _ lsrc ldst htos hproto hhop
      (by omega) (by omega) lt st8 (by scalar_tac) (by omega) small).1
  -- The charge.
  obtain ⟨ys, hys, hmys, yorder, yin, ytime⟩ := rel.sent
  obtain ⟨d, hdropped, dov, dnv⟩ := dropped_spec inst s ys hys s.config.discover6 pl.count
  obtain ⟨kc, hkc, kcv⟩ := key_charge_spec (some (.V6 src dst id))
  have kcv' : kc.val = 1 + (IpSpec.Key.v6 req.source req.destination id.val).storage := by
    simpa only [Option.map_some, Option.getD_some, key, rs, rd] using kcv
  obtain ⟨rc, hrc, rcv⟩ := route_charge_spec hp.added
  have rcle : rc.val ≤ 33 := by
    rw [rcv]; rcases hp.added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  obtain ⟨base, hbase, basev⟩ := add_ok kc rc (by
    rw [kcv', IpSpec.Key.storage, rs, rd, length_a16, length_a16]; omega)
  have costBound : ((List.range' 0 (c - 0)).map
      (cost6 hp.next k C c L s.config.discover6 d.new.val)).sum ≤ c * 66900 := by
    have bound := sum_map_bound (cost6 hp.next k C c L s.config.discover6 d.new.val)
      (List.range' 0 (c - 0)) 66900 (by
        intro j hj
        rw [List.mem_range'] at hj
        obtain ⟨lt, le, rm, st8⟩ := facts j (by omega)
        have w : 48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C) < 65575 := by omega
        unfold cost6
        have := length_addr hp.next
        generalize 48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C) = wl at *
        split at this <;> split <;> omega)
    simpa only [List.length_range', Nat.sub_zero] using bound
  obtain ⟨charge, hcharge, chargev⟩ := commit_fragments6_loop0_spec hp.next pl.«prefix» pl.field
    pl.length pl.chunk pl.count s.config.discover6 d k C c L pk pc pn pL
    (by omega) c65 (fun j hj => ⟨(facts j hj).1, (facts j hj).2.1⟩) L65 0#u64 base (by simp)
    (by simp only [show (0#u64 : U64).val = 0 from rfl]; rw [basev]
        have kc33 : kc.val = 33 := by
          rw [kcv', IpSpec.Key.storage, rs, rd, length_a16, length_a16]
        have := Nat.mul_le_mul_right 66900 c65; omega)
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range'] at chargev
  rw [basev] at chargev
  have oldle : d.old.val ≤ ys.length := by rw [dov]; exact Nat.min_le_right _ _
  have oldCost : ((ys.take d.old.val).map
      (fun p => 1 + (sentBytes bytes p).length)).sum ≤ s.storage.val := by
    have sub := (List.take_sublist d.old.val ys).map
      (fun p => 1 + (sentBytes bytes p).length)
    have bound := sub.sum_le_sum (fun _ _ => Nat.zero_le _)
    have stored := sent_le_storage m
    rw [hmys, storageList_sum, List.map_map] at stored
    change (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum ≤ m.storage at stored
    rw [rel.storage] at stored
    omega
  obtain ⟨old, hold, oldv⟩ := oldest_sent_charges_spec bytes inst s ys hys yin d.old oldle
    (by have := s.storage.hBounds; scalar_tac)
  obtain ⟨released, hreleased, releasedv⟩ := add_ok old 0#u64 (by
    have := s.storage.hBounds; simp; scalar_tac)
  have releasedle : released.val ≤ s.storage.val := by simp at releasedv; omega
  have under : s.storage.val - released.val ≤ s.config.state_budget.val := by
    have fit := rel.fits.1
    change m.storage ≤ s.config.state_budget.val at fit
    rw [rel.storage] at fit
    omega
  -- The successor's storage is the engine's charge.
  let routes := m.routes ++ (hp.added.map route).toList
  have nlen : (addr hp.next).length = 16 := by rw [length_addr, nfam]; rfl
  have txCosts : (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum =
      ((List.range c).map (fun j => 1 + (addr hp.next).length +
        (48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C)))).sum := by
    rw [← hpkt, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    rw [packetLength j (List.mem_range.mp hj)]
    omega
  have keptCosts : ((packets.drop d.new.val).map
      (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum =
      (((List.range c).drop d.new.val).map (fun j => 1 +
        min (48 + k + ((if j + 1 = c then L else (j + 1) * C) - j * C)) 1232)).sum := by
    rw [← hpkt, ← List.map_drop, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    rw [packetLength j (List.mem_range.mp (List.mem_of_mem_drop hj))]
    rfl
  have costSum : ((List.range c).map (cost6 hp.next k C c L s.config.discover6 d.new.val)).sum =
      (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum +
        (if s.config.discover6 = true then ((packets.drop d.new.val).map
          (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum else 0) := by
    rw [txCosts, keptCosts]
    unfold cost6
    rw [sum_add]
    congr 1
    by_cases history : s.config.discover6 = true
    · simp only [history, true_and, ↓reduceIte]
      exact sum_from _ _ _
    · simp only [history, Bool.false_eq_true, false_and, ↓reduceIte, List.map_const',
        List.sum_replicate, Nat.mul_zero, nsmul_zero]
  have routesCost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
      routes = IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes +
        rc.val := by
    rw [rcv]; rcases ha : hp.added with _ | r
    · simp [routes, ha]
    · simp [routes, ha, IpSpec.storageList_append_one]
  have plen : packets.length = c := by rw [← hpkt]; simp
  have storage := fragments6_storage bytes (conf s.config Q S F H) m req id.val packets
    (addr hp.next) routes ys (2 * (conf s.config Q S F H).mdl) hmys hys.2.1
    d.old.val d.new.val (by rw [plen, ← pn]; exact dov) (by rw [plen, ← pn]; exact dnv)
  rw [routesCost, ← oldv, rel.storage, ← kcv'] at storage
  have discoverConf : (conf s.config Q S F H).discover6 = s.config.discover6 := rfl
  rw [discoverConf] at storage
  have storageEq : (sentFragments6 (conf s.config Q S F H) m req id.val packets
      (addr hp.next) routes).storage + old.val = s.storage.val + charge.val := by
    rw [costSum] at chargev
    omega
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨rxs, hrx, hmr, -, -⟩ := rel.recent
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  -- The engine checks exactly the storage and rows of this successor.
  have fitsIff : (sentFragments6 (conf s.config Q S F H) m req id.val packets
      (addr hp.next) routes).Fits (conf s.config Q S F H) ↔
      (s.storage.val - released.val + charge.val ≤ s.config.state_budget.val ∧
        txs.length + pl.count.val ≤ Q.val ∧
        (true = true → rxs.length < min H.val 65536) ∧
        (hp.added.isSome = true → xs.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    rw [pn]
    have rel0 : released.val = old.val := by simp at releasedv; omega
    constructor
    · rintro ⟨g1, -, g3, -, -, -, g7, -, g9, -⟩
      refine ⟨by change _ ≤ s.config.state_budget.val at g1; omega, ?_, ?_, ?_⟩
      · simp only [sentFragments6, List.length_append, List.length_map, plen, hmtx] at g3
        simpa only [List.length_map, conf] using g3
      · intro _
        simp only [sentFragments6, List.length_append, List.length_singleton, conf, hmr,
          List.length_map] at g7
        omega
      · intro some
        simp only [sentFragments6, routes, List.length_append, hmxs, List.length_map] at g9
        rcases ha : hp.added with _ | r
        · simp [ha] at some
        · simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf] at g9
          omega
    · rintro ⟨g1, g3, g7, g9⟩
      refine ⟨by change _ ≤ s.config.state_budget.val; omega, f2, ?_, f4, f5, f6, ?_, f8,
        ?_, f10⟩
      · simpa only [sentFragments6, plen, List.length_append, List.length_map, hmtx, conf]
          using g3
      · have bound := g7 rfl
        simp only [sentFragments6, List.length_append, List.length_singleton, conf, hmr,
          List.length_map]
        omega
      · simp only [sentFragments6, routes, List.length_append]
        rcases ha : hp.added with _ | r
        · simpa only [ha, Option.map_none, Option.toList_none, List.length_nil,
            Nat.add_zero] using f9
        · have bound := g9 (by simp [ha])
          simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf, hmxs, List.length_map]
          omega
  have hroom := room_for_any inst s txs rxs xs htx hrx hxs charge released pl.count true
    hp.added.isSome releasedle under
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) true, g.length = 16 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config true a am]; rfl
  by_cases fit : s.storage.val - released.val + charge.val ≤ s.config.state_budget.val ∧
      txs.length + pl.count.val ≤ Q.val ∧
      (true = true → rxs.length < min H.val 65536) ∧
      (hp.added.isSome = true → xs.length < H.val)
  · have fitS := fitsIff.mpr fit
    obtain ⟨r1, r2, r3, r4⟩ := fit
    replace hroom : send.Ip.room_for inst s charge released pl.count true hp.added.isSome =
        ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst s xs hxs hp.added r4
    obtain ⟨rcq, ids', htake, hrcq, hinv, hview⟩ := take_id_spec inst
      { s with routes := rts } rxs hrx (some (.V6 src dst id)) draws
      (fun _ => by have := r3 rfl; omega) rel.ids.1 (fun _ => by
        change (EntropyProofs.view s.ids).pos + 4 * draws.val ≤ EntropySpec.keystreamLength
        omega)
    obtain ⟨q, D, ps, hloop, hq, hD, inps, bps⟩ := commit_fragments6_loop1_spec bytes
      inst laws hp.next body none pl.«prefix» pl.field pl.length pl.chunk pl.count
      s.config.discover6 d.new h.source h.destination h.protocol h.tos h.hop_limit
      h.dont_fragment h.id h.draws h.options h.options_len id frs
      (fun jj hj => (hfrs jj.val (by rw [← pn]; exact hj)).1 jj rfl)
      (fun j hj => (hfrs j (by rw [← pn]; exact hj)).2.1) pl.count.val 0#u64
      { s with routes := rts, recent := rcq, ids := ids' } txs ys (by simp) (by simp) htx
      (by simpa using r2) hys
    simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range', pn] at hq bps
    have psRows : ps.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) =
        (ps.map (sentBytes bytes)).map (fun bs =>
          (⟨true, bs, m.now + 2 * (conf s.config Q S F H).mdl⟩ : IpSpec.SentPacket)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp'
      obtain ⟨_, pat, pv6⟩ := inps p hp'
      simp only [Function.comp_apply, sentRow, pat, pv6, rel.now]
    have frameOctets : ∀ j, j < c → frameBytes bytes (frs j) =
        fragment6Packet req h.hop_limit.val k f id.val (j * C)
          (if j + 1 = c then L else (j + 1) * C) (decide (j + 1 < c)) :=
      fun j hj => (hfrs j hj).2.2.2
    have recordRows : m.record (conf s.config Q S F H) true packets =
        (IpSpec.keepNewest H.val (ys ++ ps)).map
          (sentRow bytes (2 * (conf s.config Q S F H).mdl)) := by
      have mapKeep : (IpSpec.keepNewest H.val (ys ++ ps)).map
          (sentRow bytes (2 * (conf s.config Q S F H).mdl)) =
          IpSpec.keepNewest H.val
            (m.sent ++ ps.map (sentRow bytes (2 * (conf s.config Q S F H).mdl))) := by
        simp only [IpSpec.keepNewest, List.map_drop, List.map_append, hmys,
          List.length_append, List.length_map]
      rw [mapKeep]
      unfold IpSpec.Machine.record
      simp only [↓reduceIte, discoverConf]
      by_cases history : s.config.discover6 = true
      · simp only [history, ↓reduceIte]
        have keptBytes : ps.map (sentBytes bytes) = (packets.drop d.new.val).map
            (fun p => p.take (IpSpec.quoteRoom true)) := by
          rw [bps]
          simp only [history, Bool.true_and, filter_range_ge, ← hpkt, ← List.map_drop,
            List.map_map]
          apply List.map_congr_left
          intro j hj
          simp only [Function.comp_apply, frameOctets j
            (List.mem_range.mp (List.mem_of_mem_drop hj))]
        rw [psRows, keptBytes, List.map_map]
        have hy : m.sent.length ≤ H.val := by rw [hmys, List.length_map]; exact hys.2.1
        have hn : d.new.val = m.sent.length + packets.length - H.val -
            min (m.sent.length + packets.length - H.val) m.sent.length := by
          rw [hmys, List.length_map, plen, ← pn]
          simpa only [history, ↓reduceIte, dov] using dnv
        have skip := keepNewest_skip H.val m.sent
          (packets.map (fun p =>
            (⟨true, p.take (IpSpec.quoteRoom true),
              m.now + 2 * (conf s.config Q S F H).mdl⟩ : IpSpec.SentPacket))) hy
          d.new.val (by simpa only [List.length_map] using hn)
        simpa only [List.map_drop, List.map_map, Function.comp_def, conf] using skip.symm
      · have psnil : ps = [] := by
          exact List.map_eq_nil_iff.mp (by
            simpa only [history, Bool.false_eq_true, Bool.false_and, List.filter_false,
              List.map_nil] using bps)
        simp only [history, Bool.false_eq_true, ↓reduceIte, psnil, List.map_nil,
          List.append_nil, IpSpec.keepNewest]
        rw [Nat.sub_eq_zero_of_le (by rw [hmys, List.length_map]; exact hys.2.1),
          List.drop_zero]
    have order : (ys ++ ps).Pairwise (fun a b => a.at.val ≤ b.at.val) := by
      rw [List.pairwise_append]
      refine ⟨yorder, ?_, ?_⟩
      · apply List.pairwise_of_forall_mem_list
        intro a ha b hb'
        rw [(inps a ha).2.1, (inps b hb').2.1]
      · intro a ha b hb'
        rw [(inps b hb').2.1]
        exact ytime a ha
    have allInside : ∀ p ∈ ys ++ ps, SentIn bytes p := by
      intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact yin p hp'
      · exact (inps p hp').1
    have allBefore : ∀ p ∈ ys ++ ps, p.at.val ≤ s.now.val := by
      intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · exact ytime p hp'
      · rw [(inps p hp').2.1]
    obtain ⟨v, hv, vv⟩ := account_spec inst
      { s with routes := rts, recent := rcq, ids := ids', transmitted := q, sent := D }
      released charge releasedle r1
    refine ⟨true, { s with
      storage := v, routes := rts, recent := rcq, ids := ids', transmitted := q, sent := D },
      ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
    · unfold send6.Ip.commit_fragments6
      simp only [hdropped, bind_ok]
      simp [hkc, hrc, hbase, hcharge, hold, hreleased, hroom, hadd, htake, hloop, hv]
    · simp only [↓reduceIte]
      refine ⟨id.val, packets, addr hp.next, routes, frag6, planned, nh, fitS, ?_⟩
      have taken := taken_rows bytes s m rel rxs hrx (some (.V6 src dst id))
      apply sentFragments6_rel bytes s m rel req id.val packets (addr hp.next) routes
        rts rcq ids' D q v
        ⟨xs ++ hp.added.toList, hrts, by
          dsimp only [routes]
          rw [hmxs, List.map_append]; rcases hp.added <;> rfl⟩
        (nh.routes_nodup rel.oneRoute) (nh.routes_family rel.routeFamily (by
          simpa using defaults))
        ⟨_, hrcq, by simpa only [Option.map_some, Option.toList_some, key, rs, rd] using taken.1,
          taken.2.1, taken.2.2⟩
        ⟨hinv, by rw [hview]; exact rel.ids.2⟩
        ⟨_, hD, recordRows, order.drop, fun p hp' =>
          allInside p (List.mem_of_mem_drop hp'), fun p hp' =>
            allBefore p (List.mem_of_mem_drop hp')⟩
        ⟨txs ++ (List.range c).map frs, hq, ?_, ?_⟩ ?_ fitS
      · rw [hmtx, List.map_append]
        congr 1
        rw [← hpkt, List.map_map, List.map_map]
        apply List.map_congr_left
        intro j hj
        have kn := (hfrs j (List.mem_range.mp hj)).2.2.1
        have kb := frameOctets j (List.mem_range.mp hj)
        simp only [Function.comp_apply, frame, kn, kb]
      · intro fr hf
        rcases List.mem_append.mp hf with hf | hf
        · exact txin fr hf
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf
          exact (hfrs j (List.mem_range.mp hj)).2.1
      · have rel0 : released.val = old.val := by simp at releasedv; omega
        rw [vv]
        show _ = s.storage.val - released.val + charge.val
        omega
  · replace hroom : send.Ip.room_for inst s charge released pl.count true hp.added.isSome =
        ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false fit)
    refine ⟨false, s, ?_, rfl, HandlesStep.refl _, ?_⟩
    · unfold send6.Ip.commit_fragments6
      simp only [hdropped, bind_ok]
      simp [hkc, hrc, hbase, hcharge, hold, hreleased, hroom]
    · simp only [Bool.false_eq_true, ↓reduceIte, true_and]
      intro id' packets' hop' routes' frag' planned' nh' fit'
      exact fit (fitsIff.mp ((IpSpec.sentFragments6_fits_iff ldst rel.routeFamily defaults split
        frag6 frag' planned planned' nh nh').mpr fit'))

set_option maxHeartbeats 8000000 in
/-- `transmit_fragments6` meets its contract (`TransmitFragments6`): a send
the host can fragment, with no ICMP header and nothing freed, under the
stream's room for an Identification's draws. -/
theorem transmit_fragments6_spec : TransmitFragments6 bytes := by
  intro Draft Q S F H inst draft laws s m rel h body hb src dst hs hd hext req rs rd rtos rproto
    rhop rpay frag room
  have fragS := frag
  obtain ⟨-, -, -, -, -, -, small, -, k, f, split, kE, kn, chunk8, walk, -⟩ := frag
  -- The next hop.
  obtain ⟨o, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = true := by rw [hd]; rfl
  rw [src', dst', v6, ← rtos] at hop
  unfold send6.Ip.transmit_fragments6
  rw [hs, hd] at ho
  simp only [hs, hd, ho, bind_ok]
  rcases o with _ | hp
  · refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    exact fun _ _ _ _ _ _ nh _ => hop (routable_of_nextHop nh)
  obtain ⟨nh, nfam, -⟩ := hop
  -- The Identification.
  obtain ⟨id, draws, hid, free, d8⟩ := fresh_id6_spec bytes s m rel src dst room
  -- EMTU_S, the body and the plan.
  obtain ⟨E, hE, Ev⟩ := emtu_s6_spec inst bytes s m rel src dst
  rw [← rs, ← rd] at Ev
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws body hb
  have pay : req.payload = octets sl.val := by rw [rpay, slv]
  have sllen : sl.val.length = req.payload.length := by rw [pay, octets_length]
  obtain ⟨o1, ho1, out⟩ := plan_for6_spec s.config Q S F H h.protocol sl E
    (by rw [sllen]; exact small)
  have psplit : IpSpec.perFragment6 (octets sl.val) (sl.val.length + 1) h.protocol.val 0 0 0 =
      some (k, f) := by
    rw [← split]; unfold IpSpec.split6; rw [pay, octets_length, rproto]
  obtain ⟨iff1, out1⟩ := out k f psplit
  rw [← pay, sllen, ← rproto, Ev] at iff1
  rw [sllen, Ev] at out1
  rcases o1 with _ | pl
  · exact absurd (iff1.mpr ⟨kE, kn, chunk8, walk⟩) (by simp)
  obtain ⟨pk, pf, pL, pc, pn⟩ := out1 pl rfl
  rw [IpRust.fragmentPlan6_length] at pn
  have run : send6.Ip.transmit_fragments6 inst s h body none 0#u64 =
      send6.Ip.commit_fragments6 inst s h src dst (id, draws) hp body none pl 0#u64 := by
    unfold send6.Ip.transmit_fragments6
    simp only [hs, hd, ho, bind_ok, hid, hE, hsl, ho1]
  obtain ⟨r, s', hc, cfg, handles, out⟩ := commit_fragments6_spec bytes inst laws s m rel h body
    hb src dst hs hd req rs rd rtos rproto rhop rpay fragS split hp nh nfam id draws free d8 room
    pl pk pf pL pc (by rw [pn]; rfl)
  refine ⟨r, s', ?_, cfg, handles, out⟩
  rw [← hc, ← run]
  unfold send6.Ip.transmit_fragments6
  simp only [hs, hd, ho, bind_ok]

end Transmit6

end IpRust

#print axioms IpRust.fragments6_storage
#print axioms IpRust.sentFragments6_rel
#print axioms IpRust.commit_fragments6_spec
#print axioms IpRust.transmit_fragments6_spec
