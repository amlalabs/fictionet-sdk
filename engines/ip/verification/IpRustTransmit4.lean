import IpRustTransmit
import IpRustWriteHead
import IpRustPortUnreachable
import IpRustFail
import IpSend4Cost

/-! # Queueing a whole IPv4 datagram with Don't Fragment set

`transmit4_spec`: `send.Ip.transmit` on an IPv4 head with Don't Fragment
set, no ICMP header and nothing freed, under `Rel` only. It writes the
datagram `Emits4` asks for (`write_head4_spec`). When it returns true the
spec's `Transition.send4` successor for that datagram, the engine's next hop
and route cache (`NextHop`), fits and is related to the new engine state
(`Machine.sent4`). When it returns false the engine is unchanged and no
successor of any choice fits: no datagram `Emits4` admits with any next hop
(`sent4_fits_iff`). A Don't Fragment datagram takes no Identification
(RFC 6864 4.1, `remember`), so the identification history and stream are
untouched. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

section Transmit4

variable {B : Type} (bytes : B → List U8)

/-- The history after a push: what `push_over` keeps, as the spec's rows,
costs the old rows plus the new one, less the oldest when the history was
full. -/
theorem sent_push_storage (life : Nat) (ys : List (engine.Sent B)) (p : engine.Sent B) (N : Nat)
    (pos : 0 < N) (le : ys.length ≤ N) :
    IpSpec.storageList (fun x => x.bytes.length)
        (((ys ++ [p]).drop (ys.length + 1 - N)).map (sentRow bytes life)) +
      (if N ≤ ys.length then ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0)
        else 0) =
      IpSpec.storageList (fun x => x.bytes.length) (ys.map (sentRow bytes life)) +
        (1 + (sentBytes bytes p).length) := by
  by_cases full : N ≤ ys.length
  · have e : ys.length + 1 - N = 1 := by omega
    rw [e]
    simp only [full, ↓reduceIte]
    cases ys with
    | nil => simp at full; omega
    | cons q rest =>
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.map_append,
        List.map_cons, List.map_nil, IpSpec.storageList_append_one, IpSpec.storageList_cons]
      simp [sentRow]
      omega
  · have e : ys.length + 1 - N = 0 := by omega
    rw [e]
    simp only [full, ↓reduceIte, List.drop_zero, List.map_append, List.map_cons, List.map_nil,
      IpSpec.storageList_append_one]
    simp [sentRow]

/-- The rows `push_over` keeps are the spec's `record` of one packet. -/
theorem sent_push_rows (life : Nat) (ys : List (engine.Sent B)) (p : engine.Sent B) (N : Nat) :
    ((ys ++ [p]).drop (ys.length + 1 - N)).map (sentRow bytes life) =
      IpSpec.keepNewest N (ys.map (sentRow bytes life) ++ [sentRow bytes life p]) := by
  simp [IpSpec.keepNewest, List.map_drop]

theorem recent_full_ok {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ b, send.Ip.recent_full inst s = ok b := by
  obtain ⟨xs, hx, -⟩ := rel.recent
  obtain ⟨n, hn, -⟩ := DequeProofs.len_spec s.recent xs hx
  exact ⟨_, by unfold send.Ip.recent_full; rw [hn, bind_ok]⟩

theorem cast_u8_small (n : Usize) (small : n.val < 256) : (UScalar.cast .U8 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using small)

/-- The engine after a whole Don't Fragment IPv4 send is related to the
spec's `sent4` successor: the route cache, the history, the transmit queue
and the storage are as the spec's, every other field is as it was. -/
theorem sent4_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (req : IpSpec.Send) (P : List UInt8) (next : types.Address)
    (rs : List IpSpec.Route)
    (nh : IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
      (addr next) rs)
    (df : FictionetSpec.Ip.v4DF P = true)
    (rts : types.Rows engine.Route H) (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (hsent : ∃ ys, DequeProofs.Holds snt ys ∧
      m.record (conf s.config Q S F H) false [P] =
        ys.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ys.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ ys, SentIn bytes p) ∧
      ∀ p ∈ ys, p.at.val ≤ s.now.val)
    (ht : ∃ xs, QueueProofs.Holds tx xs ∧ m.transmitted ++ [⟨addr next, P⟩] = xs.map (frame bytes) ∧
      ∀ f ∈ xs, FrameIn bytes f)
    (hv : (m.sent4 (conf s.config Q S F H) req P (addr next) rs).storage = v.val)
    (fit : (m.sent4 (conf s.config Q S F H) req P (addr next) rs).Fits (conf s.config Q S F H)) :
    Rel bytes { s with routes := rts, sent := snt, transmitted := tx, storage := v }
      (m.sent4 (conf s.config Q S F H) req P (addr next) rs) := by
  have hrec : (m.sent4 (conf s.config Q S F H) req P (addr next) rs).recent = m.recent :=
    IpSpec.remember_df df
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) false,
      g.length = if false = true then 16 else 4 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config false a am]
  obtain ⟨xs, hxs, hrs⟩ := hr
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := ht
      icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots
      recent := by rw [hrec]; exact rel.recent
      sent := hsent
      paths := rel.paths
      routes := ⟨xs, hxs, hrs⟩
      failed := rel.failed, controls := rel.controls, errors := rel.errors
      storage := hv, fits := fit, distinct := rel.distinct
      oneRoute := nh.routes_nodup rel.oneRoute
      onePath := rel.onePath, pathFamily := rel.pathFamily
      routeFamily := nh.routes_family rel.routeFamily defaults
      oneFailed := rel.oneFailed, freshSlots := rel.freshSlots
      zeroHeaders := rel.zeroHeaders, valid := rel.valid, issued := rel.issued
      ids := rel.ids }

set_option maxHeartbeats 4000000 in
/-- `transmit` for a whole IPv4 datagram with Don't Fragment set, no ICMP
header and nothing freed: the datagram written is the one `Emits4` asks
for; taken, the spec's `sent4` successor through the engine's next hop fits
and is related; refused, the engine is unchanged and no successor of any
datagram `Emits4` admits through any next hop fits. -/
theorem transmit4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (df : h.dont_fragment = true) (len40 : h.options_len.val ≤ 40)
    (req : IpSpec.Send) (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = true) (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload = held bytes body)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535) :
    ∃ r s' P, send.Ip.transmit inst s h body none 0#u64 = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧ IpSpec.Emits4 m req P ∧
      FictionetSpec.Ip.v4Identification P = h.id.val ∧
      if r = true then
        ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination
            req.tos hop routes ∧
          (m.sent4 (conf s.config Q S F H) req P hop routes).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m.sent4 (conf s.config Q S F H) req P hop routes)
      else s' = s ∧ ∀ P' hop routes, IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop routes →
        ¬ (m.sent4 (conf s.config Q S F H) req P' hop routes).Fits (conf s.config Q S F H) := by
  -- The header and the body.
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst body hb
  have nv : n.val = req.payload.length := by rw [hnv, hbody]
  have hc : (UScalar.cast .Usize n).val = n.val := cast_usize_small n (by omega)
  obtain ⟨blen, hbl, hblv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize)
    (y := UScalar.cast .Usize n) (by rw [hc]; scalar_tac))
  have blenv : blen.val = req.payload.length := by rw [hblv, hc, nv]; simp
  obtain ⟨e, a1, hw, ev, emits, ident⟩ := write_head4_spec (Array.repeat 72#usize 0#u8) h blen
    s.now src dst hs hd len40 m req rel.now rs rd rtos rproto (by rw [rdf, df]) rttl ropt sender
    blenv.symm (by rw [blenv]; exact total)
  have ol : req.options.length ≤ 40 := by
    rw [ropt]; simp only [octets, List.length_map, List.length_take]; omega
  have e60 : e.val ≤ 60 := by omega
  -- The refusal for any datagram, from the refusal for this one.
  have d4 : req.destination.length = 4 := by rw [rd]; simp [a4, FictionetSpec.Ip.natBytes]
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) false, g.length = 4 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config false a am]; rfl
  have every : ∀ hop routes, IpSpec.NextHop (conf s.config Q S F H) m false req.source
      req.destination req.tos hop routes →
      ¬ (m.sent4 (conf s.config Q S F H) req ((octets a1.val).take e.val ++ req.payload) hop
        routes).Fits (conf s.config Q S F H) →
      ∀ P' hop' routes', IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop' routes' →
        ¬ (m.sent4 (conf s.config Q S F H) req P' hop' routes').Fits (conf s.config Q S F H) := by
    intro hop routes nh no P' hop' routes' e' nh' fits'
    exact no ((IpSpec.sent4_fits_iff d4 rel.routeFamily defaults emits e' nh nh').mpr fits')
  -- The next hop.
  obtain ⟨o, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = false := by rw [hd]; rfl
  rw [src', dst', v6, ← rtos] at hop
  rcases o with _ | ⟨next, added⟩
  · -- No next hop: refused, and no next hop exists in the spec.
    refine ⟨false, s, _, by unfold send.Ip.transmit; rw [ho, bind_ok], rfl, HandlesStep.refl s,
      emits, ident, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ nh => (hop (routable_of_nextHop nh)).elim⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr next).length = 4 := by rw [length_addr, nfam]; rfl
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 0#usize) (by scalar_tac))
  have i3v : i3.val = e.val := by rw [hi3v]; simp
  have i4v : (UScalar.cast .U8 i3).val = e.val := by rw [cast_u8_small i3 (by omega), i3v]
  -- The frame: the header written and the body.
  have fin : FrameIn bytes (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) :=
    ⟨by show (UScalar.cast .U8 i3).val ≤ 72; omega, hb⟩
  have fbytes : frameBytes bytes (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) =
      (octets a1.val).take e.val ++ req.payload := by
    show octets (a1.val.take (UScalar.cast .U8 i3).val) ++ held bytes body = _
    rw [i4v, hbody]; simp only [octets, List.map_take]
  have plen : ((octets a1.val).take e.val ++ req.payload).length = e.val + req.payload.length := by
    have := emits.1; omega
  obtain ⟨n6, hn6, hn6v⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst _ fin
    (by show (addr next).length + (frameBytes bytes _).length < 2 ^ 64
        rw [nlen, fbytes, plen]; omega)
  have n6v : n6.val = 4 + (e.val + req.payload.length) := by
    rw [hn6v]; show (addr next).length + (frameBytes bytes _).length = _
    rw [nlen, fbytes, plen]
  -- What the history keeps and frees.
  obtain ⟨kept, hk, hkv⟩ : ∃ kept : U64,
      (if s.config.discover4 = true then
        send.kept_charge inst.coreconvertAsRefSelfSliceU8Inst
          (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) false else ok 0#u64) = ok kept ∧
      kept.val = if s.config.discover4 = true then
        1 + (((octets a1.val).take e.val ++ req.payload).take (IpSpec.quoteRoom false)).length
        else 0 := by
    by_cases d : s.config.discover4 = true
    · obtain ⟨c, hc, hcv⟩ := kept_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst _ fin false
      exact ⟨c, by simp only [d, ↓reduceIte, hc], by simp only [d, ↓reduceIte, hcv, fbytes]⟩
    · exact ⟨0#u64, by simp only [d, Bool.false_eq_true, ↓reduceIte],
        by simp only [d, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  have keptSmall : kept.val ≤ 549 := by
    rw [hkv]; split
    · simp only [List.length_take, IpSpec.quoteRoom, Bool.false_eq_true, ↓reduceIte]; omega
    · omega
  obtain ⟨ys, hys, hmys, ordered, sin, before⟩ := rel.sent
  obtain ⟨ys', hys', -, c, hc, hcv⟩ := oldest_sent_charge_spec bytes inst s m rel
  have same := DequeProofs.holds_unique s.sent ys ys' hys hys'
  subst same
  replace hcv : c.val = (ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0 := by
    rw [hcv]; clear hys hmys ordered sin before hys'; cases ys <;> rfl
  obtain ⟨i5, hi5, hi5v⟩ := DequeProofs.len_spec s.sent ys hys
  have ysH : ys.length ≤ H.val := hys.2.1
  obtain ⟨evc, hevc, hevcv⟩ : ∃ evc : U64,
      (if (s.config.discover4 && decide (i5 ≥ H)) = true then send.Ip.oldest_sent_charge inst s
        else ok 0#u64) = ok evc ∧
      evc.val = if s.config.discover4 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0 := by
    by_cases d : s.config.discover4 = true ∧ H.val ≤ ys.length
    · have ge : i5 ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
      exact ⟨c, by simp [d.1, ge, hc], by rw [ite_yes d, hcv]⟩
    · refine ⟨0#u64, ?_, by rw [ite_no d]; rfl⟩
      by_cases d4 : s.config.discover4 = true
      · have : ¬ i5 ≥ H := fun g => d ⟨d4, by have := (UScalar.le_equiv _ _).mp g; omega⟩
        simp [d4, this]
      · simp [d4]
  have sentStorage : IpSpec.storageList (fun x => x.bytes.length) m.sent ≤ s.storage.val := by
    rw [← rel.storage]; exact sent_le_storage m
  have evcle : evc.val ≤ s.storage.val := by
    rw [hevcv]; split
    · rename_i full
      cases ys with
      | nil => simp
      | cons q rest =>
        rw [hmys, List.map_cons, IpSpec.storageList_cons] at sentStorage
        simp only [sentRow] at sentStorage
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    · omega
  -- The history after the send, from any state with the same history, clock and storage.
  obtain ⟨D, V, hist, hD, hV, hcost⟩ : ∃ (D : fictionet_core.deque.Deque (engine.Sent B) H) (V : U64),
      (∀ s1 : engine.Ip B Q S F H, s1.sent = s.sent → s1.now = s.now → s1.storage = s.storage →
        (if s.config.discover4 = true then (do
            let p ← send.sent_prefix inst (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body)
              false s1.now
            let (_, d) ← engine.push_over s1.sent p
            engine.Ip.release_storage inst { s1 with sent := d } evc)
          else ok s1) = ok { s1 with sent := D, storage := V }) ∧
      (∃ zs, DequeProofs.Holds D zs ∧
        m.record (conf s.config Q S F H) false [(octets a1.val).take e.val ++ req.payload] =
          zs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
        zs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ zs, SentIn bytes p) ∧
        ∀ p ∈ zs, p.at.val ≤ s.now.val) ∧
      V.val = s.storage.val - evc.val ∧
      IpSpec.storageList (fun x => x.bytes.length)
          (m.record (conf s.config Q S F H) false [(octets a1.val).take e.val ++ req.payload]) +
        evc.val = IpSpec.storageList (fun x => x.bytes.length) m.sent + kept.val := by
    by_cases d : s.config.discover4 = true
    · obtain ⟨p, hp, pin, pat, pv6, pbytes⟩ := sent_prefix_spec bytes inst laws _ fin false s.now
      obtain ⟨r0, d', hpush, hholds, -⟩ := push_over_spec s.sent ys hys p
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := evc) evcle)
      have pos : 0 < H.val := by
        have := rel.valid.history (.inl d); simpa [conf] using this
      have rows := sent_push_rows bytes (2 * (conf s.config Q S F H).mdl) ys p H.val
      have row : sentRow bytes (2 * (conf s.config Q S F H).mdl) p =
          ⟨false, ((octets a1.val).take e.val ++ req.payload).take (IpSpec.quoteRoom false),
            m.now + 2 * (conf s.config Q S F H).mdl⟩ := by
        simp only [sentRow, pv6, pbytes, fbytes, pat, rel.now]
      have record : m.record (conf s.config Q S F H) false [(octets a1.val).take e.val ++ req.payload] =
          ((ys ++ [p]).drop (ys.length + 1 - H.val)).map
            (sentRow bytes (2 * (conf s.config Q S F H).mdl)) := by
        rw [rows, row]
        simp [IpSpec.Machine.record, conf, d, hmys]
      refine ⟨d', v, ?_, ⟨_, hholds, record, ?_, ?_, ?_⟩, by rw [hvv.1], ?_⟩
      · intro s1 h1 h2 h3
        have ge : ({ s1 with sent := d' } : engine.Ip B Q S F H).storage ≥ evc :=
          (UScalar.le_equiv _ _).mpr (by show evc.val ≤ s1.storage.val; rw [h3]; exact evcle)
        simp only [d, ↓reduceIte, h2, hp, bind_ok, h1, hpush, engine.Ip.release_storage, ge]
        have hv' : ({ s1 with sent := d' } : engine.Ip B Q S F H).storage - evc = ok v := by
          show s1.storage - evc = ok v; rw [h3]; exact hv
        simp only [hv', bind_ok]
        rfl
      · apply List.Pairwise.drop
        rw [List.pairwise_append]
        refine ⟨ordered, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb, pat]
        exact before a ha
      · intro q hq
        rcases List.mem_append.mp (List.mem_of_mem_drop hq) with hq | hq
        · exact sin q hq
        · rw [List.mem_singleton.mp hq]; exact pin
      · intro q hq
        rcases List.mem_append.mp (List.mem_of_mem_drop hq) with hq | hq
        · exact before q hq
        · rw [List.mem_singleton.mp hq, pat]
      · rw [record, hevcv, hkv]
        simp only [d, true_and, ↓reduceIte]
        rw [sent_push_storage bytes _ ys p H.val pos ysH, hmys, pbytes, fbytes]
    · have off : (conf s.config Q S F H).discover4 = false := by simpa [conf] using d
      have kz : kept.val = 0 := by rw [hkv]; simp [d]
      have ez : evc.val = 0 := by rw [hevcv]; simp [d]
      refine ⟨s.sent, s.storage, ?_, ⟨ys, hys, ?_, ordered, sin, before⟩, by omega, ?_⟩
      · intro s1 h1 h2 h3
        simp only [d, Bool.false_eq_true, ↓reduceIte]
        rw [← h1, ← h3]
      · rw [← hmys]; simp [IpSpec.Machine.record, off]
      · simp [IpSpec.Machine.record, off, kz, ez]
  -- The transmit queue and the identification history.
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨i13, hi13, hi13v⟩ := QueueProofs.len_spec s.transmitted txs htx
  obtain ⟨b1, hb1⟩ := recent_full_ok bytes inst s m rel
  -- The charge: one frame row, the history kept, the route row, no Identification.
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n6) (by scalar_tac))
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (U64.add_spec (x := i7) (y := kept) (by scalar_tac))
  obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec (U64.add_spec (x := evc) (y := 0#u64) (by scalar_tac))
  have i12v : i12.val = evc.val := by rw [hi12v]; simp
  have room := rel.room
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  have dfP : FictionetSpec.Ip.v4DF ((octets a1.val).take e.val ++ req.payload) = true := by
    rw [emits.2.2.2.2.2.1, rdf]
  have fview : frame bytes (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) =
      ⟨addr next, (octets a1.val).take e.val ++ req.payload⟩ := by
    show (⟨addr next, frameBytes bytes _⟩ : IpSpec.Frame) = _
    rw [fbytes]
  have hfa := fits_after_spec inst s
  have i8v : i8.val = 1 + (4 + (e.val + req.payload.length)) + kept.val := by
    rw [hi8v, hi7v, n6v]; rfl
  have st := IpSpec.sent4_storage_sum (conf s.config Q S F H) m req
    ((octets a1.val).take e.val ++ req.payload) (addr next)
    (m.routes ++ (added.map route).toList)
  rw [IpSpec.remember_df dfP, rel.storage, nlen, plen] at st
  have txQ : txs.length ≤ Q.val := htx.2.1
  have fitsOf : ∀ rs : List IpSpec.Route, rs.length ≤ H.val →
      (m.sent4 (conf s.config Q S F H) req ((octets a1.val).take e.val ++ req.payload)
        (addr next) rs).storage ≤ s.config.state_budget.val →
      txs.length < Q.val →
      (m.sent4 (conf s.config Q S F H) req ((octets a1.val).take e.val ++ req.payload)
        (addr next) rs).Fits (conf s.config Q S F H) := by
    intro rs rl sb tl
    obtain ⟨_, f2, _, f4, f5, f6, f7, f8, _, f10⟩ := rel.fits
    refine ⟨sb, f2, ?_, f4, f5, f6, ?_, f8, rl, f10⟩
    · show (m.transmitted ++ [_]).length ≤ Q.val
      rw [List.length_append, hmtx, List.length_map]; simp; omega
    · show (IpSpec.remember _ m req _).length ≤ _
      rw [IpSpec.remember_df dfP]; exact f7
  rcases added with _ | r
  · -- No route row is added.
    obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (U64.add_spec (x := i8) (y := 0#u64) (by scalar_tac))
    obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i10) (y := 0#u64)
      (by simp at hi10v; scalar_tac))
    have chv : charge.val = 1 + (4 + (e.val + req.payload.length)) + kept.val := by
      simp at hi10v hchv; rw [hchv, hi10v, i8v]
    simp only [Option.map_none, Option.toList_none, List.append_nil] at st nh
    have stv : (m.sent4 (conf s.config Q S F H) req ((octets a1.val).take e.val ++ req.payload)
        (addr next) m.routes).storage + evc.val = s.storage.val + charge.val := by omega
    have fa := hfa charge i12 (by rw [i12v]; exact evcle) room
    by_cases fit : s.storage.val - i12.val + charge.val ≤ s.config.state_budget.val
    · by_cases qfull : i13 ≥ Q
      · have qv : Q.val ≤ txs.length := by have := (UScalar.le_equiv _ _).mp qfull; omega
        refine ⟨false, s, _, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
        · unfold send.Ip.transmit
          simp only [ho, bind_ok]
          simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
            bind_ok, Bool.false_eq_true, ↓reduceIte]
          simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, hi10,
            hch, hi12, fa, fit, hi13, qfull, df, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
            decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, every _ _ nh fun fits => ?_⟩
          have := fits.2.2.1
          simp only [IpSpec.Machine.sent4, List.length_append, hmtx, List.length_map,
            List.length_singleton, conf] at this
          omega
      · have qlt : txs.length < Q.val := by
          have : ¬ Q.val ≤ i13.val := fun g => qfull ((UScalar.le_equiv _ _).mpr g)
          omega
        obtain ⟨r0, q, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx
          (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body)
        rcases cases with ⟨_, rfl, hq⟩ | ⟨ge, -, -⟩
        swap; · omega
        have small : V.val + charge.val ≤ s.config.state_budget.val := by rw [hV]; omega
        obtain ⟨i14, hi14, hi14v⟩ := ok_of_spec (U64.add_spec (x := V) (y := charge)
          (by have hb := s.config.state_budget.hBounds; clear * - small hb; scalar_tac))
        have fitS := fitsOf m.routes (by rw [hmxs, List.length_map]; exact hxs.2.1)
          (by show _ ≤ _; omega) qlt
        refine ⟨true, { s with sent := D, storage := i14, transmitted := q }, _, ?_, rfl,
          HandlesStep.of_same rfl rfl rfl rfl, emits, ident, ?_⟩
        · unfold send.Ip.transmit
          simp only [ho, bind_ok]
          simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
            bind_ok, Bool.false_eq_true, ↓reduceIte]
          simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, hi10,
            hch, hi12, fa, fit, hi13, qfull, df, hb1, hist s rfl rfl rfl, hpush, hi14, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
            decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
        · simp only [↓reduceIte]
          refine ⟨addr next, m.routes, nh, fitS, ?_⟩
          exact sent4_rel bytes s m rel req _ next m.routes nh dfP s.routes D q i14
            ⟨xs, hxs, hmxs⟩ hD
            ⟨txs ++ [engine.Frame.mk next a1 (UScalar.cast .U8 i3) body], hq,
              by rw [hmtx, List.map_append, List.map_singleton, fview], by
                intro f hf
                rcases List.mem_append.mp hf with hf | hf
                · exact txin f hf
                · rw [List.mem_singleton.mp hf]; exact fin⟩
            (by rw [hi14v]; omega) fitS
    · refine ⟨false, s, _, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
      · unfold send.Ip.transmit
        simp only [ho, bind_ok]
        simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
          bind_ok, Bool.false_eq_true, ↓reduceIte]
        simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, hi10,
          hch, hi12, fa, fit, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
          decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, every _ _ nh fun fits => ?_⟩
        have := fits.1
        have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
        omega
  · -- A route row for the destination is added.
    obtain ⟨rdst, nxt⟩ := nadd r rfl
    obtain ⟨o1, ho1, ho1v⟩ := octets_addr r.destination
    obtain ⟨o2, ho2, ho2v⟩ := octets_addr r.gateway
    have l1 : (addr r.destination).length = 4 := by rw [rdst, hd]; rfl
    have l2 : (addr r.gateway).length = 4 := by rw [nxt]; exact nlen
    obtain ⟨i11, hi11, hi11v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := o1) (by scalar_tac))
    obtain ⟨i9, hi9, hi9v⟩ := ok_of_spec (U64.add_spec (x := i11) (y := o2) (by scalar_tac))
    have i9v : i9.val = 1 + (4 + 4) := by rw [hi9v, hi11v, ho1v, ho2v, l1, l2]; rfl
    obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (U64.add_spec (x := i8) (y := i9) (by scalar_tac))
    obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i10) (y := 0#u64)
      (by scalar_tac))
    have chv : charge.val = 1 + (4 + (e.val + req.payload.length)) + kept.val + 9 := by
      simp at hchv; rw [hchv, hi10v, i8v, i9v]
    have rcost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
        (m.routes ++ [route r]) =
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes + 9 := by
      rw [IpSpec.storageList_append_one]
      show _ + (1 + ((addr r.destination).length + (addr r.gateway).length)) = _
      rw [l1, l2]
    simp only [Option.map_some, Option.toList_some] at st nh
    rw [rcost] at st
    have stv : (m.sent4 (conf s.config Q S F H) req ((octets a1.val).take e.val ++ req.payload)
        (addr next) (m.routes ++ [route r])).storage + evc.val =
        s.storage.val + charge.val := by omega
    have fa := hfa charge i12 (by rw [i12v]; exact evcle) room
    have xsH : xs.length ≤ H.val := hxs.2.1
    have lenR : s.routes.len.val = xs.length := hxs.1
    have isFull : s.routes.is_full = ok (decide (s.routes.len ≥ H)) := rfl
    by_cases fit : s.storage.val - i12.val + charge.val ≤ s.config.state_budget.val
    · by_cases qfull : i13 ≥ Q
      · have qv : Q.val ≤ txs.length := by have := (UScalar.le_equiv _ _).mp qfull; omega
        refine ⟨false, s, _, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
        · unfold send.Ip.transmit
          simp only [ho, bind_ok]
          simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
            bind_ok, Bool.false_eq_true, ↓reduceIte]
          simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, ho1,
            hi11, ho2, hi9, hi10, hch, hi12, fa, fit, hi13, qfull, df, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
            decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨trivial, every _ _ nh fun fits => ?_⟩
          have := fits.2.2.1
          simp only [IpSpec.Machine.sent4, List.length_append, hmtx, List.length_map,
            List.length_singleton, conf] at this
          omega
      · have qlt : txs.length < Q.val := by
          have : ¬ Q.val ≤ i13.val := fun g => qfull ((UScalar.le_equiv _ _).mpr g)
          omega
        by_cases rfull : s.routes.len ≥ H
        · have rv : H.val ≤ xs.length := by have := (UScalar.le_equiv _ _).mp rfull; omega
          refine ⟨false, s, _, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
          · unfold send.Ip.transmit
            simp only [ho, bind_ok]
            simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
              bind_ok, Bool.false_eq_true, ↓reduceIte]
            simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, ho1,
              hi11, ho2, hi9, hi10, hch, hi12, fa, fit, hi13, qfull, df, hb1, isFull, rfull, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
              decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, every _ _ nh fun fits => ?_⟩
            have := fits.2.2.2.2.2.2.2.2.1
            simp only [IpSpec.Machine.sent4, List.length_append, hmxs, List.length_map,
              List.length_singleton, conf] at this
            omega
        · have rlt : xs.length < H.val := by
            have : ¬ H.val ≤ s.routes.len.val := fun g => rfull ((UScalar.le_equiv _ _).mpr g)
            omega
          obtain ⟨r1, hr1, hr1h⟩ := rows_push_spec hxs rlt r
          obtain ⟨r0, q, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx
            (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body)
          rcases cases with ⟨_, rfl, hq⟩ | ⟨ge, -, -⟩
          swap; · omega
          have small : V.val + charge.val ≤ s.config.state_budget.val := by rw [hV]; omega
          obtain ⟨i14, hi14, hi14v⟩ := ok_of_spec (U64.add_spec (x := V) (y := charge)
            (by have hb := s.config.state_budget.hBounds; clear * - small hb; scalar_tac))
          have fitS := fitsOf (m.routes ++ [route r])
            (by rw [List.length_append, hmxs, List.length_map]; simp; omega)
            (by show _ ≤ _; omega) qlt
          refine ⟨true, { s with routes := r1, sent := D, storage := i14, transmitted := q }, _, ?_,
            rfl, HandlesStep.of_same rfl rfl rfl rfl, emits, ident, ?_⟩
          · unfold send.Ip.transmit
            simp only [ho, bind_ok]
            simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
              bind_ok, Bool.false_eq_true, ↓reduceIte]
            simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, ho1,
              hi11, ho2, hi9, hi10, hch, hi12, fa, fit, hi13, qfull, df, hb1, isFull, rfull, hr1,
              hist { s with routes := r1 } rfl rfl rfl, hpush, hi14, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
              decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
          · simp only [↓reduceIte]
            refine ⟨addr next, m.routes ++ [route r], nh, fitS, ?_⟩
            exact sent4_rel bytes s m rel req _ next (m.routes ++ [route r]) nh dfP r1 D q i14
              ⟨xs ++ [r], hr1h, by rw [hmxs, List.map_append, List.map_singleton]⟩ hD
              ⟨txs ++ [engine.Frame.mk next a1 (UScalar.cast .U8 i3) body], hq,
                by rw [hmtx, List.map_append, List.map_singleton, fview], by
                  intro f hf
                  rcases List.mem_append.mp hf with hf | hf
                  · exact txin f hf
                  · rw [List.mem_singleton.mp hf]; exact fin⟩
              (by rw [hi14v]; omega) fitS
    · refine ⟨false, s, _, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
      · unfold send.Ip.transmit
        simp only [ho, bind_ok]
        simp only [hd, is_v6_spec, isV6, hn, lift, hbl, hw, hi5, hevc, hi12, hi13, hb1, df,
          bind_ok, Bool.false_eq_true, ↓reduceIte]
        simp [hi3, hk, hi5, hevc, hn6, hi7, hi8, ho1,
          hi11, ho2, hi9, hi10, hch, hi12, fa, fit, bind_ok, not_false_eq_true, not_true_eq_false, decide_true,
          decide_false, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, every _ _ nh fun fits => ?_⟩
        have := fits.1
        have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
        omega

end Transmit4

end IpRust

#print axioms IpRust.sent_push_storage
#print axioms IpRust.sent_push_rows
#print axioms IpRust.recent_full_ok
#print axioms IpRust.sent4_rel
#print axioms IpRust.transmit4_spec
