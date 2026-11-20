import IpRustCommit
import IpRustWriteHead
import IpRustPortUnreachable

/-! # Queueing a whole IPv4 datagram

`transmit4_spec`: `send.Ip.transmit` on an IPv4 head, no ICMP header and
nothing freed, under `Rel` and, for a datagram that may be fragmented, an
Identification not in use for its tuple with the stream's draws left. It
writes the datagram `Emits4` asks for (`frame_of4_spec`, over
`write_head4_spec`). When it returns true the spec's `Transition.send4`
successor for that datagram, the engine's next hop and route cache
(`NextHop`), fits and is related to the new engine state (`Machine.sent4`):
a datagram with Don't Fragment set takes no Identification (RFC 6864 4.1,
`remember`); one without takes its Identification for one MDL (RFC 6864
4.3) and the stream moves on by the draws it took. When it returns false
the engine is unchanged and no successor of any choice fits: no datagram
`Emits4` admits with any next hop (`sent4_fits_iff`). The commit is
`IpRustCommit`'s, which the IPv6 send shares. -/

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

theorem cast_u8_small (n : Usize) (small : n.val < 256) : (UScalar.cast .U8 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by simpa using small)

theorem is_some_eq {α : Type} (o : Option α) : core.option.Option.is_some o = o.isSome := by
  cases o <;> rfl



/-- `frame_of` for an IPv4 head with no ICMP header: the frame for `next`
holds the datagram `Emits4` asks for, with the head's Identification. -/
theorem frame_of4_spec (inst : core.convert.AsRef B (Slice U8)) (next : fictionet_core.net.header.Address)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (now : U64)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (m : IpSpec.Machine) (req : IpSpec.Send) (hnow : m.now = now.val)
    (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment)
    (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload = held bytes body)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535) :
    ∃ fr, send.frame_of inst next h body none now = ok fr ∧ FrameIn bytes fr ∧
      fr.next_hop = next ∧ IpSpec.Emits4 m req (frameBytes bytes fr) ∧
      FictionetSpec.Ip.v4Identification (frameBytes bytes fr) = h.id.val := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst body hb
  have nv : n.val = req.payload.length := by rw [hnv, hbody]
  have hc : (UScalar.cast .Usize n).val = n.val := cast_usize_small n (by omega)
  obtain ⟨blen, hbl, hblv⟩ := ok_of_spec (Usize.add_spec (x := 0#usize)
    (y := UScalar.cast .Usize n) (by rw [hc]; scalar_tac))
  have blenv : blen.val = req.payload.length := by rw [hblv, hc, nv]; simp
  obtain ⟨e, a1, hw, ev, emits, ident⟩ := write_head4_spec (Array.repeat 72#usize 0#u8) h blen
    now src dst hs hd len40 m req hnow rs rd rtos rproto rdf rttl ropt sender
    blenv.symm (by rw [blenv]; exact total)
  have ol : req.options.length ≤ 40 := by
    rw [ropt]; simp only [octets, List.length_map, List.length_take]; omega
  have e60 : e.val ≤ 60 := by omega
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 0#usize) (by scalar_tac))
  have i3v : i3.val = e.val := by rw [hi3v]; simp
  have i4v : (UScalar.cast .U8 i3).val = e.val := by rw [cast_u8_small i3 (by omega), i3v]
  have fbytes : frameBytes bytes (engine.Frame.mk next a1 (UScalar.cast .U8 i3) body) =
      (octets a1.val).take e.val ++ req.payload := by
    show octets (a1.val.take (UScalar.cast .U8 i3).val) ++ held bytes body = _
    rw [i4v, hbody]; simp only [octets, List.map_take]
  refine ⟨engine.Frame.mk next a1 (UScalar.cast .U8 i3) body, ?_,
    ⟨by show (UScalar.cast .U8 i3).val ≤ 72; omega, hb⟩, rfl, by rw [fbytes]; exact emits,
    by rw [fbytes]; exact ident⟩
  simp [send.frame_of, hn, lift, hbl, hw, hi3]

/-- The IPv4 history after a send of the datagram `P` from frame `fr`:
with discovery on, `keep_sent` and the oldest charge `evc` as the spec's
`record`; off, unchanged. `hist` gives the engine's `sent` after, `D`. -/
theorem kept4_record {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (fr : engine.Frame B) (fin : FrameIn bytes fr) (kept evc : U64)
    (hkv : kept.val = if s.config.discover4 = true then
      1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom false)).length else 0)
    (hevcv : ∀ ys, DequeProofs.Holds s.sent ys → evc.val =
      if s.config.discover4 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0) :
    ∃ D : fictionet_core.deque.Deque (engine.Sent B) H,
      (∀ s1 : engine.Ip B Q S F H, s1.sent = s.sent → s1.now = s.now →
        (if s.config.discover4 = true then send.Ip.keep_sent inst s1 fr false else ok s1) =
          ok { s1 with sent := D }) ∧
      (∃ zs, DequeProofs.Holds D zs ∧
        m.record (conf s.config Q S F H) false [frameBytes bytes fr] =
          zs.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
        zs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ zs, SentIn bytes p) ∧
        ∀ p ∈ zs, p.at.val ≤ s.now.val) ∧
      IpSpec.storageList (fun x => x.bytes.length)
          (m.record (conf s.config Q S F H) false [frameBytes bytes fr]) + evc.val =
        IpSpec.storageList (fun x => x.bytes.length) m.sent + kept.val := by
  obtain ⟨ys, hys, hmys, ordered, sin, before⟩ := rel.sent
  have ysH : ys.length ≤ H.val := hys.2.1
  have evv := hevcv ys hys
  by_cases d : s.config.discover4 = true
  · obtain ⟨p, hp, pin, pat, pv6, pbytes⟩ := sent_prefix_spec bytes inst laws fr fin false s.now
    obtain ⟨r0, D, hpush, hholds, -⟩ := push_over_spec s.sent ys hys p
    have pos : 0 < H.val := by
      have := rel.valid.history (.inl d); simpa [conf] using this
    have rows := sent_push_rows bytes (2 * (conf s.config Q S F H).mdl) ys p H.val
    have row : sentRow bytes (2 * (conf s.config Q S F H).mdl) p =
        ⟨false, (frameBytes bytes fr).take (IpSpec.quoteRoom false),
          m.now + 2 * (conf s.config Q S F H).mdl⟩ := by
      simp only [sentRow, pv6, pbytes, pat, rel.now]
    have record : m.record (conf s.config Q S F H) false [frameBytes bytes fr] =
        ((ys ++ [p]).drop (ys.length + 1 - H.val)).map
          (sentRow bytes (2 * (conf s.config Q S F H).mdl)) := by
      rw [rows, row]
      simp [IpSpec.Machine.record, conf, d, hmys]
    refine ⟨D, ?_, ⟨_, hholds, record, ?_, ?_, ?_⟩, ?_⟩
    · intro s1 h1 h2
      simp [send.Ip.keep_sent, d, h1, h2, hp, hpush]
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
    · rw [record, evv, hkv]
      simp only [d, true_and, ↓reduceIte]
      rw [sent_push_storage bytes _ ys p H.val pos ysH, hmys, pbytes]
  · have off : (conf s.config Q S F H).discover4 = false := by simpa [conf] using d
    refine ⟨s.sent, ?_, ⟨ys, hys, ?_, ordered, sin, before⟩, ?_⟩
    · intro s1 h1 h2
      simp only [d, Bool.false_eq_true, ↓reduceIte]
      rw [← h1]
    · rw [← hmys]; simp [IpSpec.Machine.record, off]
    · rw [evv, hkv]; simp [IpSpec.Machine.record, off, d]


set_option maxHeartbeats 4000000 in
/-- `transmit` for a whole IPv4 datagram, no ICMP header and nothing freed:
the datagram written is the one `Emits4` asks for; taken, the spec's
`sent4` successor through the engine's next hop fits and is related, and
the stream has moved on by the draws of a non-atomic datagram's
Identification; refused, the engine is unchanged and no successor of any
datagram `Emits4` admits through any next hop fits. A datagram that may be
fragmented needs its Identification free for the tuple
(`IpSpec.IdTaken`, RFC 6864 4.3) and the stream's draws left. -/
theorem transmit4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (req : IpSpec.Send) (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment) (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload = held bytes body)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535)
    (fresh : h.dont_fragment = false → IpSpec.IdTaken m req h.id.val = false ∧
      (EntropyProofs.view s.ids).pos + 4 * h.draws.val ≤ EntropySpec.keystreamLength) :
    ∃ r s' P, send.Ip.transmit inst s h body none 0#u64 = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧ IpSpec.Emits4 m req P ∧
      FictionetSpec.Ip.v4Identification P = h.id.val ∧
      if r = true then
        ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination
            req.tos hop routes ∧
          (m.sent4 (conf s.config Q S F H) req P hop routes).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m.sent4 (conf s.config Q S F H) req P hop routes) ∧
          EntropyProofs.view s'.ids = (if h.dont_fragment then EntropyProofs.view s.ids
            else (EntropyProofs.view s.ids).skip (4 * h.draws.val))
      else s' = s ∧ ∀ P' hop routes, IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop routes →
        ¬ (m.sent4 (conf s.config Q S F H) req P' hop routes).Fits (conf s.config Q S F H) := by
  have frameFor := fun next => frame_of4_spec bytes inst.coreconvertAsRefSelfSliceU8Inst next h
    body hb s.now src dst hs hd len40 m req rel.now rs rd rtos rproto rdf rttl ropt sender hbody
    total
  obtain ⟨fr0, -, -, -, emits0, ident0⟩ := frameFor h.destination
  -- The refusal for any datagram, from the refusal for one.
  have d4 : req.destination.length = 4 := by rw [rd]; simp [a4, FictionetSpec.Ip.natBytes]
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) false, g.length = 4 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config false a am]; rfl
  have every : ∀ P hop routes, IpSpec.Emits4 m req P →
      IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos hop
        routes →
      ¬ (m.sent4 (conf s.config Q S F H) req P hop routes).Fits (conf s.config Q S F H) →
      ∀ P' hop' routes', IpSpec.Emits4 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
          hop' routes' →
        ¬ (m.sent4 (conf s.config Q S F H) req P' hop' routes').Fits (conf s.config Q S F H) :=
    fun P hop routes e nh no P' hop' routes' e' nh' fits' =>
      no ((IpSpec.sent4_fits_iff d4 rel.routeFamily defaults e e' nh nh').mpr fits')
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
      emits0, ident0, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ nh => (hop (routable_of_nextHop nh)).elim⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr next).length = 4 := by rw [length_addr, nfam]; rfl
  -- The frame.
  obtain ⟨fr, hfr, fin, fnext, emits, ident⟩ := frameFor next
  generalize hP : frameBytes bytes fr = P at emits ident
  have fview : frame bytes fr = ⟨addr next, P⟩ := by
    show (⟨addr fr.next_hop, frameBytes bytes fr⟩ : IpSpec.Frame) = _
    rw [fnext, hP]
  have plen : P.length = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length := by
    have := emits.1; omega
  obtain ⟨n6, hn6, hn6v⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
    (by rw [fview]; show (addr next).length + P.length < 2 ^ 64; rw [nlen, plen]; omega)
  have n6v : n6.val = 4 + P.length := by
    rw [hn6v, fview]; show (addr next).length + P.length = _; rw [nlen]
  -- The Identification the datagram takes.
  have dfP : FictionetSpec.Ip.v4DF P = h.dont_fragment := by rw [emits.2.2.2.2.2.1, rdf]
  obtain ⟨kk, hkk⟩ : ∃ kk : Option engine.Key,
      kk = if h.dont_fragment then none else some (.V4 src dst h.protocol h.id) := ⟨_, rfl⟩
  have hkey : send.taken_key h = ok kk := by
    rw [taken_key_spec, hkk]; simp only [hs, hd]
  obtain ⟨kc, hkc, hkcv⟩ := key_charge_spec kk
  have remembered : IpSpec.remember (conf s.config Q S F H) m req P =
      m.recent ++ (kk.map (fun k => (key k, m.now + (conf s.config Q S F H).mdl))).toList := by
    unfold IpSpec.remember
    rw [dfP]
    cases hdf : h.dont_fragment
    · simp only [hkk, hdf, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.toList_some,
        key, rs, rd, rproto, ident]
    · simp [hkk, hdf]
  have recCost : IpSpec.storageList (fun e => e.1.storage)
      (IpSpec.remember (conf s.config Q S F H) m req P) =
      IpSpec.storageList (fun e => e.1.storage) m.recent + kc.val := by
    rw [remembered, hkcv]
    rcases kk with _ | k
    · simp
    · simp [IpSpec.storageList_append_one]
  -- What the history keeps and frees.
  obtain ⟨kept, hk, hkv⟩ : ∃ kept : U64,
      (if s.config.discover4 = true then
        send.kept_charge inst.coreconvertAsRefSelfSliceU8Inst fr false else ok 0#u64) = ok kept ∧
      kept.val = if s.config.discover4 = true then
        1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom false)).length else 0 := by
    by_cases d : s.config.discover4 = true
    · obtain ⟨c, hc, hcv⟩ := kept_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
        false
      exact ⟨c, by simp only [d, ↓reduceIte, hc], by simp only [d, ↓reduceIte, hcv]⟩
    · exact ⟨0#u64, by simp only [d, Bool.false_eq_true, ↓reduceIte],
        by simp only [d, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  have keptSmall : kept.val ≤ 549 := by
    rw [hkv]; split
    · simp only [List.length_take, IpSpec.quoteRoom, Bool.false_eq_true, ↓reduceIte]; omega
    · omega
  obtain ⟨ys, hys, hmys, -, -, -⟩ := rel.sent
  obtain ⟨ys', hys', -, c, hc, hcv⟩ := oldest_sent_charge_spec bytes inst s m rel
  have same := DequeProofs.holds_unique s.sent ys ys' hys hys'
  subst same
  replace hcv : c.val = (ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0 := by
    rw [hcv]; clear hys hmys hys'; cases ys <;> rfl
  obtain ⟨i5, hi5, hi5v⟩ := DequeProofs.len_spec s.sent ys hys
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
    · cases ys with
      | nil => simp
      | cons q rest =>
        rw [hmys, List.map_cons, IpSpec.storageList_cons] at sentStorage
        simp only [sentRow] at sentStorage
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    · omega
  obtain ⟨D, hist, hD, hcost⟩ := kept4_record bytes inst laws s m rel fr fin kept evc hkv
    (fun ys2 h2 => by rw [DequeProofs.holds_unique s.sent ys2 ys h2 hys]; exact hevcv)
  rw [hP] at hD hcost
  -- The charge.
  obtain ⟨rc, hrc, hrcv⟩ := route_charge_spec added
  have rcle : rc.val ≤ 33 := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  have kcle : kc.val ≤ 9 := by
    rw [hkcv, hkk]; split
    · simp
    · simp [key, IpSpec.Key.storage, length_a4]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n6) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := kept) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := i3) (y := rc) (by scalar_tac))
  obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i4) (y := kc) (by scalar_tac))
  obtain ⟨rel0, hrel0, hrel0v⟩ := ok_of_spec (U64.add_spec (x := evc) (y := 0#u64) (by scalar_tac))
  have rel0v : rel0.val = evc.val := by rw [hrel0v]; simp
  have chv : charge.val = 1 + (4 + P.length) + kept.val + rc.val + kc.val := by
    have one : (1#u64 : U64).val = 1 := rfl
    omega
  -- The spec successor's storage.
  have routesCost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
      (m.routes ++ (added.map route).toList) =
      IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes + rc.val := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp [IpSpec.storageList_append_one]
  have st := IpSpec.sent4_storage_sum (conf s.config Q S F H) m req P (addr next)
    (m.routes ++ (added.map route).toList)
  rw [recCost, routesCost, rel.storage, nlen] at st
  have stv : (m.sent4 (conf s.config Q S F H) req P (addr next)
      (m.routes ++ (added.map route).toList)).storage + evc.val = s.storage.val + charge.val := by
    omega
  -- The room the engine checks is the room the successor needs.
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨rxs, ⟨hrx, hcx⟩, hmr, -, -⟩ := rel.recent
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  have recLen : (IpSpec.remember (conf s.config Q S F H) m req P).length =
      m.recent.length + (if kk.isSome then 1 else 0) := by
    rw [remembered]; rcases kk with _ | k <;> simp
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have fitsIff : (m.sent4 (conf s.config Q S F H) req P (addr next)
      (m.routes ++ (added.map route).toList)).Fits (conf s.config Q S F H) ↔
      (s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
        m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
        (kk.isSome = true → m.recent.length < min H.val 65536) ∧
        (added.isSome = true → m.routes.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    rw [rel0v]
    constructor
    · rintro ⟨g1, -, g3, -, -, -, g7, -, g9, -⟩
      refine ⟨by rw [bv] at g1; omega, ?_, ?_, ?_⟩
      · simp only [IpSpec.Machine.sent4, List.length_append, List.length_singleton] at g3
        show _ + 1 ≤ _; exact g3
      · intro some
        simp only [IpSpec.Machine.sent4, recLen, some, ↓reduceIte] at g7
        show _ < min H.val 65536; simp only [conf] at g7; omega
      · intro some
        simp only [IpSpec.Machine.sent4, List.length_append] at g9
        rcases added with _ | r
        · simp at some
        · simp only [Option.map_some, Option.toList_some, List.length_singleton, conf] at g9
          omega
    · rintro ⟨g1, g3, g7, g9⟩
      refine ⟨by rw [bv]; omega, f2, ?_, f4, f5, f6, ?_, f8, ?_, f10⟩
      · simp only [IpSpec.Machine.sent4, List.length_append, List.length_singleton]
        exact g3
      · simp only [IpSpec.Machine.sent4, recLen]
        split
        · have := g7 (by assumption); simp only [conf]; omega
        · simpa using f7
      · simp only [IpSpec.Machine.sent4, List.length_append]
        rcases added with _ | r
        · simpa using f9
        · have := g9 rfl; simp only [Option.map_some, Option.toList_some, List.length_singleton,
            conf]; omega
  have hroom := room_for_spec bytes inst s m rel charge rel0 1#u64 kk.isSome added.isSome
    (by rw [rel0v]; exact evcle)
  by_cases room : s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
      m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
      (kk.isSome = true → m.recent.length < min H.val 65536) ∧
      (added.isSome = true → m.routes.length < H.val)
  · -- Taken.
    have fitS := fitsIff.mpr room
    obtain ⟨r1, r2, r3, r4⟩ := room
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 kk.isSome added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst s xs hxs added (fun sm => by
      have := r4 sm; rw [hmxs, List.length_map] at this; exact this)
    obtain ⟨rcq, uq, ids', htake, hrcq, hinv, hview⟩ := take_id_spec inst
      { s with routes := rts } rxs hrx hcx kk h.draws
      (fun sm => by have := r3 sm; rw [hmr, List.length_map] at this; omega) rel.ids.1
      (fun sm => by
        cases hdf : h.dont_fragment
        · exact (fresh hdf).2
        · simp [hkk, hdf] at sm)
    obtain ⟨r0, q, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx fr
    rcases cases with ⟨_, rfl, hq⟩ | ⟨ge, -, -⟩
    swap; · rw [hmtx, List.length_map] at r2; simp at r2; omega
    obtain ⟨v, hv, hvv⟩ := account_spec inst
      { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids', sent := D, transmitted := q } rel0 charge
      (by show rel0.val ≤ s.storage.val; rw [rel0v]; exact evcle) r1
    refine ⟨true, { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids', sent := D,
                           transmitted := q, storage := v },
      P, ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, emits,
      ident, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, Bool.false_eq_true, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, hroom, hadd, htake,
        hist { s with routes := rts, recent := rcq, id_stamps := uq, ids := ids' } rfl rfl, hpush]
      simp [hv]
    · simp only [↓reduceIte]
      refine ⟨addr next, m.routes ++ (added.map route).toList, nh, fitS, ?_, ?_⟩
      · rw [sent4_sentOne, ← fview]
        have tr := taken_rows bytes s m rel rxs hrx kk
        refine sent_rel bytes s m rel false (frame bytes fr) _ _ rts rcq uq ids' D q v
          ⟨xs ++ added.toList, hrts, by rw [hmxs, List.map_append]; rcases added <;> rfl⟩
          (nh.routes_nodup rel.oneRoute) (nh.routes_family rel.routeFamily defaults)
          ⟨_, hrcq, by rw [remembered]; exact tr.1, tr.2.1, tr.2.2⟩
          ⟨hinv, by rw [hview]; split <;> exact rel.ids.2⟩
          (by rw [fview]; exact hD)
          ⟨txs ++ [fr], hq, by rw [hmtx, List.map_append, List.map_singleton], by
            intro f hf
            rcases List.mem_append.mp hf with hf | hf
            · exact txin f hf
            · rw [List.mem_singleton.mp hf]; exact fin⟩
          ?_ (by rw [fview, ← sent4_sentOne]; exact fitS)
        rw [fview, ← sent4_sentOne, hvv, rel0v]
        change _ = s.storage.val - evc.val + charge.val
        omega
      · rw [hview]
        cases hdf : h.dont_fragment <;> simp [hkk, hdf]
  · -- Refused.
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 kk.isSome added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false room)
    refine ⟨false, s, P, ?_, rfl, HandlesStep.refl s, emits, ident, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, Bool.false_eq_true, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, hroom]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, every P _ _ emits nh (fun f => room (fitsIff.mp f))⟩
end Transmit4

end IpRust

#print axioms IpRust.frame_of4_spec
#print axioms IpRust.kept4_record
#print axioms IpRust.transmit4_spec
