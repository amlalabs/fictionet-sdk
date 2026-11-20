import IpRustEmit4
import IpRustSend6
import IpRustSendFragments6
import IpRustDeadline

/-! # Sending the oldest waiting ICMP message (`emitIcmp`), IPv6 whole

An IPv6 message that fits EMTU_S whole goes as one packet: `transmit` with
the ICMP header after the IPv6 header (and the Jumbo Payload option when the
message passes 65,535 octets, RFC 2675 2), the message's charge released in
the same step (`Transition.emitIcmp6`). An ICMPv6 error spends 1000 of the
error send credit (RFC 4443 2.4(f), `IpSpec.Machine.errorSendCredit`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Whole6

variable {B : Type} (bytes : B → List U8)

/-- `frame_of` for an IPv6 head with the ICMP header `hdr`: the frame for
`next` holds the packet `Emits6` asks for of a request whose payload is the
ICMP header and the body. -/
theorem frame_of6_icmp_spec (inst : core.convert.AsRef B (Slice U8)) (next : fictionet_core.net.header.Address)
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (hdr : Array U8 8#usize)
    (now : U64) (src dst : U128) (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (m : IpSpec.Machine) (req : IpSpec.Send)
    (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val)
    (hext : h.ext6 = if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None)
    (hbody : req.payload = octets hdr.val ++ held bytes body)
    (size : IpSpec.sendPayloadLength6 req < 2 ^ 32)
    (supplied : 65535 < req.payload.length → req.protocol = 0 →
      suppliedJumbo6 req.payload = some req.payload.length) :
    ∃ fr, send.frame_of inst next h body (some hdr) now = ok fr ∧ FrameIn bytes fr ∧
      fr.next_hop = next ∧ IpSpec.Emits6 m req (frameBytes bytes fr) := by
  have L32 : req.payload.length < 2 ^ 32 := by
    have : req.payload.length ≤ IpSpec.sendPayloadLength6 req := by
      unfold IpSpec.sendPayloadLength6; omega
    omega
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst body hb
  have hdl : (octets hdr.val).length = 8 := by simp [octets, hdr.property]
  have plen : req.payload.length = 8 + n.val := by
    rw [hbody, List.length_append, hdl, hnv]
  have hc : (UScalar.cast .Usize n).val = n.val := cast_usize_small n (by omega)
  obtain ⟨blen, hbl, hblv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize)
    (y := UScalar.cast .Usize n) (by rw [hc]; scalar_tac))
  have blenv : blen.val = req.payload.length := by rw [hblv, hc, plen]; simp
  obtain ⟨e, a1, hw, e48, emits⟩ := write_head6_spec (Array.repeat 72#usize 0#u8) h blen now
    src dst hs hd m req rs rd rtos rproto rhop hext blenv.symm size supplied
  obtain ⟨a2, ha2, ha2v⟩ := frame_of_loop_spec hdr e (by omega) _ 0#usize a1 rfl (by simp)
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 8#usize) (by scalar_tac))
  have i3v : i3.val = e.val + 8 := by rw [hi3v]; simp
  have i4v : (UScalar.cast .U8 i3).val = e.val + 8 := by rw [cast_u8_small i3 (by omega), i3v]
  have fbytes : frameBytes bytes (engine.Frame.mk next a2 (UScalar.cast .U8 i3) body) =
      (octets a1.val).take e.val ++ req.payload := by
    show octets (a2.val.take (UScalar.cast .U8 i3).val) ++ held bytes body = _
    rw [i4v, frame_take a1 a2 hdr e.val (by omega) ha2v, hbody, List.append_assoc]
  refine ⟨engine.Frame.mk next a2 (UScalar.cast .U8 i3) body, ?_,
    ⟨by rw [i4v]; omega, hb⟩, rfl, by rw [fbytes]; exact emits⟩
  simp [send.frame_of, hn, lift, hbl, hw, ha2, hi3]

set_option maxHeartbeats 4000000 in
/-- `transmit` for a whole IPv6 ICMP message `o`, the head of the queue: the
ICMP header `hdr` and the message's data go out after the IPv6 header, with
the extension header a whole send of `req` takes, and the message's charge
`freed` is released in the same step. Taken, the spec's `emitIcmp6`
successor without its credit charge (`sentWhole6` from the state with the
head taken out) through the engine's next hop fits and, once the head is
popped, is related to the engine; the stream is unchanged (an IPv6 packet
sent whole takes no Identification). Refused, the engine is unchanged and
no successor of any packet `Emits6` admits through any next hop fits. -/
theorem transmit6_icmp_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs))
    (h : send.Head) (body : types.Held B) (hb : HeldIn bytes body) (hdr : Array U8 8#usize)
    (src dst : U128) (hs : h.source = .V6 src) (hd : h.destination = .V6 dst)
    (req : IpSpec.Send) (rs : req.source = a16 src) (rd : req.destination = a16 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rhop : req.hopLimit.getD m.hopLimit = h.hop_limit.val)
    (hext : h.ext6 = if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None)
    (hbody : req.payload = octets hdr.val ++ held bytes body)
    (size : IpSpec.sendPayloadLength6 req < 2 ^ 32)
    (supplied : 65535 < req.payload.length → req.protocol = 0 →
      suppliedJumbo6 req.payload = some req.payload.length)
    (freed : U64) (hfreed : freed.val = 1 + (outgoing bytes o).storage) :
    ∃ r s' P, send.Ip.transmit inst s h body (some hdr) freed = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧ s'.icmp = s.icmp ∧
      (s'.delivered = s.delivered ∧ s'.delivered_chain = s.delivered_chain ∧
        s'.serials = s.serials ∧ s'.next_serial = s.next_serial) ∧
      s'.error_send_credit = s.error_send_credit ∧ IpSpec.Emits6 m req P ∧
      if r = true then
        ∃ hop routes, IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination
            req.tos hop routes ∧
          (sentWhole6 (conf s.config Q S F H)
            ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) P hop
            routes).Fits (conf s.config Q S F H) ∧
          (∀ q, DequeProofs.Holds q xs → Rel bytes { s' with icmp := q }
            (sentWhole6 (conf s.config Q S F H)
              ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) P hop
              routes)) ∧
          s'.ids = s.ids
      else s' = s ∧ ∀ P' hop routes, IpSpec.Emits6 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop routes →
        ¬ (sentWhole6 (conf s.config Q S F H)
            ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) P' hop
            routes).Fits (conf s.config Q S F H) := by
  set m0 : IpSpec.Machine := { m with icmpTransmitted := xs.map (outgoing bytes) } with hm0
  obtain ⟨head, -⟩ := head_view bytes rel holds
  have st0 : m.storage = m0.storage + (1 + (outgoing bytes o).storage) :=
    storage_pop m (outgoing bytes o) (xs.map (outgoing bytes)) head
  have mst : m.storage = s.storage.val := rel.storage
  have frameFor := fun next => frame_of6_icmp_spec bytes inst.coreconvertAsRefSelfSliceU8Inst
    next h body hb hdr s.now src dst hs hd m req rs rd rtos rproto rhop hext hbody size supplied
  obtain ⟨fr0, -, -, -, emits0⟩ := frameFor h.destination
  -- The refusal for any packet, from the refusal for one.
  have d16 : req.destination.length = 16 := by rw [rd]; exact length_a16 dst
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) true, g.length = 16 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config true a am]; rfl
  have emits0' : ∀ P, IpSpec.Emits6 m req P → IpSpec.Emits6 m0 req P := fun P e => e
  have nh0 : ∀ hop rs, IpSpec.NextHop (conf s.config Q S F H) m true req.source
      req.destination req.tos hop rs → IpSpec.NextHop (conf s.config Q S F H) m0 true req.source
      req.destination req.tos hop rs := fun hop rs n => by
    cases n with
    | direct here => exact .direct here
    | cached _ c found => exact .cached _ c found
    | default _ c a u => exact .default _ c a u
  have every : ∀ P hop routes, IpSpec.Emits6 m req P →
      IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos hop
        routes →
      ¬ (sentWhole6 (conf s.config Q S F H) m0 P hop routes).Fits (conf s.config Q S F H) →
      ∀ P' hop' routes', IpSpec.Emits6 m req P' →
        IpSpec.NextHop (conf s.config Q S F H) m true req.source req.destination req.tos
          hop' routes' →
        ¬ (sentWhole6 (conf s.config Q S F H) m0 P' hop' routes').Fits (conf s.config Q S F H) :=
    fun P hop routes e nh no P' hop' routes' e' nh' fits' =>
      no ((sentWhole6_fits_iff (m := m0) d16 rel.routeFamily defaults (emits0' P e)
        (emits0' P' e') (nh0 _ _ nh) (nh0 _ _ nh')).mpr fits')
  -- The next hop.
  obtain ⟨on, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = true := by rw [hd]; rfl
  rw [src', dst', v6, ← rtos] at hop
  rcases on with _ | ⟨next, added⟩
  · -- No next hop: refused, and no next hop exists in the spec.
    refine ⟨false, s, _, by unfold send.Ip.transmit; rw [ho, bind_ok], rfl, HandlesStep.refl s,
      rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, emits0, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ nh => (hop (routable_of_nextHop nh)).elim⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr next).length = 16 := by rw [length_addr, nfam]; rfl
  -- The frame.
  obtain ⟨fr, hfr, fin, fnext, emits⟩ := frameFor next
  generalize hP : frameBytes bytes fr = P at emits
  have fview : frame bytes fr = ⟨addr next, P⟩ := by
    show (⟨addr fr.next_hop, frameBytes bytes fr⟩ : IpSpec.Frame) = _
    rw [fnext, hP]
  have plen : P.length = 40 + IpSpec.sendPayloadLength6 req := emits.1
  obtain ⟨n6, hn6, hn6v⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
    (by rw [fview]; show (addr next).length + P.length < 2 ^ 64; rw [nlen, plen]; omega)
  have n6v : n6.val = 16 + P.length := by
    rw [hn6v, fview]; show (addr next).length + P.length = _; rw [nlen]
  -- An IPv6 packet takes no Identification.
  have hkey : send.taken_key h = ok none := by
    rw [taken_key_spec]; simp only [hs, hd]
  have hkc : send.key_charge none = ok 0#u64 := rfl
  -- What the history keeps and frees.
  obtain ⟨kept, hk, hkv⟩ : ∃ kept : U64,
      (if s.config.discover6 = true then
        send.kept_charge inst.coreconvertAsRefSelfSliceU8Inst fr true else ok 0#u64) = ok kept ∧
      kept.val = if s.config.discover6 = true then
        1 + ((frameBytes bytes fr).take (IpSpec.quoteRoom true)).length else 0 := by
    by_cases d : s.config.discover6 = true
    · obtain ⟨c, hc, hcv⟩ := kept_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst fr fin
        true
      exact ⟨c, by simp only [d, ↓reduceIte, hc], by simp only [d, ↓reduceIte, hcv]⟩
    · exact ⟨0#u64, by simp only [d, Bool.false_eq_true, ↓reduceIte],
        by simp only [d, Bool.false_eq_true, ↓reduceIte]; rfl⟩
  have keptSmall : kept.val ≤ 1233 := by
    rw [hkv]; split
    · simp only [List.length_take, IpSpec.quoteRoom, ↓reduceIte]; omega
    · omega
  obtain ⟨ys, hys, hmys, -, -, -⟩ := rel.sent
  obtain ⟨ys', hys', -, c, hc, hcv⟩ := oldest_sent_charge_spec bytes inst s m rel
  have same := DequeProofs.holds_unique s.sent ys ys' hys hys'
  subst same
  replace hcv : c.val = (ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0 := by
    rw [hcv]; clear hys hmys hys'; cases ys <;> rfl
  obtain ⟨i5, hi5, hi5v⟩ := DequeProofs.len_spec s.sent ys hys
  obtain ⟨evc, hevc, hevcv⟩ : ∃ evc : U64,
      (if (s.config.discover6 && decide (i5 ≥ H)) = true then send.Ip.oldest_sent_charge inst s
        else ok 0#u64) = ok evc ∧
      evc.val = if s.config.discover6 = true ∧ H.val ≤ ys.length then
        ((ys.head?.map (fun q => 1 + (sentBytes bytes q).length)).getD 0) else 0 := by
    by_cases d : s.config.discover6 = true ∧ H.val ≤ ys.length
    · have ge : i5 ≥ H := (UScalar.le_equiv _ _).mpr (by omega)
      exact ⟨c, by simp [d.1, ge, hc], by rw [ite_yes d, hcv]⟩
    · refine ⟨0#u64, ?_, by rw [ite_no d]; rfl⟩
      by_cases d6 : s.config.discover6 = true
      · have : ¬ i5 ≥ H := fun g => d ⟨d6, by have := (UScalar.le_equiv _ _).mp g; omega⟩
        simp [d6, this]
      · simp [d6]
  have sentStorage : IpSpec.storageList (fun x => x.bytes.length) m0.sent ≤ m0.storage :=
    sent_le_storage m0
  have evcle : evc.val ≤ m0.storage := by
    rw [hevcv]; split
    · cases ys with
      | nil => simp
      | cons q rest =>
        have e : m0.sent = m.sent := rfl
        rw [e, hmys, List.map_cons, IpSpec.storageList_cons] at sentStorage
        simp only [sentRow] at sentStorage
        simp only [List.head?_cons, Option.map_some, Option.getD_some]
        omega
    · omega
  obtain ⟨D, hist, hD, hcost⟩ := kept6_record bytes inst laws s m rel fr fin kept evc hkv
    (fun ys2 h2 => by rw [DequeProofs.holds_unique s.sent ys2 ys h2 hys]; exact hevcv)
  rw [hP] at hD hcost
  -- The charge.
  obtain ⟨rc, hrc, hrcv⟩ := route_charge_spec added
  have rcle : rc.val ≤ 33 := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  have n6small : n6.val < 2 ^ 34 := by rw [n6v, plen]; omega
  have budget : s.config.state_budget.val < 2 ^ 64 := by scalar_tac
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n6) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := i2) (y := kept) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (U64.add_spec (x := i3) (y := rc) (by scalar_tac))
  obtain ⟨charge, hch, hchv⟩ := ok_of_spec (U64.add_spec (x := i4) (y := 0#u64) (by scalar_tac))
  obtain ⟨rel0, hrel0, hrel0v⟩ := ok_of_spec (U64.add_spec (x := evc) (y := freed) (by
    have : evc.val + freed.val ≤ s.storage.val := by rw [hfreed, ← mst, st0]; omega
    scalar_tac))
  have rel0v : rel0.val = evc.val + freed.val := hrel0v
  have chv : charge.val = 1 + (16 + P.length) + kept.val + rc.val := by
    have one : (1#u64 : U64).val = 1 := rfl
    have zero : (0#u64 : U64).val = 0 := rfl
    omega
  -- The spec successor's storage.
  have routesCost : IpSpec.storageList (fun r => r.destination.length + r.gateway.length)
      (m0.routes ++ (added.map route).toList) =
      IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m0.routes + rc.val := by
    rw [hrcv]; rcases added with _ | r
    · simp
    · simp [IpSpec.storageList_append_one]
  have st := sentWhole6_storage_sum (conf s.config Q S F H) m0 P (addr next)
    (m0.routes ++ (added.map route).toList)
  rw [routesCost, nlen] at st
  have hcost' : IpSpec.storageList (fun x => x.bytes.length)
      (m0.record (conf s.config Q S F H) true [P]) + evc.val =
      IpSpec.storageList (fun x => x.bytes.length) m0.sent + kept.val := hcost
  have stv : (sentWhole6 (conf s.config Q S F H) m0 P (addr next)
      (m0.routes ++ (added.map route).toList)).storage + rel0.val =
        s.storage.val + charge.val := by
    rw [rel0v, hfreed, chv, ← mst, st0]
    omega
  -- The room the engine checks is the room the successor needs.
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨rows, hrows, hmrows⟩ := rel.routes
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have le0 : rel0.val ≤ s.storage.val := by rw [rel0v, hfreed, ← mst, st0]; omega
  have fitsIff : (sentWhole6 (conf s.config Q S F H) m0 P (addr next)
      (m0.routes ++ (added.map route).toList)).Fits (conf s.config Q S F H) ↔
      (s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
        m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
        (false = true → m.recent.length < min H.val 65536) ∧
        (added.isSome = true → m.routes.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    have f4' : m0.icmpTransmitted.length ≤ (conf s.config Q S F H).outgoingRows := by
      show (xs.map (outgoing bytes)).length ≤ _
      rw [head, List.length_cons] at f4
      omega
    have t0l : m0.routes.length = m.routes.length := rfl
    constructor
    · rintro ⟨g1, -, g3, -, -, -, -, -, g9, -⟩
      refine ⟨by rw [bv] at g1; omega, ?_, by simp, ?_⟩
      · simp only [sentWhole6, List.length_append, List.length_singleton] at g3
        show _ + 1 ≤ _; exact g3
      · intro some
        simp only [sentWhole6, List.length_append] at g9
        rcases added with _ | r
        · simp at some
        · simp only [Option.map_some, Option.toList_some, List.length_singleton, conf] at g9
          omega
    · rintro ⟨g1, g3, -, g9⟩
      refine ⟨by rw [bv]; omega, f2, ?_, f4', f5, f6, f7, f8, ?_, f10⟩
      · simp only [sentWhole6, List.length_append, List.length_singleton]
        exact g3
      · simp only [sentWhole6, List.length_append]
        rcases added with _ | r
        · simpa using f9
        · have := g9 rfl; simp only [Option.map_some, Option.toList_some, List.length_singleton,
            conf]; omega
  have hroom := room_for_spec bytes inst s m rel charge rel0 1#u64 false added.isSome le0
  have tk : ∀ s1 : engine.Ip B Q S F H, send.Ip.take_id inst s1 none h.draws = ok s1 :=
    fun _ => rfl
  by_cases room : s.storage.val - rel0.val + charge.val ≤ s.config.state_budget.val ∧
      m.transmitted.length + (1#u64 : U64).val ≤ Q.val ∧
      (false = true → m.recent.length < min H.val 65536) ∧
      (added.isSome = true → m.routes.length < H.val)
  · -- Taken.
    have fitS := fitsIff.mpr room
    obtain ⟨r1, r2, r3, r4⟩ := room
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 false added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst s rows hrows added (fun sm => by
      have := r4 sm; rw [hmrows, List.length_map] at this; exact this)
    obtain ⟨r0, qq, hpush, cases⟩ := QueueProofs.push_spec s.transmitted txs htx fr
    rcases cases with ⟨_, rfl, htq⟩ | ⟨ge, -, -⟩
    swap; · rw [hmtx, List.length_map] at r2; simp at r2; omega
    obtain ⟨v, hv, hvv⟩ := account_spec inst
      { s with routes := rts, sent := D, transmitted := qq } rel0 charge le0 r1
    replace hvv : v.val = s.storage.val - rel0.val + charge.val := hvv
    refine ⟨true, { s with routes := rts, sent := D, transmitted := qq, storage := v },
      P, ?_, rfl, HandlesStep.of_same rfl rfl rfl rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, emits, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, Option.isSome_none, hroom,
        hadd, tk, hist { s with routes := rts } rfl rfl, hpush]
      simp [hv]
    · simp only [↓reduceIte]
      refine ⟨addr next, m.routes ++ (added.map route).toList, nh, fitS, ?_, trivial⟩
      intro q hq
      have wle : freed.val ≤ s.storage.val := by rw [hfreed, ← mst, st0]; omega
      obtain ⟨w, -, hwv⟩ := ok_of_spec (U64.sub_spec (x := s.storage) (y := freed) wle)
      have rel0' := pop_rel bytes rel holds q hq w (by rw [hwv.1, hfreed])
      rw [sentWhole6_sentOne, ← fview]
      refine sent_rel bytes { s with icmp := q, storage := w } m0 rel0' true (frame bytes fr)
        m0.recent (m.routes ++ (added.map route).toList) rts s.recent s.id_stamps s.ids D qq v
        ⟨rows ++ added.toList, hrts, by rw [hmrows, List.map_append]; rcases added <;> rfl⟩
        (nh.routes_nodup rel.oneRoute)
        (nh.routes_family rel.routeFamily (fun g mem => by simpa using defaults g mem))
        rel.recent rel.ids (by rw [fview]; exact hD)
        ⟨txs ++ [fr], htq, by
          show m.transmitted ++ [frame bytes fr] = _
          rw [hmtx, List.map_append, List.map_singleton], by
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact txin f hf
          · rw [List.mem_singleton.mp hf]; exact fin⟩
        ?_ (by rw [fview, ← sentWhole6_sentOne]; exact fitS)
      rw [fview, ← sentWhole6_sentOne, hvv]
      show (sentWhole6 (conf s.config Q S F H) m0 P (addr next)
        (m0.routes ++ (added.map route).toList)).storage = s.storage.val - rel0.val + charge.val
      omega
  · -- Refused.
    replace hroom : send.Ip.room_for inst s charge rel0 1#u64 false added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false room)
    refine ⟨false, s, P, ?_, rfl, HandlesStep.refl s, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, emits, ?_⟩
    · unfold send.Ip.transmit
      simp only [ho, bind_ok, is_v6_spec, v6, hfr, hkey, ↓reduceIte, hk, hi5,
        hevc, hn6, hi2, hi3, hrc, hi4, hkc, hch, hrel0, is_some_eq, Option.isSome_none, hroom,
        Bool.false_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, every P _ _ emits nh (fun f => room (fitsIff.mp f))⟩

end Whole6

end IpRust

namespace IpSpec

/-- The machine after an IPv6 message `o` leaves: an ICMPv6 error spends
1000 of the error send credit (`Transition.emitIcmp6`,
`emitIcmp6Fragments`, RFC 4443 2.4(f)); anything else leaves it. -/
def Machine.spendError6 (m : Machine) (o : IcmpOutgoing) : Machine :=
  { m with errorSendCredit := if o.error6 then m.errorSendCredit - 1000 else m.errorSendCredit }

/-- With a next hop for the IPv6 head `o` of the ICMP queue, every admitted
`emitIcmp` sends it, with some encoding of the message as the payload and,
for an ICMPv6 error, a whole error of send credit: whole, the packet
`Emits6` asks for within EMTU_S (`Transition.emitIcmp6`), or, marked to go
in fragments and too large to go whole, RFC 8200 4.5's fragments
(`Transition.emitIcmp6Fragments`). -/
theorem admitted_emit6 {cfg : Config} {m m' : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : m.icmpTransmitted = o :: rest) (v6 : o.ipv6 = true)
    (routable : ∃ hop rs, IcmpRoute cfg m o hop rs)
    (h : Admitted cfg m .emitIcmp m') :
    ∃ payload, IcmpEncoded o payload ∧ (o.error6 = true → 1000 ≤ m.errorSendCredit) ∧
      ((∃ P hop rs, Emits6 m (o.request payload) P ∧
          P.length ≤ emtuS6 cfg m o.source o.destination ∧
          NextHop cfg m true o.source o.destination o.tos hop rs ∧
          m' = (IpRust.sentWhole6 cfg ({ m with icmpTransmitted := rest } : Machine) P hop
            rs).spendError6 o ∧ m'.Fits cfg) ∨
        (o.fragment = true ∧ emtuS6 cfg m o.source o.destination < 40 + payload.length ∧
          ∃ id packets hop rs, Fragments6 cfg m (o.request payload) id packets ∧
            Planned6 cfg m (o.request payload) packets ∧
            NextHop cfg m true o.source o.destination o.tos hop rs ∧
            m' = (IpRust.sentFragments6 cfg ({ m with icmpTransmitted := rest } : Machine)
              (o.request payload) id packets hop rs).spendError6 o ∧ m'.Fits cfg)) := by
  cases h with
  | accept t room =>
    cases t with
    | emitIcmp4 o2 rest2 _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v6] at family
      cases family
    | emitIcmp4Fragments o2 rest2 _ _ _ hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v6] at family
      cases family
    | emitIcmp6 o2 rest2 payload P hop rs head2 _ encoded emits fits credit route =>
      rw [head] at head2
      cases head2
      have nh := route.1
      rw [v6] at nh
      exact ⟨payload, encoded, credit, .inl ⟨P, hop, rs, emits, fits, nh, rfl, room⟩⟩
    | emitIcmp6Fragments o2 rest2 payload packets id hop rs head2 _ encoded fragment large
        fragments planned credit route =>
      rw [head] at head2
      cases head2
      have nh := route.1
      rw [v6] at nh
      exact ⟨payload, encoded, credit, .inr ⟨fragment, large, id, packets, hop, rs, fragments,
        planned, nh, rfl, room⟩⟩
    | emitIcmpTooMany o2 rest2 payload hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v6] at family
      cases family
    | emitIcmpTooLarge o2 rest2 payload hop rs head2 family =>
      rw [head] at head2
      cases head2
      rw [v6] at family
      cases family
    | emitIcmpNoRoute o2 rest2 _ head2 _ missing =>
      rw [head] at head2
      cases head2
      exact absurd routable missing
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section Arms6

variable {B : Type} (bytes : B → List U8)

/-- The engine with the error send credit `c` is related to the spec state
with the same credit. -/
theorem rel_send_credit {Q S F H : Usize} {s : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) (c : U64) :
    Rel bytes { s with error_send_credit := c } { m with errorSendCredit := c.val } :=
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rfl
    sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
    icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots, recent := rel.recent
    sent := rel.sent, paths := rel.paths, routes := rel.routes, failed := rel.failed
    controls := rel.controls, errors := rel.errors, storage := rel.storage, fits := rel.fits
    distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
    pathFamily := rel.pathFamily, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
    freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
    ids := rel.ids, issued := rel.issued }

/-- The last step of `emit_icmp` once the message went (`transmit` or
`transmit_fragments6` took it): the head is popped and an ICMPv6 error
spends 1000 of the send credit. With the head popped (`dq`) and the
credit the encoding checked, the result is related to the spec's
`spendError6` successor. -/
theorem pop_spend6 {Q S F H : Usize} (s1 : engine.Ip B Q S F H) (m1 : IpSpec.Machine)
    (o : engine.IcmpOutgoing B)
    (dq : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (hpop : fictionet_core.deque.Deque.pop_front s1.icmp = ok (some o, dq))
    (r1 : Rel bytes { s1 with icmp := dq } m1)
    (credit : m1.errorSendCredit = s1.error_send_credit.val)
    (enough : (outgoing bytes o).error6 = true → 1000 ≤ s1.error_send_credit.val) :
    ∃ s2, (do
        let (_, d) ← fictionet_core.deque.Deque.pop_front s1.icmp
        if (outgoing bytes o).error6 then
          let i ← s1.error_send_credit - 1000#u64
          ok (true, { s1 with error_send_credit := i, icmp := d })
        else ok (true, { s1 with icmp := d })) = ok (true, s2) ∧
      s2.config = s1.config ∧ s2.delivered = s1.delivered ∧
      s2.delivered_chain = s1.delivered_chain ∧ s2.serials = s1.serials ∧
      s2.next_serial = s1.next_serial ∧
      Rel bytes s2 (m1.spendError6 (outgoing bytes o)) := by
  rw [hpop]
  simp only [bind_ok]
  cases e : (outgoing bytes o).error6
  · refine ⟨{ s1 with icmp := dq }, by simp, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have same : m1.spendError6 (outgoing bytes o) = { m1 with errorSendCredit := m1.errorSendCredit } := by
      simp [IpSpec.Machine.spendError6, e]
    rw [same]
    exact r1
  · have le := enough e
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.sub_spec (x := s1.error_send_credit) (y := 1000#u64)
      (by simpa using le))
    refine ⟨{ s1 with error_send_credit := i, icmp := dq }, by simp [hi], rfl, rfl, rfl, rfl, rfl,
      ?_⟩
    have same : m1.spendError6 (outgoing bytes o) = { m1 with errorSendCredit := i.val } := by
      simp only [IpSpec.Machine.spendError6, e, ↓reduceIte, credit]
      rw [hiv.1]; rfl
    rw [same]
    exact rel_send_credit bytes r1 i

/-- `goes_whole6` on an IPv6 message: whether the packet of `size` ICMP
octets, with a Jumbo header past 65,535 (RFC 2675 2), fits EMTU_S
(`Transition.emitIcmp6`'s `fits`). -/
theorem goes_whole6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d)
    (size : U64) (hsize : size.val ≤ 2 ^ 32 - 1) :
    send6.Ip.goes_whole6 inst s o size = ok (decide (40 + (if 65535 < size.val then 8 else 0) +
      size.val ≤ IpSpec.emtuS6 (conf s.config Q S F H) m (a16 sa) (a16 d))) := by
  obtain ⟨e, he, hev⟩ := emtu_s6_spec inst bytes s m rel sa d
  unfold send6.Ip.goes_whole6
  simp only [hs, hd]
  by_cases big : 65535 < size.val
  · have gt : size > 65535#u64 := (UScalar.lt_equiv _ _).mpr (by simpa using big)
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := 40#u64) (y := 8#u64) (by scalar_tac))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := i) (y := size) (by scalar_tac))
    simp only [gt, ↓reduceIte, bind_ok, hi, hi1, he, ite_yes big]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hev, UScalar.le_equiv]
    simp at hiv hi1v
    omega
  · have ngt : ¬ size > 65535#u64 := fun g => big (by have := (UScalar.lt_equiv _ _).mp g; simpa using this)
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := 40#u64) (y := 0#u64) (by scalar_tac))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := i) (y := size) (by scalar_tac))
    simp only [ngt, ↓reduceIte, bind_ok, hi, hi1, he, ite_no big]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, ← hev, UScalar.le_equiv]
    simp at hiv hi1v
    omega

/-- `first_too_large` with an IPv6 head: false (`Transition.emitIcmpTooLarge`
is IPv4's; `goes_whole` reads only IPv4 messages). -/
theorem first_too_large6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (oin : OutgoingIn bytes o) (sa : U128)
    (hs : o.source = .V6 sa) :
    send.Ip.first_too_large inst s = ok false := by
  unfold send.Ip.first_too_large
  rw [DequeProofs.get_spec s.icmp (o :: xs) holds]
  cases frag : o.fragment
  · obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data
      oin.2.1
    have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
    obtain ⟨size, hsize, -⟩ := add_ok 8#u64 n (by
      rw [show (8#u64).val = 8 from rfl, hnv]; omega)
    simp [frag, send.Ip.goes_whole, hs, hn, hsize]
  · simp [frag]

/-- Whether the IPv6 message `o` goes whole: its packet, with a Jumbo header
past 65,535 octets, fits EMTU_S. -/
def Whole6 {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (o : engine.IcmpOutgoing B) (sa d : U128) : Prop :=
  40 + (if 65535 < 8 + (held bytes o.message.data).length then 8 else 0) +
    (8 + (held bytes o.message.data).length) ≤
      IpSpec.emtuS6 (conf s.config Q S F H) m (a16 sa) (a16 d)

instance {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (o : engine.IcmpOutgoing B) (sa d : U128) : Decidable (Whole6 bytes s m o sa d) := by
  unfold Whole6; infer_instance

/-- Whether `encode_icmp` gives up on the IPv6 message `o`: too large to go
whole and not marked to go in fragments or past the 65,535 octets a
Fragment header can carry, or an ICMPv6 error short of send credit. -/
def Refused6 {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (o : engine.IcmpOutgoing B) (sa d : U128) : Prop :=
  (¬ Whole6 bytes s m o sa d ∧
      (o.fragment = false ∨ 65535 < 8 + (held bytes o.message.data).length)) ∨
    ((outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000)

instance {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (o : engine.IcmpOutgoing B) (sa d : U128) : Decidable (Refused6 bytes s m o sa d) := by
  unfold Refused6; infer_instance

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 2000000 in
/-- `encode_icmp` on an IPv6 message: none when it gives up (`Refused6`);
otherwise the head for the message (protocol 58, the Jumbo option past
65,535 octets, no Identification: fragments draw their own), the ICMP
header (`icmp_header`, an encoding the spec accepts), the data, the
message's charge, whether it is an ICMPv6 error, and whether it goes
whole. -/
theorem encode_icmp6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o) (o40 : (held bytes o.options).length ≤ 40)
    (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d) :
    ∃ hdr body a len charge,
      IpSpec.IcmpEncoded (outgoing bytes o) (octets hdr.val ++ held bytes o.message.data) ∧
      held bytes body = held bytes o.message.data ∧ HeldIn bytes body ∧
      charge.val = 1 + (outgoing bytes o).storage ∧
      send.Ip.encode_icmp inst s o = ok (if Refused6 bytes s m o sa d then none else
        some (({ source := o.source, destination := o.destination, protocol := 58#u8,
                  tos := o.tos, hop_limit := o.hop_limit, dont_fragment := true, id := 0#u16,
                  draws := 0#u32, options := a, options_len := len,
                  ext6 := (if 65535 < 8 + (held bytes o.message.data).length then .Jumbo else .None) } :
              send.Head),
          body, hdr, charge, (outgoing bytes o).error6, decide (Whole6 bytes s m o sa d))) := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst o.message.data oin.2.1
  have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
  obtain ⟨size, hsize, hsizev⟩ := add_ok 8#u64 n (by
    rw [show (8#u64).val = 8 from rfl, hnv]; omega)
  have sizev : size.val = 8 + (held bytes o.message.data).length := by
    rw [hsizev, hnv]; rfl
  have goes := goes_whole6_spec bytes inst s m rel o sa d hs hd size (by omega)
  rw [sizev] at goes
  obtain ⟨hdr, hhdr, enc⟩ := icmp_header_spec bytes laws o oin
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws o.options oin.1
  obtain ⟨a, len, ha, -, -⟩ := options_of_spec sl
  obtain ⟨body, hbody, hbv, hbin⟩ := held_clone bytes laws o.message.data
  have la : (addr o.source).length ≤ 16 := by rw [length_addr]; split <;> omega
  have lb : (addr o.destination).length ≤ 16 := by rw [length_addr]; split <;> omega
  obtain ⟨oc, hoc, hocv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o oin.1
    oin.2.1 (by omega)
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 oc (by
    rw [hocv, show (1#u64).val = 1 from rfl]; scalar_tac)
  have err : (o.message.kind < 128#u8) ↔ (outgoing bytes o).error6 = true := by
    rw [error6_outgoing, hd]
    simp [isV6, UScalar.lt_equiv]
  have big : (size > 65535#u64) ↔ 65535 < 8 + (held bytes o.message.data).length := by
    rw [← sizev]; simp [UScalar.lt_equiv]
  have low : (s.error_send_credit < 1000#u64) ↔ s.error_send_credit.val < 1000 := by
    simp [UScalar.lt_equiv]
  refine ⟨hdr, body, a, len, charge, enc, hbv, hbin oin.2.1, ?_, ?_⟩
  · rw [hchv, hocv, outgoing_storage_eq bytes o oin]; rfl
  have kind : decide (o.message.kind < 128#u8) = (outgoing bytes o).error6 := by
    cases e : (outgoing bytes o).error6
    · exact decide_eq_false (fun k => by have := err.mp k; rw [e] at this; cases this)
    · exact decide_eq_true (err.mpr e)
  have bigd : decide (size > 65535#u64) =
      decide (65535 < 8 + (held bytes o.message.data).length) := decide_eq_decide.mpr big
  have lowd : decide (s.error_send_credit < 1000#u64) =
      decide (s.error_send_credit.val < 1000) := decide_eq_decide.mpr low
  have wd : decide (40 + (if 65535 < 8 + (held bytes o.message.data).length then 8 else 0) +
      (8 + (held bytes o.message.data).length) ≤
        IpSpec.emtuS6 (conf s.config Q S F H) m (a16 sa) (a16 d)) =
      decide (Whole6 bytes s m o sa d) := rfl
  unfold send.Ip.encode_icmp
  simp only [hn, bind_ok, hsize, is_v6_spec, hd, hs, isV6, ↓reduceIte, goes, kind, bigd, lowd, wd]
  -- The two refusals, as the Rust tests them.
  have r1 : (decide (¬ (decide (Whole6 bytes s m o sa d) = true)) &&
      (decide (¬ (o.fragment = true)) || decide (65535 < 8 + (held bytes o.message.data).length))) = true ↔
      (¬ Whole6 bytes s m o sa d ∧
        (o.fragment = false ∨ 65535 < 8 + (held bytes o.message.data).length)) := by
    cases o.fragment <;> simp
  have r2 : (true && (outgoing bytes o).error6 && decide (s.error_send_credit.val < 1000)) = true ↔
      ((outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000) := by
    simp
  by_cases c1 : ¬ Whole6 bytes s m o sa d ∧
      (o.fragment = false ∨ 65535 < 8 + (held bytes o.message.data).length)
  · have rf : Refused6 bytes s m o sa d := .inl c1
    simp only [r1.mpr c1, rf, ↓reduceIte]
  · have n1 : ¬ (decide (¬ (decide (Whole6 bytes s m o sa d) = true)) &&
        (decide (¬ (o.fragment = true)) ||
          decide (65535 < 8 + (held bytes o.message.data).length))) = true :=
      fun h => c1 (r1.mp h)
    simp only [n1, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000
    · have rf : Refused6 bytes s m o sa d := .inr c2
      simp only [r2.mpr c2, rf, ↓reduceIte]
    · have n2 : ¬ (true && (outgoing bytes o).error6 &&
          decide (s.error_send_credit.val < 1000)) = true := fun h => c2 (r2.mp h)
      have nf : ¬ Refused6 bytes s m o sa d := fun h => h.elim c1 c2
      simp only [n2, nf, Bool.false_eq_true, ↓reduceIte]
      simp only [hhdr, hsl, ha, hbody, hoc, hch, bind_ok]
      split <;> rename_i h <;> simp only [Bool.true_and, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true] at h <;> simp [h]


/-- The facts every IPv6 arm of `emit_icmp` starts from: the head's view
and the request it stands for, and the engine's first three calls on it
(`first_routable` true, `first_too_large` false, `encode_first` as
`encode_icmp6_spec` gives it). -/
theorem arm6_start {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes) :
    m.icmpTransmitted = outgoing bytes o :: xs.map (outgoing bytes) ∧ OutgoingIn bytes o ∧
      (outgoing bytes o).ipv6 = true ∧ (outgoing bytes o).source = a16 sa ∧
      (outgoing bytes o).destination = a16 d ∧
      send.Ip.first_routable inst s = ok (some true) ∧ send.Ip.first_too_large inst s = ok false ∧
      ∃ hdr body a len charge,
        IpSpec.IcmpEncoded (outgoing bytes o) (octets hdr.val ++ held bytes o.message.data) ∧
        held bytes body = held bytes o.message.data ∧ HeldIn bytes body ∧
        charge.val = 1 + (outgoing bytes o).storage ∧
        send.Ip.encode_first inst s = ok (if Refused6 bytes s m o sa d then none else
          some (({ source := o.source, destination := o.destination, protocol := 58#u8,
                    tos := o.tos, hop_limit := o.hop_limit, dont_fragment := true, id := 0#u16,
                    draws := 0#u32, options := a, options_len := len,
                    ext6 := (if 65535 < 8 + (held bytes o.message.data).length then .Jumbo
                      else .None) } : send.Head),
            body, hdr, charge, (outgoing bytes o).error6, decide (Whole6 bytes s m o sa d))) := by
  obtain ⟨head, oin⟩ := head_view bytes rel holds
  have optOk : OptionsOk (outgoing bytes o) := Kept.optionsOk kept (by rw [head]; simp)
  obtain ⟨b, hb, biff⟩ := icmp_routable_spec bytes inst laws s m rel o oin optOk
  have bt : b = true := biff.mpr routable
  subst bt
  have get0 : fictionet_core.deque.Deque.get s.icmp 0#usize = ok (some o) := by
    rw [DequeProofs.get_spec s.icmp (o :: xs) holds]; rfl
  obtain ⟨hdr, body, a, len, charge, enc, hbv, hbin, chargev, henc⟩ :=
    encode_icmp6_spec bytes inst laws s m rel o oin optOk.1 sa d hs hd
  refine ⟨head, oin, by rw [outgoing_ipv6, hd]; rfl, by simp [outgoing, hs, addr],
    by simp [outgoing, hd, addr], ?_, first_too_large6 bytes inst s o xs holds oin sa hs,
    hdr, body, a, len, charge, enc, hbv, hbin, chargev, ?_⟩
  · unfold send.Ip.first_routable
    simp [get0, hb]
  · unfold send.Ip.encode_first
    simp only [get0, bind_ok]
    exact henc

/-- RFC 2675 2: the payload of an IPv6 message's packet is its encoding,
with the Jumbo Payload option's eight octets past 65,535. -/
theorem request6_length (o : engine.IcmpOutgoing B) (v6 : (outgoing bytes o).ipv6 = true)
    (p : List UInt8) (plen : p.length = 8 + (held bytes o.message.data).length) :
    IpSpec.sendPayloadLength6 ((outgoing bytes o).request p) =
      8 + (held bytes o.message.data).length +
        (if 65535 < 8 + (held bytes o.message.data).length then 8 else 0) := by
  unfold IpSpec.sendPayloadLength6
  simp only [IpSpec.IcmpOutgoing.request, v6, ↓reduceIte, plen]
  split <;> split <;> simp_all

/-- Spec side, for a routable IPv6 head the engine gives up on
(`Refused6`): no `emitIcmp` is admitted. Whole, the packet does not fit
EMTU_S (`emitIcmp6`'s `fits`); in fragments, the message is not marked so
or is past the 65,535 octets `Fragments6` allows; and an ICMPv6 error short
of a whole error of send credit goes neither way (both transitions'
`credit`). -/
theorem refused6_none {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B)) (oin : OutgoingIn bytes o)
    (head : m.icmpTransmitted = outgoing bytes o :: xs.map (outgoing bytes))
    (v6 : (outgoing bytes o).ipv6 = true) (sa d : U128)
    (vs : (outgoing bytes o).source = a16 sa) (vd : (outgoing bytes o).destination = a16 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (refused : Refused6 bytes s m o sa d) :
    ¬ ∃ m', IpSpec.Admitted (conf s.config Q S F H) m .emitIcmp m' := by
  rintro ⟨m', adm⟩
  obtain ⟨p, encp, credit, cases⟩ := IpSpec.admitted_emit6 head v6 routable adm
  have plen := encoded_length bytes laws o oin encp
  rcases refused with ⟨notWhole, why⟩ | ⟨err, low⟩
  · rcases cases with ⟨P, hop, rs, emits, fits, -⟩ | ⟨frag, -, id, packets, -, -, fragments, -⟩
    · apply notWhole
      have pl : P.length = 40 + IpSpec.sendPayloadLength6 ((outgoing bytes o).request p) :=
        emits.1
      have spl := request6_length bytes o v6 p plen
      rw [vs, vd, pl, spl] at fits
      unfold Whole6
      omega
    · rcases why with f | big
      · rw [show (outgoing bytes o).fragment = o.fragment from rfl, f] at frag
        cases frag
      · have pf : p.length ≤ 65535 := fragments.1
        omega
  · have := credit err
    rw [rel.errorSendCredit] at this
    omega

set_option linter.unusedSimpArgs false in
/-- `emit_icmp` when the oldest message is IPv6, has a next hop and the
engine gives up on it (`Refused6`: too large to go whole and not marked to
go in fragments or past 65,535 octets, or an ICMPv6 error short of send
credit): nothing happens, and the spec admits nothing. -/
theorem emit_icmp_refused6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (refused : Refused6 bytes s m o sa d) :
    send.Ip.emit_icmp inst s = ok (false, s) ∧ UpperStep bytes s m .emitIcmp false s := by
  obtain ⟨head, oin, v6, vs, vd, fr, tl, hdr, body, a, len, charge, -, -, -, -, henc⟩ :=
    arm6_start bytes inst laws s m rel o xs holds kept sa d hs hd routable
  simp only [refused, ↓reduceIte] at henc
  refine ⟨?_, rfl, HandlesStep.refl s, ?_⟩
  · unfold send.Ip.emit_icmp
    simp [fr, tl, henc]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, refused6_none bytes laws s m rel o xs oin head v6 sa d vs vd routable refused⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- `emit_icmp` when the oldest message is IPv6, has a next hop and fits
EMTU_S whole, and is not an ICMPv6 error short of send credit
(`Transition.emitIcmp6`), two-sided, under `Rel` and `Kept`: the message
goes out whole when the result fits, an ICMPv6 error spending 1000 of the
error send credit; when it does not fit, the engine is unchanged and no
successor of any choice fits (the fragments need it too large to go
whole). -/
theorem emit_icmp_whole6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (xs : List (engine.IcmpOutgoing B))
    (holds : DequeProofs.Holds s.icmp (o :: xs)) (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (sa d : U128) (hs : o.source = .V6 sa) (hd : o.destination = .V6 d)
    (routable : ∃ hop routes,
      IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes)
    (whole : Whole6 bytes s m o sa d)
    (credit : ¬ ((outgoing bytes o).error6 = true ∧ s.error_send_credit.val < 1000)) :
    ∃ r s', send.Ip.emit_icmp inst s = ok (r, s') ∧ UpperStep bytes s m .emitIcmp r s' := by
  obtain ⟨head, oin, v6, vs, vd, fr, tl, hdr, body, a, len, charge, enc, hbv, hbin, chargev,
    henc⟩ := arm6_start bytes inst laws s m rel o xs holds kept sa d hs hd routable
  have nr : ¬ Refused6 bytes s m o sa d := fun h => h.elim (fun h1 => h1.1 whole) credit
  simp only [nr, ↓reduceIte, decide_eq_true whole] at henc
  obtain ⟨hop0, rs0, route0⟩ := routable
  set payload := octets hdr.val ++ held bytes o.message.data with hpay
  have plen : payload.length = 8 + (held bytes o.message.data).length :=
    encoded_length bytes laws o oin enc
  have ld : 8 + (held bytes o.message.data).length ≤ 2 ^ 32 - 1 := oin.2.2.2.2.2
  set req := (outgoing bytes o).request payload with hreq
  have rproto : req.protocol = (58#u8).val := by
    simp only [hreq, IpSpec.IcmpOutgoing.request, v6, ↓reduceIte]; rfl
  have rlen : req.payload.length = 8 + (held bytes o.message.data).length := plen
  have hext : (if 65535 < 8 + (held bytes o.message.data).length then send.Ext6.Jumbo
      else send.Ext6.None) =
      if 65535 < req.payload.length ∧ req.protocol ≠ 0 then .Jumbo else .None := by
    rw [rlen, rproto]; simp
  have spl : IpSpec.sendPayloadLength6 req =
      8 + (held bytes o.message.data).length +
        (if 65535 < 8 + (held bytes o.message.data).length then 8 else 0) := by
    unfold IpSpec.sendPayloadLength6
    rw [rlen, rproto]
    simp only [gt_iff_lt, ne_eq]
    split <;> split <;> simp_all
  -- The message fits EMTU_S whole, which is below 2 ^ 32 (`emtuS6_lt`): its
  -- payload, with a Jumbo header past 65,535 octets, fits a Jumbo Payload
  -- Length (RFC 2675).
  have below := emtuS6_lt inst bytes s m rel sa d
  have whole' := whole
  unfold Whole6 at whole'
  obtain ⟨t, s', P, run, cfgEq, handles, icmpEq, ⟨d1, d2, d3, d4⟩, creditEq, emits, out⟩ :=
    transmit6_icmp_spec bytes inst laws s m rel o xs holds
      { source := o.source, destination := o.destination, protocol := 58#u8, tos := o.tos,
        hop_limit := o.hop_limit, dont_fragment := true, id := 0#u16, draws := 0#u32,
        options := a, options_len := len,
        ext6 := (if 65535 < 8 + (held bytes o.message.data).length then .Jumbo else .None) }
      body hbin hdr sa d hs hd req vs vd rfl rproto rfl hext (by rw [hbv]; rfl)
      (by rw [spl]; split <;> split at whole' <;> omega)
      (fun _ p0 => by rw [rproto] at p0; cases p0) charge chargev
  have fitsE : P.length ≤ IpSpec.emtuS6 (conf s.config Q S F H) m (outgoing bytes o).source
      (outgoing bytes o).destination := by
    have pl : P.length = 40 + IpSpec.sendPayloadLength6 req := emits.1
    rw [vs, vd, pl, spl]
    unfold Whole6 at whole
    omega
  cases t
  · -- Not taken.
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    obtain ⟨same, none⟩ := out
    have hr : send.Ip.emit_icmp inst s = ok (false, s') := by
      unfold send.Ip.emit_icmp; simp [fr, tl, henc, run, is_v6_spec]
    refine ⟨false, s', hr, by rw [same], by rw [same]; exact HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨p, encp, -, cases⟩ := IpSpec.admitted_emit6 head v6 ⟨hop0, rs0, route0⟩ adm
    have pe := IpSpec.Interface.icmpEncoded_unique (outgoing_queued bytes o oin) encp enc
    subst pe
    rcases cases with ⟨P', hop, rs', e', -, nh', rfl, fits⟩ | ⟨-, large, -⟩
    · exact none P' hop rs' e' nh' fits
    · rw [vs, vd] at large
      unfold Whole6 at whole
      rw [plen] at large
      split at whole <;> omega
  · -- Taken.
    simp only [↓reduceIte] at out
    obtain ⟨hop, routes, nh, fits, relq, -⟩ := out
    obtain ⟨dq, hpop, hdq⟩ := DequeProofs.pop_front_spec s.icmp (o :: xs) holds
    have m1c : (sentWhole6 (conf s.config Q S F H)
        ({ m with icmpTransmitted := xs.map (outgoing bytes) } : IpSpec.Machine) P hop
        routes).errorSendCredit = s'.error_send_credit.val := by
      rw [creditEq]; exact rel.errorSendCredit
    have enough : (outgoing bytes o).error6 = true → 1000 ≤ s'.error_send_credit.val := by
      intro e; rw [creditEq]; by_contra lt; exact credit ⟨e, by omega⟩
    obtain ⟨s2, hrun, c2, e1, e2, e3, e4, rel2⟩ :=
      pop_spend6 bytes s' _ o dq (by rw [icmpEq]; exact hpop) (relq dq hdq) m1c enough
    have hr : send.Ip.emit_icmp inst s = ok (true, s2) := by
      unfold send.Ip.emit_icmp; simp [fr, tl, henc, run, is_v6_spec]; simpa using hrun
    refine ⟨true, s2, hr, by rw [c2, cfgEq],
      HandlesStep.of_same (by rw [e1, d1]) (by rw [e2, d2]) (by rw [e3, d3]) (by rw [e4, d4]), ?_⟩
    simp only [↓reduceIte]
    have nhI : IpSpec.NextHop (conf s.config Q S F H) m (outgoing bytes o).ipv6
        (outgoing bytes o).source (outgoing bytes o).destination (outgoing bytes o).tos hop
        routes := by rw [v6]; exact nh
    have routeI : IpSpec.IcmpRoute (conf s.config Q S F H) m (outgoing bytes o) hop routes :=
      ⟨nhI, route0.2.1, route0.2.2⟩
    have creditS : (outgoing bytes o).error6 = true → 1000 ≤ m.errorSendCredit := by
      intro e; rw [rel.errorSendCredit]; by_contra lt; exact credit ⟨e, by omega⟩
    exact ⟨_, .accept (.emitIcmp6 m (outgoing bytes o) (xs.map (outgoing bytes)) payload P hop
      routes head v6 enc emits fitsE creditS
      routeI) fits, rel2⟩

end Arms6

end IpRust

#print axioms IpRust.frame_of6_icmp_spec
#print axioms IpRust.transmit6_icmp_spec
#print axioms IpSpec.admitted_emit6
#print axioms IpRust.rel_send_credit
#print axioms IpRust.pop_spend6
#print axioms IpRust.goes_whole6_spec
#print axioms IpRust.first_too_large6
#print axioms IpRust.encode_icmp6_spec
#print axioms IpRust.arm6_start
#print axioms IpRust.request6_length
#print axioms IpRust.refused6_none
#print axioms IpRust.emit_icmp_refused6
#print axioms IpRust.emit_icmp_whole6
