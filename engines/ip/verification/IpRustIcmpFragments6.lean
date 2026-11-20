import IpRustEmitFragments6
import IpRustCommitFragments6
import IpRustSentFragments6
import IpRustFreshId6
import IpFragmentsPlanned6
import IpRustReadFrame

/-! # `transmit_fragments6` for an ICMPv6 message meets its contract

`transmit_icmp_fragments6_spec` discharges `TransmitIcmpFragments6`
(`IpRustEmitFragments6.lean`), the contract of
`send6.Ip.transmit_fragments6` as `emit_icmp` calls it (send.rs 754):
the ICMP header before the message's data, the message's charge released
in the same step, on the engine before the message leaves its queue.

The engine `transmit_fragments6` runs on is the related engine with
another ICMP queue and more storage; its reads do not look at either
(`next_hop_frame`, `emtu_s6_frame`, `fresh_id6_frame`, `room_for_any`).
An ICMPv6 message has no Per-Fragment headers (`plan_for6_icmp_spec`), so
each frame is a fragment's 48 octets of headers and a piece of the ICMP
header and data (`fragment_frame6_plain_spec`), the planned fragment
`planned_fragments6_of` shows `Fragments6` admits (`fragHead6_packet`).
The commit's charge is the storage the spec's `sentFragments6` successor
adds (`fragments6_storage`), so its room check is that successor's `Fits`
(`sentFragments6_fits_iff` for every other choice). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes slice byteAt)

set_option linter.unusedSimpArgs false

namespace IpRust

variable {B : Type}

section Frame

/-- `emtu_s6` reads neither the ICMP queue nor the storage. -/
theorem emtu_s6_frame {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q)
    (Y : U64) (src dst : U128) :
    engine.Ip.emtu_s6 inst { s with icmp := X, storage := Y } src dst =
      engine.Ip.emtu_s6 inst s src dst := by
  unfold engine.Ip.emtu_s6 engine.Ip.known_mtu
  simp only [known_mtu_loop_frame s X Y _ _ 0#u8 _ 0#usize rfl]

/-- `id_taken6` reads neither the ICMP queue nor the storage. -/
theorem id_taken6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) :
    send6.Ip.id_taken6 { s with icmp := X, storage := Y } src dst id =
      send6.Ip.id_taken6 s src dst id := rfl

theorem first_free6_loop_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) (bound : U64) (hb : bound.val < 2 ^ 32) :
    ∀ n (step : U64), bound.val + 1 - step.val = n →
      send6.first_free6_loop s.now Y s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted X s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config src dst id step bound =
        send6.first_free6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config src dst id step bound
  | n, step, hn => by
    conv_lhs => rw [send6.first_free6_loop]
    conv_rhs => rw [send6.first_free6_loop]
    by_cases le : step ≤ bound
    · have le' : step.val ≤ bound.val := (UScalar.le_equiv _ _).mp le
      obtain ⟨s2, hs2, hsv⟩ := ok_of_spec (U64.add_spec (x := step) (y := 1#u64) (by scalar_tac))
      simp at hsv
      have rest := first_free6_loop_frame s X Y src dst id bound hb (n - 1) s2 (by omega)
      simp only [le, ↓reduceIte, lift, bind_ok, id_taken6_frame, hs2, rest]
    · simp only [le, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

theorem first_free6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (id : U32) (rows : s.recent.len.val < 2 ^ 31) :
    send6.first_free6 { s with icmp := X, storage := Y } src dst id =
      send6.first_free6 s src dst id := by
  unfold send6.first_free6
  simp only [fictionet_core.deque.Deque.impl.len, lift, bind_ok]
  have c : (UScalar.cast .U64 s.recent.len).val = s.recent.len.val := by
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 s.recent.len)
    (y := 1#u64) (by rw [c]; scalar_tac))
  have bv : b.val < 2 ^ 32 := by rw [hbv, c]; simp; omega
  simp only [hb, bind_ok]
  exact first_free6_loop_frame s X Y src dst id b bv _ 1#u64 rfl

theorem fresh_id6_loop_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (rows : s.recent.len.val < 2 ^ 31) :
    ∀ n (draws id : U32) (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
      8 - draws.val = n →
      send6.Ip.fresh_id6_loop s.now Y s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted X s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config src dst ids draws id =
        send6.Ip.fresh_id6_loop s.now s.storage s.ttl s.hop_limit s.ids s.error_credit
          s.error_send_credit s.received s.outputs s.transmitted s.icmp s.delivered s.delivered_chain
          s.serials s.charges s.next_serial s.handed s.parked s.slots s.slot_chain s.fragments s.recent s.id_stamps s.sent s.paths
          s.routes s.failed s.config src dst ids draws id
  | n, draws, id, ids, hn => by
    conv_lhs => rw [send6.Ip.fresh_id6_loop]
    conv_rhs => rw [send6.Ip.fresh_id6_loop]
    by_cases lt : draws < send.ID_DRAWS
    · have lt' : draws.val < 8 := by
        have := (UScalar.lt_equiv _ _).mp lt
        rw [id_draws_eq] at this
        simpa using this
      obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec (U32.add_spec (x := draws) (y := 1#u32) (by scalar_tac))
      simp at hd1v
      simp only [lt, ↓reduceIte]
      congr 1
      funext pr
      obtain ⟨id1, ids1⟩ := pr
      have rest := fresh_id6_loop_frame s X Y src dst rows (n - 1) d1 id1 ids1 (by omega)
      simp only [bind_ok, hd1, id_taken6_frame]
      simp [rest]
    · simp only [lt, ↓reduceIte]
      have ff := first_free6_frame s X Y src dst id rows
      simp only [ff]
  termination_by n => n
  decreasing_by omega

/-- `fresh_id6` reads neither the ICMP queue nor the storage. -/
theorem fresh_id6_frame {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (X : fictionet_core.deque.Deque (engine.IcmpOutgoing B) Q) (Y : U64) (src dst : U128)
    (rows : s.recent.len.val < 2 ^ 31) :
    send6.Ip.fresh_id6 { s with icmp := X, storage := Y } src dst =
      send6.Ip.fresh_id6 s src dst := by
  unfold send6.Ip.fresh_id6
  simp only [id_octets_spec, bind_ok, EntropyProofs.can_draw_spec, EntropyProofs.clone_spec]
  split
  · exact fresh_id6_loop_frame s X Y src dst rows 8 0#u32 0#u32 s.ids rfl
  · rfl

end Frame

section Packet

/-- A frame `fragment_frame6_plain_spec` gives is the planned fragment of
an ICMPv6 message: no Per-Fragment headers, and the head's fields the
request's. -/
theorem fragHead6_packet (req : IpSpec.Send) (h : send.Head) (src dst : U128)
    (hs : req.source = a16 src) (hd : req.destination = a16 dst) (htos : req.tos = h.tos.val)
    (hproto : req.protocol = h.protocol.val) (hop : Nat) (hhop : hop = h.hop_limit.val)
    (id st en : Nat) (more : Bool) :
    fragHead6 (UInt8.ofNat (96 + h.tos.val / 16)) (UInt8.ofNat (h.tos.val % 16 * 16))
        (octet h.hop_limit) (octet h.protocol) src dst (en - st)
        (st + if more then 1 else 0) id ++ slice req.payload st (en - st) =
      fragment6Packet req hop 0 0 id st en more := by
  subst hhop
  simp only [fragHead6, fragment6Packet, hs, hd, htos, hproto, octet_eq, FictionetSpec.Ip.natBytes,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.take_zero, List.set_nil, List.nil_append, List.append_assoc, List.cons_append,
    Nat.zero_add, ↓reduceIte, Nat.add_zero]
  simp

/-- An ICMPv6 message has no Per-Fragment headers. -/
theorem split6_icmp (req : IpSpec.Send) (hp : req.protocol = 58) :
    IpSpec.split6 req = some (0, 0) := by
  unfold IpSpec.split6
  rw [hp]
  simp [IpSpec.perFragment6]

/-- An ICMPv6 message brings no Fragment header. -/
theorem chain_icmp (p : List UInt8) : FictionetSpec.Ip.chainHasFragment 58 p = false := by
  unfold FictionetSpec.Ip.chainHasFragment
  simp [FictionetSpec.Ip.nhFragment, FictionetSpec.Ip.nhHopByHop, FictionetSpec.Ip.nhRouting,
    FictionetSpec.Ip.nhDestination, FictionetSpec.Ip.nhAuth]

/-- The receiver's walk over a first fragment holding at least the eight
octets of an ICMPv6 header ends after it (RFC 7112 5): the engine's
configuration measures an ICMPv6 header as at most eight octets. -/
theorem walk_icmp {Q S F H : Usize} (c : config.Config) (p : List UInt8) (e : Nat) (e8 : 8 ≤ e) :
    (IpSpec.firstHeaderEnd (conf c Q S F H) p e (e + 1) 58 0).isSome := by
  have size : FictionetSpec.Ip.upperHeaderSize
      (IpSpec.Interface.protocolConfig6 (conf c Q S F H)) 58 (slice p 0 (e - 0)) ≤ 8 := by
    unfold FictionetSpec.Ip.upperHeaderSize
    simp only [show (58 : Nat) ≠ 6 by decide, show ¬ ((58 : Nat) = 17 ∨ (58 : Nat) = 50) by decide,
      ↓reduceIte]
    split
    · omega
    · simp [IpSpec.Interface.protocolConfig6, conf]
  simp only [IpSpec.firstHeaderEnd]
  simp only [show ¬ (0 > e) by omega, show (58 : Nat) ≠ 59 by decide,
    show ¬ ((58 : Nat) = 0 ∨ (58 : Nat) = 43 ∨ (58 : Nat) = 60 ∨ (58 : Nat) = 44 ∨ (58 : Nat) = 51)
      by decide, ↓reduceIte]
  rw [ite_yes (by omega)]
  rfl

end Packet


section Contract

variable (bytes : B → List U8)

/-- With no room after a fragment's 48 octets of headers for eight octets
of data, no fragments `Fragments6` admits on RFC 8200 4.5's plan exist for
a packet too large for EMTU_S whole: the plan is then one piece of all the
octets, and that fragment does not fit EMTU_S. -/
theorem no_plan6 {cfg : IpSpec.Config} {m : IpSpec.Machine} {req : IpSpec.Send} {id : Nat}
    {P : List (List UInt8)} (frag : IpSpec.Fragments6 cfg m req id P)
    (planned : IpSpec.Planned6 cfg m req P) (split : IpSpec.split6 req = some (0, 0))
    (large : IpSpec.emtuS6 cfg m req.source req.destination < 40 + req.payload.length)
    (no : ¬ (48 < IpSpec.emtuS6 cfg m req.source req.destination ∧
      8 ≤ (IpSpec.emtuS6 cfg m req.source req.destination - 48) / 8 * 8)) : False := by
  generalize hE : IpSpec.emtuS6 cfg m req.source req.destination = E at large no
  have ch0 : (E - 48) / 8 * 8 = 0 := by omega
  have plan := planned 0 0 split
  rw [hE] at plan
  have one : IpSpec.fragmentPlan6 E 0 (req.payload.length - 0) = [(0, req.payload.length)] := by
    unfold IpSpec.fragmentPlan6
    simp only [Nat.sub_zero, ch0, Nat.div_zero, Nat.add_zero, ite_self]
    simp
  rw [one] at plan
  obtain ⟨p, rfl⟩ : ∃ p, P = [p] := by
    rcases P with _ | ⟨p, _ | ⟨q, rest⟩⟩
    · simp at plan
    · exact ⟨p, rfl⟩
    · simp at plan
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at plan
  have len := IpSpec.fragments6_length frag split (List.mem_singleton_self p)
  obtain ⟨-, -, -, -, -, -, -, k', f', split', each, -⟩ := frag
  rw [split] at split'
  obtain ⟨rfl, rfl⟩ : 0 = k' ∧ 0 = f' := by simpa using split'
  have fits := (each p (List.mem_singleton_self p)).2.1
  rw [hE] at fits
  omega

/-- The packets of RFC 8200 4.5's plan of an ICMPv6 message, as the
engine's plan numbers them. -/
theorem planned6Packets_icmp (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (id : Nat) (E ch c : Nat) (hE : IpSpec.emtuS6 cfg m req.source req.destination = E)
    (hch : ch = (E - 48) / 8 * 8) (hc : c = IpSpec.plan6Count E 0 req.payload.length) :
    planned6Packets cfg m req 0 0 id = (List.range c).map (fun j =>
      fragment6Packet req (req.hopLimit.getD m.hopLimit) 0 0 id (j * ch)
        (planEnd6 req.payload.length ch c j) (decide (j + 1 < c))) := by
  unfold planned6Packets
  simp only [hE, Nat.sub_zero, ← hc]
  apply List.map_congr_left
  intro j _
  have st : IpSpec.plan6Start E 0 j = j * ch := by
    simp [IpSpec.plan6Start, IpSpec.plan6Chunk, IpSpec.plan6Room, hch]
  have en : IpSpec.plan6End E 0 req.payload.length j = planEnd6 req.payload.length ch c j := by
    simp [IpSpec.plan6End, planEnd6, IpSpec.plan6Chunk, IpSpec.plan6Room, hch, hc]
  rw [st, en]

set_option maxHeartbeats 16000000 in
/-- `transmit_fragments6` meets its contract for an ICMPv6 message
(`TransmitIcmpFragments6`). -/
theorem transmit_icmp_fragments6_spec : TransmitIcmpFragments6 bytes := by
  intro Draft Q S F H inst draft laws s s0 m rel freed hs0 hst h body hb hdr src dst hs hd hpr
    hext req rs rd rtos rproto rhop hpay plen large
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, s0 = { s with icmp := X, storage := Y } := ⟨_, _, hs0⟩
  simp only at hst
  -- The request.
  have d16 : req.destination.length = 16 := by rw [rd]; exact length_a16 dst
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) true, g.length = 16 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config true a am]; rfl
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = true := by rw [hd]; rfl
  have Lv : req.payload.length = 8 + (held bytes body).length := by
    rw [hpay, List.length_append]; simp [octets]
  obtain ⟨rxs, ⟨hrx, hcx⟩, hmr, rord, rbefore⟩ := rel.recent
  have rfit := rel.fits.2.2.2.2.2.2.1
  rw [hmr, List.length_map] at rfit
  simp only [conf] at rfit
  have rlen : s.recent.len.val < 2 ^ 31 := by rw [hrx.1]; omega
  -- The next hop.
  obtain ⟨o, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  rw [src', dst', v6, ← rtos] at hop
  rw [hs, hd] at ho
  unfold send6.Ip.transmit_fragments6
  simp only [hs, hd, next_hop_frame, ho, bind_ok]
  rcases o with _ | hp
  · refine ⟨false, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ _ _ _ _ _ _ nh _ => hop (routable_of_nextHop nh)⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr hp.next).length = 16 := by rw [length_addr, nfam]; rfl
  -- The Identification. Past the stream's room `fresh_id6` finds none.
  by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
  swap
  · simp only [fresh_id6_frame s X Y src dst rlen, fresh_id6_past_end s src dst room, bind_ok]
    refine ⟨false, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun inside => absurd inside room⟩
  obtain ⟨v, kd, hv, vfree, kd8⟩ := fresh_id6_spec bytes s m rel src dst room
  simp only [fresh_id6_frame s X Y src dst rlen, hv, bind_ok]
  -- EMTU_S, the data and the plan.
  obtain ⟨E, hE, Ev⟩ := emtu_s6_spec inst bytes s m rel src dst
  have Ev' : E.val = IpSpec.emtuS6 (conf s.config Q S F H) m req.source req.destination := by
    rw [Ev, rs, rd]
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws body hb
  have sll : sl.val.length = (held bytes body).length := by rw [← hslv, octets_length]
  obtain ⟨o2, ho2, iff2, each2⟩ := plan_for6_icmp_spec sl E (by rw [sll]; omega)
  simp only [emtu_s6_frame, hE, hsl, hpr, ho2, bind_ok]
  have split : IpSpec.split6 req = some (0, 0) := split6_icmp req rproto
  have large' : E.val < 40 + req.payload.length := by rw [Ev']; exact large
  rcases o2 with _ | pl
  · -- No plan: no fragments fit EMTU_S.
    have no : ¬ (48 < E.val ∧ 8 ≤ (E.val - 48) / 8 * 8) := fun c => by simpa using iff2.mpr c
    refine ⟨false, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun _ id' P' hop' rs' frag' planned' _ _ => ?_⟩
    exact (no_plan6 frag' planned' split large (by rw [← Ev']; exact no)).elim
  obtain ⟨p0, f0, plenv, pch, pcnt⟩ := each2 pl rfl
  obtain ⟨E48, ch8⟩ := iff2.mp rfl
  have Lsl : pl.length.val = req.payload.length := by rw [plenv, sll, Lv]
  generalize hL : req.payload.length = L at *
  generalize hch : pl.chunk.val = ch at *
  generalize hc : pl.count.val = c at *
  have pcnt' : c = IpSpec.plan6Count E.val 0 L := by
    rw [pcnt, IpSpec.fragmentPlan6_eq, List.length_map, List.length_range, sll, ← Lv]
  have Lpos : 0 < L := by omega
  have L8 : 8 ≤ L := by omega
  have c8 : 8 ≤ IpSpec.plan6Chunk E.val 0 := by
    simp only [IpSpec.plan6Chunk, IpSpec.plan6Room, Nat.sub_zero]; exact ch8
  have chv : ch = IpSpec.plan6Chunk E.val 0 := by
    rw [pch]; simp [IpSpec.plan6Chunk, IpSpec.plan6Room]
  have facts : ∀ j, j < c → j * ch < planEnd6 L ch c j ∧ planEnd6 L ch c j ≤ L ∧
      planEnd6 L ch c j - j * ch ≤ E.val - 48 ∧ (j * ch) % 8 = 0 ∧
      (j = 0 → 8 ≤ planEnd6 L ch c j) := by
    intro j hj
    have pf := IpSpec.plan6_facts c8 Lpos (j := j) (by rw [← pcnt']; exact hj)
    have st : IpSpec.plan6Start E.val 0 j = j * ch := by
      simp [IpSpec.plan6Start, chv]
    have en : IpSpec.plan6End E.val 0 L j = planEnd6 L ch c j := by
      simp [IpSpec.plan6End, planEnd6, chv, pcnt']
    rw [st, en] at pf
    obtain ⟨lt, le, rm, s8, -⟩ := pf
    refine ⟨lt, le, by simpa [IpSpec.plan6Room] using rm, s8, ?_⟩
    intro j0
    subst j0
    unfold planEnd6
    split
    · omega
    · rw [pch]; omega
  have cpos : 0 < c := by
    rw [pcnt']; unfold IpSpec.plan6Count; split <;> simp
  have cBound : c < 2 ^ 14 := by
    obtain ⟨lt, le, -⟩ := facts (c - 1) (by omega)
    have : (c - 1) * 8 ≤ (c - 1) * ch := Nat.mul_le_mul_left _ (by rw [pch]; omega)
    omega
  have chBound : ch < 2 ^ 32 := by
    have := Nat.div_mul_le_self (E.val - 48) 8
    have := E.hBounds
    rw [pch]; omega
  -- The planned packets: `Fragments6` and `Planned6`.
  have hopv : req.hopLimit.getD m.hopLimit = h.hop_limit.val := rhop
  have firstEnd : ((IpSpec.fragmentPlan6 (IpSpec.emtuS6 (conf s.config Q S F H) m req.source
      req.destination) 0 (L - 0)).head?.map Prod.snd).getD 0 = planEnd6 L ch c 0 := by
    rw [← Ev', Nat.sub_zero, fragmentPlan6_head]
    simp only [Option.map_some, Option.getD_some]
    have cl : (IpSpec.fragmentPlan6 E.val 0 L).length = c := by
      rw [IpSpec.fragmentPlan6_eq, List.length_map, List.length_range, pcnt']
    rw [cl]
    unfold planEnd6
    by_cases e : c = 1
    · simp [e]
    · simp [e, Ne.symm e, pch]
  obtain ⟨frag, planned⟩ := planned_fragments6_of (conf s.config Q S F H) m req v.val
    (by rw [hL]; exact large) (fun h0 => by rw [rproto] at h0; cases h0) (by rw [hL]; exact plen)
    (by rw [rproto]; exact chain_icmp _) split (by rw [← Ev']; omega) (by rw [hL]; omega)
    (by rw [← Ev']; simpa using ch8)
    (by
      rw [hL, firstEnd, rproto]
      simp only [Nat.zero_add, ↓reduceIte]
      exact walk_icmp s.config req.payload _ ((facts 0 cpos).2.2.2.2 rfl))
    (by rw [rs, rd]; exact taken6_false vfree)
    (by have := v.hBounds; simpa using this)
    (by rw [rs]; exact length_a16 src) d16 (by rw [rtos]; scalar_tac) (by rw [rproto]; omega)
    (by rw [hopv]; scalar_tac)
  have hP := planned6Packets_icmp (conf s.config Q S F H) m req v.val E.val ch c Ev'.symm
    (by rw [pch]) (by rw [hL]; exact pcnt')
  rw [hP] at frag planned
  rw [hL] at frag planned
  generalize hpk : (fun j => fragment6Packet req (req.hopLimit.getD m.hopLimit) 0 0 v.val
    (j * ch) (planEnd6 L ch c j) (decide (j + 1 < c))) = pk at frag planned
  -- Each planned packet is the frame `fragment_frame6` builds.
  have frames : ∀ j, j < c → ∃ fr : engine.Frame B,
      (∀ (jj : U64), jj.val = j →
        send6.fragment_frame6 inst
          { source := h.source, destination := h.destination, protocol := h.protocol,
            tos := h.tos, hop_limit := h.hop_limit, dont_fragment := h.dont_fragment,
            id := h.id, draws := h.draws, options := h.options, options_len := h.options_len,
            ext6 := send.Ext6.Fragment v } hp.next (some hdr) body pl jj = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧ frameBytes bytes fr = pk j := by
    intro j hj
    let jj : U64 := UScalar.ofNatCore j (by scalar_tac)
    have jv : jj.val = j := rfl
    obtain ⟨lt, le, rm, s8, f8⟩ := facts j hj
    obtain ⟨a, ha, av⟩ := plan6_start_spec pl jj (by
      rw [jv, hch]
      have := Nat.mul_le_mul (show j ≤ 2 ^ 14 by omega) (show ch ≤ 2 ^ 32 by omega)
      omega)
    obtain ⟨b, hb', bv⟩ := plan6_end_spec pl jj (by omega) (by
      rw [jv, hch]
      have := Nat.mul_le_mul (show j + 1 ≤ 2 ^ 14 by omega) (show ch ≤ 2 ^ 32 by omega)
      omega)
    rw [jv, hch] at av
    rw [jv, hch, hc, Lsl] at bv
    have bv' : b.val = planEnd6 L ch c j := by rw [bv]; rfl
    have l8 : (leadOf (some hdr)).length = 8 := by simp [leadOf, octets]
    obtain ⟨fr, hfr, fin, fnext, fbytes⟩ := fragment_frame6_plain_spec bytes inst laws
      { source := h.source, destination := h.destination, protocol := h.protocol,
        tos := h.tos, hop_limit := h.hop_limit, dont_fragment := h.dont_fragment,
        id := h.id, draws := h.draws, options := h.options, options_len := h.options_len,
        ext6 := send.Ext6.Fragment v } src dst hs hd v rfl hp.next (some hdr) body hb pl jj a b
      p0 ha hb' (by rw [jv]; omega) (by rw [av, bv']; omega)
      (by rw [bv', l8, ← Lv]; exact le) (by intro z; rw [av, show j = 0 from z]; simp)
      (by intro z; rw [l8, av]; have : 1 ≤ j := by omega
          have := Nat.mul_le_mul_right ch this; omega)
      (by intro z; rw [l8, bv']; exact f8 (by simpa [jv] using z))
      (by rw [av, bv']; have := E.hBounds; omega) (by rw [av]; omega) (by rw [av]; exact s8)
      (by rw [bv']; omega)
    refine ⟨fr, ?_, fin, fnext, ?_⟩
    · intro jj' e
      have : jj' = jj := UScalar.eq_of_val_eq (by rw [e, jv])
      subst this
      exact hfr
    · rw [fbytes, ← hpk, av, bv']
      simp only []
      have more : (if jj.val + 1 < pl.count.val then 1 else 0) =
          (if decide (j + 1 < c) = true then 1 else 0) := by
        rw [jv, hc]; by_cases mm : j + 1 < c <;> simp [mm]
      rw [more, show leadOf (some hdr) ++ held bytes body = req.payload by
        simp [leadOf, hpay]]
      exact fragHead6_packet req _ src dst rs rd rtos (by rw [rproto, hpr]; rfl) _ hopv _ _ _ _
  obtain ⟨fr0, -⟩ := frames 0 cpos
  have allFrames : ∀ j, ∃ fr : engine.Frame B, j < c →
      (∀ (jj : U64), jj.val = j →
        send6.fragment_frame6 inst
          { source := h.source, destination := h.destination, protocol := h.protocol,
            tos := h.tos, hop_limit := h.hop_limit, dont_fragment := h.dont_fragment,
            id := h.id, draws := h.draws, options := h.options, options_len := h.options_len,
            ext6 := send.Ext6.Fragment v } hp.next (some hdr) body pl jj = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧ frameBytes bytes fr = pk j := by
    intro j
    by_cases hj : j < c
    · obtain ⟨fr, hf⟩ := frames j hj
      exact ⟨fr, fun _ => hf⟩
    · exact ⟨fr0, fun h => (hj h).elim⟩
  choose frs hfrs using allFrames
  have frameIn : ∀ j, j < c → FrameIn bytes (frs j) := fun j hj => (hfrs j hj).2.1
  have frameNext : ∀ j, j < c → (frs j).next_hop = hp.next := fun j hj => (hfrs j hj).2.2.1
  have frameOctets : ∀ j, j < c → frameBytes bytes (frs j) = pk j :=
    fun j hj => (hfrs j hj).2.2.2
  have lsrc : req.source.length = 16 := by rw [rs]; exact length_a16 src
  have packetLength : ∀ j, j < c → (pk j).length = 48 + (planEnd6 L ch c j - j * ch) := by
    intro j hj
    obtain ⟨lt, le, rm, s8, -⟩ := facts j hj
    rw [← hpk]
    have pf := fragment6Packet_facts req (req.hopLimit.getD m.hopLimit) 0 0 v.val (j * ch)
      (planEnd6 L ch c j) (decide (j + 1 < c)) lsrc d16 (by rw [rtos]; scalar_tac)
      (by rw [rproto]; omega) (by rw [hopv]; scalar_tac) (by omega) (by rw [hL]; omega) lt s8
      (by have := v.hBounds; simpa using this) (by have := E.hBounds; omega) (by rw [hL]; omega)
    simpa using pf.1
  -- The commit: the rows the history drops, the charge and the room for it.
  obtain ⟨ys, hys, hmys, yorder, yin, ytime⟩ := rel.sent
  unfold send6.Ip.commit_fragments6
  simp only [hs, hd]
  obtain ⟨d, hdropped, dov, dnv⟩ := dropped_spec inst
    { s with icmp := X, storage := Y } ys hys s.config.discover6 pl.count
  obtain ⟨kc, hkc, kcv⟩ := key_charge_spec (some (.V6 src dst v))
  have kcv' : kc.val = 1 + (IpSpec.Key.v6 req.source req.destination v.val).storage := by
    simpa only [Option.map_some, Option.getD_some, key, rs, rd] using kcv
  have kc33 : kc.val = 33 := by
    rw [kcv', IpSpec.Key.storage, rs, rd, length_a16, length_a16]
  obtain ⟨rc, hrc, rcv⟩ := route_charge_spec hp.added
  have rcle : rc.val ≤ 33 := by
    rw [rcv]; rcases hp.added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  obtain ⟨base, hbase, basev⟩ := ok_of_spec (U64.add_spec (x := kc) (y := rc)
    (by scalar_tac))
  have ends : ∀ j, j < pl.count.val → j * pl.chunk.val ≤
      planEnd6 pl.length.val pl.chunk.val pl.count.val j ∧
      planEnd6 pl.length.val pl.chunk.val pl.count.val j ≤ pl.length.val := by
    intro j hj
    rw [Lsl, hch, hc] at *
    obtain ⟨lt, le, -⟩ := facts j hj
    exact ⟨by omega, le⟩
  have costBound : ((List.range c).map (cost6 (addr hp.next).length 0 L ch c
      (fun j => s.config.discover6 = true ∧ d.new.val ≤ j))).sum ≤ c * 66900 := by
    have bound := sum_map_bound (cost6 (addr hp.next).length 0 L ch c
      (fun j => s.config.discover6 = true ∧ d.new.val ≤ j)) (List.range c) 66900 (by
      intro j hj
      obtain ⟨-, le, -⟩ := facts j (List.mem_range.mp hj)
      unfold cost6
      rw [nlen]
      split <;> simp [IpSpec.quoteRoom] <;> omega)
    simpa only [List.length_range] using bound
  obtain ⟨charge, hcharge, chargev⟩ := commit_fragments6_loop0_spec hp.next pl.prefix pl.field
    pl.length pl.chunk pl.count s.config.discover6 d (by rw [hc]; omega) (by rw [hch]; exact chBound)
    (by rw [p0]; omega) ends (by rw [Lsl]; omega) 0#u64 base (by simp) (by
      simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range', p0, Lsl, hch, hc]
      have mul := Nat.mul_le_mul_right 66900 (show c ≤ 2 ^ 14 by omega)
      omega)
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range', p0, Lsl, hch, hc,
    basev] at chargev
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
  obtain ⟨old, hold, oldv⟩ := oldest_sent_charges_spec bytes inst
    { s with icmp := X, storage := Y } ys hys yin d.old oldle
    (by have := s.storage.hBounds; scalar_tac)
  have oldles : old.val ≤ s.storage.val := by omega
  obtain ⟨released, hreleased, releasedv⟩ := ok_of_spec
    (U64.add_spec (x := old) (y := freed) (by have := Y.hBounds; scalar_tac))
  have releasedle : released.val ≤ Y.val := by omega
  have under : Y.val - released.val ≤ s.config.state_budget.val := by
    have fit := rel.fits.1
    change m.storage ≤ s.config.state_budget.val at fit
    rw [rel.storage] at fit
    omega
  let packets := (List.range c).map pk
  let routes := m.routes ++ (hp.added.map route).toList
  have txCosts : (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum =
      ((List.range c).map (fun j => 1 + (addr hp.next).length +
        (48 + (planEnd6 L ch c j - j * ch)))).sum := by
    dsimp only [packets]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    rw [packetLength j (List.mem_range.mp hj), Nat.add_assoc]
  have keptCosts : ((packets.drop d.new.val).map
      (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum =
      (((List.range c).drop d.new.val).map (fun j => 1 +
        min (48 + (planEnd6 L ch c j - j * ch)) (IpSpec.quoteRoom true))).sum := by
    dsimp only [packets]
    rw [← List.map_drop, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_apply]
    rw [packetLength j (List.mem_range.mp (List.mem_of_mem_drop hj))]
  have costSum : ((List.range c).map (cost6 (addr hp.next).length 0 L ch c
      (fun j => s.config.discover6 = true ∧ d.new.val ≤ j))).sum =
      (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum +
        (if s.config.discover6 = true then ((packets.drop d.new.val).map
          (fun p => 1 + min p.length (IpSpec.quoteRoom true))).sum else 0) := by
    rw [txCosts, keptCosts]
    have split2 : (List.range c).map (cost6 (addr hp.next).length 0 L ch c
        (fun j => s.config.discover6 = true ∧ d.new.val ≤ j)) =
        (List.range c).map (fun j => (1 + (addr hp.next).length +
          (48 + (planEnd6 L ch c j - j * ch))) +
          (if s.config.discover6 = true ∧ d.new.val ≤ j then
            1 + min (48 + (planEnd6 L ch c j - j * ch)) (IpSpec.quoteRoom true) else 0)) := by
      apply List.map_congr_left
      intro j _
      simp only [cost6, Nat.add_zero]
    rw [split2, sum_add]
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
  have storage := fragments6_storage bytes (conf s.config Q S F H) m req v.val packets
    (addr hp.next) routes ys (2 * (conf s.config Q S F H).mdl) hmys hys.2.1
    d.old.val d.new.val
    (by simpa only [packets, List.length_map, List.length_range, conf, hc] using dov)
    (by simpa only [packets, List.length_map, List.length_range, conf, hc] using dnv)
  rw [routesCost, ← oldv, rel.storage, ← kcv'] at storage
  have discoverConf : (conf s.config Q S F H).discover6 = s.config.discover6 := rfl
  rw [discoverConf] at storage
  have storageEq : (sentFragments6 (conf s.config Q S F H) m req v.val packets
      (addr hp.next) routes).storage + old.val = s.storage.val + charge.val := by
    rw [costSum] at chargev
    omega
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  -- The engine checks exactly the storage and rows of this successor.
  have fitsIff : (sentFragments6 (conf s.config Q S F H) m req v.val packets
      (addr hp.next) routes).Fits (conf s.config Q S F H) ↔
      (Y.val - released.val + charge.val ≤ s.config.state_budget.val ∧
        txs.length + c ≤ Q.val ∧
        (true = true → rxs.length < min H.val 65536) ∧
        (hp.added.isSome = true → xs.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    constructor
    · rintro ⟨g1, -, g3, -, -, -, g7, -, g9, -⟩
      refine ⟨by change _ ≤ s.config.state_budget.val at g1; omega, ?_, ?_, ?_⟩
      · simp only [sentFragments6, List.length_append, List.length_map,
          packets, List.length_range, hmtx] at g3
        simpa only [List.length_map, conf] using g3
      · intro _
        simp only [sentFragments6, List.length_append, List.length_singleton,
          conf, hmr, List.length_map] at g7
        omega
      · intro some
        simp only [sentFragments6, routes, List.length_append, hmxs,
          List.length_map] at g9
        rcases ha : hp.added with _ | r
        · simp [ha] at some
        · simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf] at g9
          omega
    · rintro ⟨g1, g3, g7, g9⟩
      refine ⟨by change _ ≤ s.config.state_budget.val; omega, f2, ?_, f4, f5, f6, ?_, f8,
        ?_, f10⟩
      · simpa only [sentFragments6, packets, List.length_append,
          List.length_map, List.length_range, hmtx, conf] using g3
      · have bound := g7 rfl
        simp only [sentFragments6, List.length_append, List.length_singleton,
          conf, hmr, List.length_map]
        omega
      · simp only [sentFragments6, routes, List.length_append]
        rcases ha : hp.added with _ | r
        · simpa only [ha, Option.map_none, Option.toList_none, List.length_nil,
            Nat.add_zero] using f9
        · have bound := g9 (by simp [ha])
          simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf, hmxs, List.length_map]
          omega
  have hroom := room_for_any inst { s with icmp := X, storage := Y } txs rxs xs
    htx hrx hxs charge released pl.count true hp.added.isSome releasedle under
  rw [hc] at hroom
  by_cases fit : Y.val - released.val + charge.val ≤ s.config.state_budget.val ∧
      txs.length + c ≤ Q.val ∧
      (true = true → rxs.length < min H.val 65536) ∧
      (hp.added.isSome = true → xs.length < H.val)
  · have fitS := fitsIff.mpr fit
    obtain ⟨r1, r2, r3, r4⟩ := fit
    replace hroom : send.Ip.room_for inst { s with icmp := X, storage := Y }
        charge released pl.count true hp.added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst
      { s with icmp := X, storage := Y } xs hxs hp.added r4
    obtain ⟨rcq, uq, ids', htake, hrcq, hinv, hview⟩ := take_id_spec inst
      { s with icmp := X, storage := Y, routes := rts } rxs hrx hcx
      (some (.V6 src dst v)) kd
      (fun _ => by have := r3 rfl; omega) rel.ids.1 (fun _ => by
        change (EntropyProofs.view s.ids).pos + 4 * kd.val ≤ EntropySpec.keystreamLength
        omega)
    obtain ⟨q, D, ps, hloop, hq, hD, inps, bps⟩ := commit_fragments6_loop1_spec bytes
      inst laws hp.next body (some hdr) pl.prefix pl.field pl.length pl.chunk pl.count
      s.config.discover6 d.new h.source h.destination h.protocol h.tos h.hop_limit
      h.dont_fragment h.id h.draws h.options h.options_len v frs
      (fun jj hj => (hfrs jj.val (by rw [← hc]; exact hj)).1 jj rfl)
      (fun j hj => frameIn j (by rw [← hc]; exact hj))
      { s with icmp := X, storage := Y, routes := rts, recent := rcq, id_stamps := uq, ids := ids' }
      txs ys htx (by rw [hc]; simpa using r2) hys
    rw [hc] at hq bps
    have psRows : ps.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) =
        (ps.map (sentBytes bytes)).map (fun bs =>
          (⟨true, bs, m.now + 2 * (conf s.config Q S F H).mdl⟩ : IpSpec.SentPacket)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp'
      obtain ⟨_, pat, pv6⟩ := inps p hp'
      simp only [Function.comp_apply, sentRow, pat, pv6, rel.now]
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
          simp only [history, Bool.true_and, filter_range_ge, packets, ← List.map_drop,
            List.map_map]
          apply List.map_congr_left
          intro k hk
          simp only [Function.comp_apply, frameOctets k
            (List.mem_range.mp (List.mem_of_mem_drop hk))]
        rw [psRows, keptBytes, List.map_map]
        have hy : m.sent.length ≤ H.val := by rw [hmys, List.length_map]; exact hys.2.1
        have hn : d.new.val = m.sent.length + packets.length - H.val -
            min (m.sent.length + packets.length - H.val) m.sent.length := by
          rw [hmys, List.length_map]
          simpa only [history, ↓reduceIte, packets, List.length_map, List.length_range, dov, hc]
            using dnv
        have skip := keepNewest_skip H.val m.sent
          (packets.map (fun p =>
            (⟨true, p.take (IpSpec.quoteRoom true),
              m.now + 2 * (conf s.config Q S F H).mdl⟩ : IpSpec.SentPacket))) hy
          d.new.val (by simpa only [List.length_map] using hn)
        simpa only [packets, List.map_drop, List.map_map, Function.comp_def, conf]
          using skip.symm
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
    obtain ⟨v', hv', vv⟩ := account_spec inst
      { s with
        icmp := X, storage := Y, routes := rts, recent := rcq, id_stamps := uq, ids := ids'
        transmitted := q, sent := D } released charge releasedle r1
    refine ⟨true, { s with
      icmp := X, storage := v', routes := rts, recent := rcq, id_stamps := uq
      ids := ids', transmitted := q, sent := D }, ?_, rfl, rfl,
      HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
    · simp only [hs, hd] at hloop
      simp [hdropped, hkc, hrc, hbase, hcharge, hold, hreleased,
        is_some_eq, hroom, hadd, htake, hloop, hv']
    · simp only [↓reduceIte]
      refine ⟨v.val, packets, addr hp.next, routes, frag, planned, nh, fitS, ?_⟩
      have taken := taken_rows bytes s m rel rxs hrx (some (.V6 src dst v))
      apply sentFragments6_rel bytes s m rel req v.val packets (addr hp.next) routes
        rts rcq uq ids' D q v'
        ⟨xs ++ hp.added.toList, hrts, by
          dsimp only [routes]
          rw [hmxs, List.map_append]; rcases hp.added <;> rfl⟩
        (nh.routes_nodup rel.oneRoute)
        (nh.routes_family rel.routeFamily (fun g mem => by simpa using defaults g mem))
        ⟨_, hrcq, by simpa only [Option.map_some, Option.toList_some, key, rs, rd, mdl_max]
          using taken.1, taken.2.1, taken.2.2⟩
        ⟨hinv, by rw [hview]; exact rel.ids.2⟩
        ⟨_, hD, recordRows, order.drop, fun p hp' =>
          allInside p (List.mem_of_mem_drop hp'), fun p hp' =>
            allBefore p (List.mem_of_mem_drop hp')⟩
        ⟨txs ++ (List.range c).map frs, hq, ?_, ?_⟩ ?_ fitS
      · rw [hmtx, List.map_append]
        congr 1
        dsimp only [packets]
        rw [List.map_map, List.map_map]
        apply List.map_congr_left
        intro k hk
        have kn := frameNext k (List.mem_range.mp hk)
        have kb := frameOctets k (List.mem_range.mp hk)
        simp only [Function.comp_apply, frame, kn, kb]
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact txin f hf
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
          exact frameIn k (List.mem_range.mp hk)
      · rw [vv]
        change _ = Y.val - released.val + charge.val
        omega
  · replace hroom : send.Ip.room_for inst { s with icmp := X, storage := Y }
        charge released pl.count true hp.added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false fit)
    refine ⟨false, { s with icmp := X, storage := Y }, ?_, rfl, rfl,
      HandlesStep.refl _, ?_⟩
    · simp [hdropped, hkc, hrc, hbase, hcharge, hold, hreleased,
        is_some_eq, hroom]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, fun _ id' P' hop' rs' frag' planned' nh' fit' => ?_⟩
      exact fit (fitsIff.mp ((IpSpec.sentFragments6_fits_iff d16 rel.routeFamily defaults split
        frag frag' planned planned' nh nh').mpr fit'))

end Contract

end IpRust

#print axioms IpRust.emtu_s6_frame
#print axioms IpRust.first_free6_frame
#print axioms IpRust.fresh_id6_frame
#print axioms IpRust.fragHead6_packet
#print axioms IpRust.split6_icmp
#print axioms IpRust.chain_icmp
#print axioms IpRust.walk_icmp
#print axioms IpRust.no_plan6
#print axioms IpRust.planned6Packets_icmp
#print axioms IpRust.transmit_icmp_fragments6_spec
