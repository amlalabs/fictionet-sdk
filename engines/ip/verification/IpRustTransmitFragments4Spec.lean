import IpRustTransmitFragments4
import IpFragmentsPlanned4
import IpRustReadFrame

/-! # `transmit_fragments` meets its contract

`transmit_fragments4_spec` discharges `IpRust.TransmitFragments4`
(`IpRustSendFragments4.lean`), the contract of `send.Ip.transmit_fragments`
on RFC 791 3.2's plan for any ICMP header and any storage freed in the same
step, from `transmit_fragments4_any`, which also says what it does past the
stream's room for an Identification: it sends nothing and answers `Busy` or
`Unplanned`.
`send4_within` (`IpRustSend4Within.lean`) is every IPv4 send over it.

The engine `transmit_fragments` runs on is the related engine with another
ICMP queue and more storage; its reads do not look at either
(`next_hop_frame`, `emtu_s4_frame`, `fresh_id_frame`, `room_for_any`). The
fragments it writes are the plan's (`planned_fragments4`), each frame's
octets as `fragment_frame_spec` gives them; its charge is the storage the
spec's `sentFragments4` successor adds (`IpFragmentCharge4`), so its room
check is that successor's `Fits`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (overwrite natBytes withChecksum byteAt slice)

set_option linter.unusedSimpArgs false

namespace IpRust

section Arith

theorem room_after_spec (emtu : U64) (header : Usize) :
    ∃ r : U64, send.room_after emtu header = ok r ∧ r.val = emtu.val - header.val := by
  unfold send.room_after
  have c := cast_u64_usize header
  by_cases g : emtu > UScalar.cast .U64 header
  · have g' : header.val < emtu.val := by have := (UScalar.lt_equiv _ _).mp g; omega
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.sub_spec (x := emtu)
      (y := UScalar.cast .U64 header) (by omega))
    exact ⟨r, by simp only [lift, bind_ok, g, ↓reduceIte, hr], by rw [hrv.1, c]⟩
  · have g' : emtu.val ≤ header.val := by
      have : ¬ (UScalar.cast .U64 header).val < emtu.val := fun e =>
        g ((UScalar.lt_equiv _ _).mpr e)
      omega
    exact ⟨0#u64, by simp only [lift, bind_ok, g, ↓reduceIte], by simp; omega⟩

theorem fragment_room_spec (emtu : U64) (header : Usize) :
    ∃ r : U64, send.fragment_room emtu header = ok r ∧
      r.val = (emtu.val - header.val) / 8 * 8 := by
  obtain ⟨a, ha, hav⟩ := room_after_spec emtu header
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (U64.div_spec (x := a) (y := 8#u64) (by simp))
  have qv : q.val = a.val / 8 := by simpa using hqv
  obtain ⟨p, hp, hpv⟩ := ok_of_spec (U64.mul_spec (x := q) (y := 8#u64)
    (by have := a.hBounds; simp; scalar_tac))
  have pv : p.val = q.val * 8 := by simpa using hpv
  exact ⟨p, by simp [send.fragment_room, ha, hq, hp], by rw [pv, qv, hav]⟩

theorem foldr_sum (t : Nat → Nat) (l : List Nat) :
    l.foldr (fun j acc => acc + t j) 0 = (l.map t).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]; omega

theorem sum_from (g : Nat → Nat) (new : Nat) : ∀ c,
    ((List.range c).map (fun k => if new ≤ k then g k else 0)).sum =
      (((List.range c).drop new).map g).sum
  | 0 => by simp
  | c + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_from g new c]
    by_cases h : new ≤ c
    · rw [List.drop_append_of_le_length (by simp; exact h)]
      simp [h]
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
      simp [h]

theorem sum_add (f g : Nat → Nat) (l : List Nat) :
    (l.map (fun k => f k + g k)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_bound {α : Type} (f : α → Nat) (l : List α) (n : Nat)
    (h : ∀ x ∈ l, f x ≤ n) : (l.map f).sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem fragmentHead_size (G : List UInt8) (id total fo : Nat) (long : 20 ≤ G.length) :
    (fragmentHead G id total fo).length = G.length := by
  unfold fragmentHead withChecksum
  repeat rw [length_overwrite _ _ _ (by simp [overwrite, natBytes_length]; omega)]

theorem filter_range_ge (new c : Nat) :
    (List.range c).filter (fun k => decide (new ≤ k)) = (List.range c).drop new := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : new ≤ c
    · rw [List.drop_append_of_le_length (by simp; exact h)]
      simp [h]
    · rw [List.drop_eq_nil_of_le (by simp; omega),
        List.drop_eq_nil_of_le (by simp; omega)]
      simp [h]

theorem keepNewest_skip {α : Type} (n : Nat) (ys ps : List α) (hy : ys.length ≤ n)
    (new : Nat) (hn : new = ys.length + ps.length - n -
      min (ys.length + ps.length - n) ys.length) :
    IpSpec.keepNewest n (ys ++ ps.drop new) = IpSpec.keepNewest n (ys ++ ps) := by
  by_cases hz : new = 0
  · simp [hz]
  · have kept : ps.length - new = n := by omega
    have removed : ys.length + ps.length - n = ys.length + new := by omega
    simp only [IpSpec.keepNewest, List.length_append, List.length_drop, kept,
      Nat.add_sub_cancel_right, removed, List.drop_append, List.drop_drop]
    simp

end Arith

end IpRust

namespace IpRust

section Contract

variable {B : Type} (bytes : B → List U8)


theorem storageList_sum {α : Type} (f : α → Nat) (xs : List α) :
    IpSpec.storageList f xs = (xs.map (fun x => 1 + f x)).sum := by
  simp [IpSpec.storageList, Admission.charge]

/-- The storage of the spec's `sentFragments4` successor, with the oldest
`old` rows the history drops counted back: the old storage, each packet's
transmit queue row, the prefixes the history keeps of all but the first
`new` packets (with discovery on), the Identification taken and the route
cache as it becomes. `old` and `new` are what `dropped` computes. -/
theorem fragments_storage (cfg : IpSpec.Config) (m : IpSpec.Machine) (req : IpSpec.Send)
    (id : Nat) (packets : List (List UInt8)) (hop : List UInt8) (rs : List IpSpec.Route)
    (ys : List (engine.Sent B)) (life : Nat) (hmys : m.sent = ys.map (sentRow bytes life))
    (hy : ys.length ≤ cfg.historyRows) (old new : Nat)
    (hold : old = min (if cfg.discover4 = true then
      ys.length + packets.length - cfg.historyRows else 0) ys.length)
    (hnew : new = (if cfg.discover4 = true then
      ys.length + packets.length - cfg.historyRows else 0) - old) :
    (m.sentFragments4 cfg req id packets hop rs).storage +
        ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) m.routes =
      m.storage + (packets.map (fun p => 1 + (hop.length + p.length))).sum +
        (if cfg.discover4 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom false))).sum
          else 0) +
        (1 + (IpSpec.Key.v4 req.source req.destination req.protocol id).storage) +
        IpSpec.storageList (fun r => r.destination.length + r.gateway.length) rs := by
  have base := IpSpec.sentFragments4_storage_sum cfg m req id packets hop rs
  have sentSum : IpSpec.storageList (fun p => p.bytes.length) m.sent =
      (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [hmys, storageList_sum, List.map_map]; rfl
  have split : (ys.map (fun p => 1 + (sentBytes bytes p).length)).sum =
      ((ys.take old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have txSum : IpSpec.storageList (fun p => hop.length + p.length) packets =
      (packets.map (fun p => 1 + (hop.length + p.length))).sum := storageList_sum _ _
  have recSum : IpSpec.storageList (fun p => p.bytes.length) (m.record cfg false packets) =
      ((ys.drop old).map (fun p => 1 + (sentBytes bytes p).length)).sum +
        (if cfg.discover4 = true then
          ((packets.drop new).map (fun p => 1 + min p.length (IpSpec.quoteRoom false))).sum
          else 0) := by
    unfold IpSpec.Machine.record
    by_cases d : cfg.discover4 = true
    · simp only [Bool.false_eq_true, ↓reduceIte, d] at hold hnew ⊢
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

/-- EMTU_S is a 32-bit value: a path's estimate or the link MTU, both `u32`,
or 576. -/
theorem emtu_s4_lt {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (src dst : U32)
    (tos : U8) (E : U64) (h : engine.Ip.emtu_s4 inst s src dst tos = ok E) : E.val < 2 ^ 32 := by
  obtain ⟨o, ho, -⟩ := known_mtu_spec inst bytes s m rel (.V4 src) (.V4 dst) tos
  unfold engine.Ip.emtu_s4 at h
  rw [ho, bind_ok] at h
  rcases o with _ | v
  · obtain ⟨b, -, hb⟩ := ok_of_bind_ok _ _ _ h
    split at hb
    · simp only [ok.injEq] at hb
      rw [← hb, UScalar.cast_val_eq]
      have := s.config.mtu4.hBounds
      simp at this ⊢; omega
    · simp only [ok.injEq] at hb
      rw [← hb]; simp
  · simp only [ok.injEq] at h
    rw [← h, UScalar.cast_val_eq]
    have := v.hBounds
    simp at this ⊢; omega

/-- `TransmitFragments4` with the stream's room as a case, not a premise:
inside it, the contract's answer; past it (the run limit), `transmit_fragments`
sends nothing and leaves the engine as it was, answering `Busy`, or
`Unplanned` for a datagram the host cannot fragment. -/
def TransmitFragments4Any : Prop :=
  ∀ {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft) {draft : Draft → List U8},
    BufferLaws bytes inst draft →
  ∀ (s s0 : engine.Ip B Q S F H) (m : IpSpec.Machine), Rel bytes s m →
  ∀ (freed : U64), s0 = { s with icmp := s0.icmp, storage := s0.storage } →
    s0.storage.val = s.storage.val + freed.val →
  ∀ (h : send.Head) (body : types.Held B), HeldIn bytes body →
  ∀ (icmp : Option (Array U8 8#usize)) (src dst : U32),
    h.source = .V4 src → h.destination = .V4 dst → h.options_len.val ≤ 40 →
  ∀ (req : IpSpec.Send), req.source = a4 src → req.destination = a4 dst →
    req.tos = h.tos.val → req.protocol = h.protocol.val → req.dontFragment = false →
    req.hopLimit.getD m.ttl = h.hop_limit.val →
    req.options = octets (h.options.val.take h.options_len.val) →
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true) →
    req.payload = (icmp.map (fun a => octets a.val)).getD [] ++ held bytes body →
    20 + 4 * ((req.options.length + 3) / 4) + req.payload.length ≤ 65535 →
  ∃ r s', send.Ip.transmit_fragments inst s0 h body icmp freed = ok (r, s') ∧
    s'.config = s.config ∧ s'.icmp = s0.icmp ∧ HandlesStep s0 s' ∧
    ((EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength →
      match r with
      | .Sent => ∃ id packets hop routes draws,
          IpSpec.Fragments4 (conf s.config Q S F H) m req id packets ∧
          packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (IpSpec.piece4 p).start,
            (IpSpec.piece4 p).finish)) =
            IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length ∧
          IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
            hop routes ∧
          (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes).Fits
            (conf s.config Q S F H) ∧
          Rel bytes { s' with icmp := s.icmp }
            (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes) ∧
          IpSpec.idChoice .chacha20 (EntropyProofs.view s.ids) (IpSpec.IdTaken m req) =
            some (id, draws) ∧
          EntropyProofs.view s'.ids = (EntropyProofs.view s.ids).skip (4 * draws)
      | .Busy => s' = s0 ∧ IpSpec.Plannable4 (conf s.config Q S F H) m req ∧
          ∀ id packets hop routes, IpSpec.Fragments4 (conf s.config Q S F H) m req id packets →
            packets.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (IpSpec.piece4 p).start,
              (IpSpec.piece4 p).finish)) =
              IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length →
            IpSpec.NextHop (conf s.config Q S F H) m false req.source req.destination req.tos
              hop routes →
            ¬ (m.sentFragments4 (conf s.config Q S F H) req id packets hop routes).Fits
              (conf s.config Q S F H)
      | .Unplanned => s' = s0 ∧ (¬ IpSpec.Plannable4 (conf s.config Q S F H) m req ∨
          ¬ IpSpec.Routable (conf s.config Q S F H) m false req.source req.destination req.tos)) ∧
    (¬ (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength →
      s' = s0 ∧ r ≠ .Sent ∧
      (r = .Unplanned → ¬ IpSpec.Plannable4 (conf s.config Q S F H) m req ∨
        ¬ IpSpec.Routable (conf s.config Q S F H) m false req.source req.destination req.tos))

set_option maxHeartbeats 16000000 in
/-- `transmit_fragments` inside the stream's room and past it
(`TransmitFragments4Any`). -/
theorem transmit_fragments4_any : TransmitFragments4Any bytes := by
  intro Draft Q S F H inst draft laws s s0 m rel freed hs0 hst h body hb icmp src dst hs hd len40
    req rs rd rtos rproto rdf rttl ropt sender hpay total
  obtain ⟨X, Y, rfl⟩ : ∃ X Y, s0 = { s with icmp := X, storage := Y } := ⟨_, _, hs0⟩
  simp only at hst
  -- The request.
  have d4 : req.destination.length = 4 := by rw [rd]; exact length_a4 dst
  have defaults : ∀ g ∈ IpSpec.gateways (conf s.config Q S F H) false, g.length = 4 := by
    intro g mem
    rw [← gatewayList_addr s.config Q S F H] at mem
    obtain ⟨a, am, rfl⟩ := List.mem_map.mp mem
    rw [length_addr, gatewayList_family s.config false a am]; rfl
  have src' : addr h.source = req.source := by rw [hs, rs]; rfl
  have dst' : addr h.destination = req.destination := by rw [hd, rd]; rfl
  have v6 : isV6 h.destination = false := by rw [hd]; rfl
  have o40 : req.options.length ≤ 40 := by
    rw [ropt]; simp only [octets, List.length_map, List.length_take]; omega
  -- The option area every fragment's options come from.
  obtain ⟨olenP, ovalid⟩ := IpSpec.Interface.stampArea_sender_policy_of_valid m.now req.source
    (IpSpec.paddedOptions4 req) (by rw [rs]; exact length_a4 src)
    (IpSpec.paddedOptions4 req).length true le_rfl (by simp; omega) sender
  have orig : IpSpec.originOptions4 m req = IpSpec.stampArea m.now (some req.source) true
      (IpSpec.paddedOptions4 req).length (IpSpec.paddedOptions4 req) := rfl
  have olen : (IpSpec.originOptions4 m req).length = 4 * ((req.options.length + 3) / 4) := by
    rw [orig, olenP]; simp only [IpSpec.paddedOptions4, List.length_append,
      List.length_replicate]; omega
  have ovalid' : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.originOptions4 m req) e true :=
    by rw [orig]; exact ovalid
  have oframed := (IpSpec.Interface.sender_options_facts _ ovalid').1
  have clen : (IpSpec.copiedOptions4 m req).length ≤ (IpSpec.originOptions4 m req).length := by
    unfold IpSpec.copiedOptions4
    exact le_trans (IpSpec.flatten_filter_le _ _) (IpSpec.optionList_flatten_le 40 _)
  -- The next hop.
  obtain ⟨o, ho, hop⟩ := next_hop_spec bytes inst s m rel h.source h.destination h.tos
    (by rw [hs, hd]; rfl)
  rw [src', dst', v6, ← rtos] at hop
  unfold send.Ip.transmit_fragments
  rw [hs, hd] at ho
  simp only [hs, hd, next_hop_frame, ho, bind_ok]
  rcases o with _ | hp
  · exact ⟨.Unplanned, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun _ => ⟨rfl, .inr hop⟩, fun _ => ⟨rfl, nofun, fun _ => .inr hop⟩⟩
  obtain ⟨nh, nfam, nadd⟩ := hop
  have nlen : (addr hp.next).length = 4 := by rw [length_addr, nfam]; rfl
  -- The data and its length.
  have Lv : req.payload.length = (leadOf icmp).length + (held bytes body).length := by
    rw [hpay, List.length_append]; rfl
  have tot' := total
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst body hb
  obtain ⟨lead, hlead, leadv⟩ : ∃ lead : U64,
      (if icmp.isSome = true then ok 8#u64 else ok 0#u64 : Result U64) = ok lead ∧
      lead.val = (leadOf icmp).length := by
    cases icmp <;> exact ⟨_, rfl, by simp [leadOf, octets]⟩
  obtain ⟨len, hlen, lenv⟩ := ok_of_spec (U64.add_spec (x := lead) (y := n)
    (by rw [leadv, hnv, ← Lv]; scalar_tac))
  have lenv' : len.val = req.payload.length := by rw [lenv, leadv, hnv, Lv]
  -- The first header: every option.
  obtain ⟨fe, first1, hw1, fev, emits1, -⟩ := write_head4_spec (Array.repeat 72#usize 0#u8)
    { h with dont_fragment := false, id := 0#u16, draws := 0#u32, ext6 := send.Ext6.None }
    0#usize s.now src dst hs hd len40 m { req with payload := [] } rel.now rs rd rtos rproto
    rdf rttl ropt sender rfl (by show 20 + 4 * ((req.options.length + 3) / 4) + 0 ≤ 65535; omega)
  have fev' : fe.val = 20 + (IpSpec.originOptions4 m req).length := by rw [fev, olen]
  have G1len : ((octets first1.val).take fe.val).length = fe.val := by
    simp [octets]; omega
  have e1 : IpSpec.Emits4 m { req with payload := [] } ((octets first1.val).take fe.val) := by
    convert emits1 using 2; simp
  have area1 : ((octets first1.val).take fe.val).drop 20 = IpSpec.originOptions4 m req := by
    have sl := e1.2.2.2.2.2.2.2.2.2.2.2.2.1
    calc ((octets first1.val).take fe.val).drop 20
        = slice ((octets first1.val).take fe.val) 20 (fe.val - 20) := by
          simp only [slice]
          exact (List.take_of_length_le (by simp only [List.length_drop, G1len]; omega)).symm
      _ = IpSpec.originOptions4 m req := by
          rw [show fe.val - 20 = 20 + 4 * ((req.options.length + 3) / 4) - 20 by rw [fev]]
          exact sl
  -- The copied options and the later header.
  obtain ⟨cp, cn, hcp, cn40, cpv⟩ := copied_options_spec first1 fe (by omega) (by omega)
    (by rw [area1]; exact oframed)
  rw [area1, ← IpSpec.copiedOptions4_eq] at cpv
  have sender2 : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError
      (IpSpec.paddedOptions4 { req with options := IpSpec.copiedOptions4 m req, payload := [] })
      e true := by
    have := IpSpec.copied_sender (IpSpec.originOptions4 m req) (by omega) ovalid'
      (4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) - (IpSpec.copiedOptions4 m req).length)
    simpa [IpSpec.paddedOptions4, IpSpec.copiedOptions4_eq] using this
  obtain ⟨le, later1, hw2, lev, emits2, -⟩ := write_head4_spec (Array.repeat 72#usize 0#u8)
    { h with
        dont_fragment := false, id := 0#u16, draws := 0#u32, options := cp, options_len := cn,
        ext6 := send.Ext6.None }
    0#usize s.now src dst hs hd cn40 m
    { req with options := IpSpec.copiedOptions4 m req, payload := [] } rel.now rs rd rtos rproto
    rdf rttl cpv.symm sender2 rfl
    (by show 20 + 4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) + 0 ≤ 65535; omega)
  have lev' : le.val = 20 + 4 * (((IpSpec.copiedOptions4 m req).length + 3) / 4) := lev
  have G2len : ((octets later1.val).take le.val).length = le.val := by
    simp [octets]; omega
  have e2 : IpSpec.Emits4 m { req with options := IpSpec.copiedOptions4 m req, payload := [] }
      ((octets later1.val).take le.val) := by
    convert emits2 using 2; simp
  -- EMTU_S and the rooms after each header.
  obtain ⟨E, hE, Ev⟩ := emtu_s4_spec inst bytes s m rel src dst h.tos
  have Ev' : E.val = IpSpec.emtuS4 (conf s.config Q S F H) m req.source req.destination
      req.tos := by rw [Ev, rs, rd, rtos]
  obtain ⟨fr1, hfr1, fr1v⟩ := fragment_room_spec E fe
  obtain ⟨fr2, hfr2, fr2v⟩ := fragment_room_spec E le
  rw [hs, hd] at hw1 hw2
  simp only [is_some_eq, hlead, hn, hlen, bind_ok, lift]
  simp [hw1, hcp, hw2, emtu_s4_frame, hE, hfr1, hfr2, lift]
  -- Plannable4 is the engine's room and row checks.
  have planEq : IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length =
      IpSpec.plan4 E.val fe.val le.val req.payload.length := by
    unfold IpSpec.fragmentPlan4; rw [Ev', fev', lev']
  have roomsEq : ∀ x : Nat, (IpSpec.emtuS4 (conf s.config Q S F H) m req.source req.destination
      req.tos - x) = E.val - x := fun x => by rw [Ev']
  have plannable_iff : IpSpec.Plannable4 (conf s.config Q S F H) m req ↔
      8 ≤ fr1.val ∧ 8 ≤ fr2.val ∧
        (IpSpec.fragmentPlan4 (conf s.config Q S F H) m req req.payload.length).length ≤ Q.val := by
    unfold IpSpec.Plannable4
    rw [fr1v, fr2v, roomsEq, roomsEq, fev', lev']
    rfl
  by_cases rooms : 8 ≤ fr1.val ∧ 8 ≤ fr2.val
  swap
  · have cnd : fr1.val < 8 ∨ fr2.val < 8 := by omega
    simp only [cnd, ↓reduceIte]
    have no : ¬ IpSpec.Plannable4 (conf s.config Q S F H) m req :=
      fun pl => rooms ⟨(plannable_iff.mp pl).1, (plannable_iff.mp pl).2.1⟩
    exact ⟨.Unplanned, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun _ => ⟨rfl, .inl no⟩, fun _ => ⟨rfl, nofun, fun _ => .inl no⟩⟩
  have cnd : ¬ (fr1.val < 8 ∨ fr2.val < 8) := by omega
  simp only [cnd, ↓reduceIte]
  -- The plan.
  have F8 : 8 ≤ (E.val - fe.val) / 8 * 8 := by rw [← fr1v]; exact rooms.1
  have T8 : 8 ≤ (E.val - le.val) / 8 * 8 := by rw [← fr2v]; exact rooms.2
  obtain ⟨i2, hi2, i2v⟩ := room_after_spec E fe
  obtain ⟨i3, hi3, i3v⟩ := room_after_spec E le
  obtain ⟨c, hplan, cv⟩ := plan_new_spec len i2 fr1 fr2 i3
    (by rw [fr1v, i2v]; exact Nat.div_mul_le_self _ _) (by omega) (by rw [lenv']; omega)
  have range := IpSpec.plan4_eq_range (L := req.payload.length) F8 T8
  have cv' : c.val = IpSpec.planCount req.payload.length (E.val - fe.val)
      ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8) (E.val - le.val) := by
    rw [cv, lenv', i2v, fr1v, fr2v, i3v]
  have count : (IpSpec.fragmentPlan4 (conf s.config Q S F H) m req
      req.payload.length).length = c.val := by
    rw [planEq, range, List.length_map, List.length_range, cv']
  simp only [hi2, hi3, hplan, bind_ok]
  -- At most Q fragments.
  by_cases many : Q.val < c.val
  · simp only [many, ↓reduceIte]
    have no : ¬ IpSpec.Plannable4 (conf s.config Q S F H) m req :=
      fun pl => by have := (plannable_iff.mp pl).2.2; rw [count] at this; omega
    exact ⟨.Unplanned, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun _ => ⟨rfl, .inl no⟩, fun _ => ⟨rfl, nofun, fun _ => .inl no⟩⟩
  simp only [many, ↓reduceIte]
  have plannable : IpSpec.Plannable4 (conf s.config Q S F H) m req :=
    plannable_iff.mpr ⟨rooms.1, rooms.2, by rw [count]; omega⟩
  -- An empty datagram has no fragments.
  by_cases zero : len = 0#u64
  · simp only [zero, ↓reduceIte]
    refine ⟨.Busy, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun _ => ⟨rfl, plannable, ?_⟩, fun _ => ⟨rfl, nofun, nofun⟩⟩
    intro id' packets' hop' routes' frag _ _ _
    have L0 : req.payload.length = 0 := by rw [← lenv', zero]; rfl
    obtain ⟨_, ne, _, each, _⟩ := frag
    obtain ⟨p, mem⟩ := List.exists_mem_of_ne_nil packets' ne
    have pc := (each p mem).2.2.2.2.2.2.2.2.2.2.2.2.2
    simp only [IpSpec.Fragment.finish] at pc
    omega
  simp only [zero, ↓reduceIte]
  have Lpos : 0 < req.payload.length := by
    rw [← lenv']
    have : len.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq (by simpa using e))
    omega
  -- The Identification. Past the stream's room `fresh_id` finds none: Busy, unchanged.
  by_cases room : (EntropyProofs.view s.ids).pos + 32 ≤ EntropySpec.keystreamLength
  swap
  · simp only [fresh_id_frame, fresh_id_past_end inst s src dst h.protocol room, bind_ok]
    exact ⟨.Busy, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun inside => absurd inside room, fun _ => ⟨rfl, nofun, nofun⟩⟩
  obtain ⟨fo, hfo, fov⟩ := fresh_id_spec inst bytes s m rel src dst h.protocol req rs rd rproto
    room
  simp only [fresh_id_frame, hfo, bind_ok]
  rcases fo with _ | ⟨id, draws⟩
  · have all := fresh_id_none inst bytes s m rel src dst h.protocol req rs rd rproto room hfo
    refine ⟨.Busy, { s with icmp := X, storage := Y }, rfl, rfl, rfl, HandlesStep.refl _,
      fun _ => ⟨rfl, plannable, ?_⟩, fun past => absurd room (by omega)⟩
    intro id' packets' hop' routes' frag _ _ _
    have taken := all id' frag.1
    obtain ⟨_, _, fresh, _⟩ := frag
    simp only [IpSpec.IdTaken, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at taken
    obtain ⟨e, mem, ek, late⟩ := taken
    have := fresh e mem ek
    omega
  have choice : IpSpec.idChoice .chacha20 (EntropyProofs.view s.ids) (IpSpec.IdTaken m req) =
      some (id.val, draws.val) := by rw [← fov]; rfl
  have free : IpSpec.IdTaken m req id.val = false := IpSpec.idChoice_free choice
  have drawsle : draws.val ≤ 8 :=
    choiceOf_draws_le (by unfold IpSpec.idChoice at choice; exact choice)
  -- The headers with the Identification.
  obtain ⟨first2, hp1, pp1⟩ := put16_spec first1 4#usize id (by simp)
  obtain ⟨later2, hp2, pp2⟩ := put16_spec later1 4#usize id (by simp)
  have t1 : (octets first2.val).take fe.val =
      overwrite ((octets first1.val).take fe.val) 4 (natBytes 2 id.val) := by
    have o : octets first2.val = overwrite (octets first1.val) 4 (natBytes 2 id.val) := by
      rw [put_octets pp1 (by simp)]; simp [overwrite, natBytes_length]
    rw [o]; exact take_overwrite _ _ 4 fe.val (by simp [natBytes_length]; omega)
      (by simp [octets]; omega)
  have t2 : (octets later2.val).take le.val =
      overwrite ((octets later1.val).take le.val) 4 (natBytes 2 id.val) := by
    have o : octets later2.val = overwrite (octets later1.val) 4 (natBytes 2 id.val) := by
      rw [put_octets pp2 (by simp)]; simp [overwrite, natBytes_length]
    rw [o]; exact take_overwrite _ _ 4 le.val (by simp [natBytes_length]; omega)
      (by simp [octets]; omega)
  -- Sizes.
  have Esmall := emtu_s4_lt bytes inst s m rel src dst h.tos E hE
  have fe60 : fe.val ≤ 60 := by omega
  have le60 : le.val ≤ 60 := by omega
  have leFe : le.val ≤ fe.val := by
    have := IpSpec.later_header_le m req (by rw [olen]; omega)
    omega
  have hc1 : 0 < c.val := by
    rw [cv']; unfold IpSpec.planCount; split <;> simp
  have lastFacts := IpSpec.plan_facts F8 T8 Lpos (k := c.val - 1) (by rw [← cv']; omega)
  simp only [← cv'] at lastFacts
  have cBound : c.val < 2 ^ 14 := by
    obtain ⟨lt, le', -⟩ := lastFacts
    unfold IpSpec.planStart at lt
    split at lt
    · omega
    · have : (c.val - 1 - 1) * 8 ≤ (c.val - 1 - 1) * ((E.val - le.val) / 8 * 8) :=
        Nat.mul_le_mul_left _ T8
      omega
  -- The planned fragments.
  have first8' : 8 ≤ (IpSpec.emtuS4 (conf s.config Q S F H) m req.source req.destination
      req.tos - ((octets first1.val).take fe.val).length) / 8 * 8 := by rw [← Ev', G1len]; exact F8
  have later8' : 8 ≤ (IpSpec.emtuS4 (conf s.config Q S F H) m req.source req.destination
      req.tos - ((octets later1.val).take le.val).length) / 8 * 8 := by rw [← Ev', G2len]; exact T8
  obtain ⟨frag, planned⟩ := planned_fragments4 (conf s.config Q S F H) m req
    ((octets first1.val).take fe.val) ((octets later1.val).take le.val) id.val e1 e2 o40 ovalid'
    (by have := id.hBounds; simpa using this) free first8' later8' Lpos total
  simp only [← Ev', G1len, G2len, ← cv'] at frag planned
  generalize hpk : (fun k => fragmentHead (if k = 0 then (octets first1.val).take fe.val
      else (octets later1.val).take le.val) id.val
      ((if k = 0 then (octets first1.val).take fe.val else (octets later1.val).take le.val).length +
        (IpSpec.planEnd req.payload.length ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8)
          c.val k - IpSpec.planStart ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8) k))
      (fragmentWord (decide (k + 1 < c.val))
        (IpSpec.planStart ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8) k)) ++
      slice req.payload (IpSpec.planStart ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8) k)
        (IpSpec.planEnd req.payload.length ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8)
          c.val k - IpSpec.planStart ((E.val - fe.val) / 8 * 8) ((E.val - le.val) / 8 * 8) k)) =
    pk at frag planned
  have starts : ∀ k, k < c.val →
      IpSpec.planStart fr1.val fr2.val k <
        IpSpec.planEnd len.val fr1.val fr2.val c.val k ∧
      IpSpec.planEnd len.val fr1.val fr2.val c.val k ≤ len.val := by
    intro k hk
    have facts := IpSpec.plan_facts F8 T8 Lpos (k := k) (by rw [← cv']; exact hk)
    simpa only [fr1v, fr2v, lenv', ← cv'] using And.intro facts.1 facts.2.1
  have fr1small : fr1.val < 2 ^ 32 := by
    have := Nat.div_mul_le_self (E.val - fe.val) 8
    omega
  have fr2small : fr2.val < 2 ^ 32 := by
    have := Nat.div_mul_le_self (E.val - le.val) 8
    omega
  -- Each planned packet is the frame the commit loop constructs.
  have frames : ∀ k, k < c.val → ∃ fr : engine.Frame B,
      (∀ (j : U64) (t : engine.Ip B Q S F H), j.val = k →
        send.Ip.fragment_frame inst t hp.next first2 fe later2 le icmp body
          { length := len, first := fr1, later := fr2, count := c } j = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧ frameBytes bytes fr = pk k := by
    intro k hk
    let j : U64 := UScalar.ofNatCore k (by scalar_tac)
    have jv : j.val = k := rfl
    have mulBound : fr1.val + (j.val + 1) * fr2.val < 2 ^ 64 := by
      have := Nat.mul_le_mul (show j.val + 1 ≤ 2 ^ 14 by omega)
        (show fr2.val ≤ 2 ^ 32 by omega)
      omega
    obtain ⟨a, ha, av⟩ := plan_start_spec
      { length := len, first := fr1, later := fr2, count := c } j (by
        have := Nat.mul_le_mul_right fr2.val (show j.val ≤ j.val + 1 by omega)
        exact lt_of_le_of_lt (Nat.add_le_add_left this _) mulBound)
    obtain ⟨b, hb', bv⟩ := plan_end_spec
      { length := len, first := fr1, later := fr2, count := c } j (by omega) mulBound
    simp only [jv, fr1v, fr2v, lenv'] at av bv
    have facts := IpSpec.plan_facts F8 T8 Lpos (k := k) (by rw [← cv']; exact hk)
    simp only [← cv'] at facts
    have lead8 : (leadOf icmp).length ≤ 8 := by cases icmp <;> simp [leadOf, octets]
    have azero : k = 0 → a.val = 0 := by
      intro kz; rw [av]; simp [IpSpec.planStart, kz]
    have alead : k ≠ 0 → (leadOf icmp).length ≤ a.val := by
      intro kn; rw [av]; simp only [IpSpec.planStart, kn, ↓reduceIte]; omega
    have blead : k = 0 → (leadOf icmp).length ≤ b.val := by
      intro kz
      rw [bv]; unfold IpSpec.planEnd
      split
      · omega
      · simp only [IpSpec.planStart, kz, ↓reduceIte, Nat.zero_add]; omega
    obtain ⟨fr, hfr, fin, fnext, fbytes⟩ := fragment_frame_spec bytes inst laws s hp.next
      first2 later2 fe le icmp body hb
      { length := len, first := fr1, later := fr2, count := c } j a b ha hb' (by omega)
      (by omega) fe60 (by omega) le60 (by omega) (by omega)
      (by simpa only [jv] using azero) (by simpa only [jv] using alead)
      (by simpa only [jv] using blead)
      (by split <;> omega) (by omega) (by omega)
    refine ⟨fr, ?_, fin, fnext, ?_⟩
    · intro j' t hj
      have jj : j' = j := UScalar.eq_of_val_eq (by omega)
      subst j'
      have same : send.Ip.fragment_frame inst t hp.next first2 fe later2 le icmp body
          { length := len, first := fr1, later := fr2, count := c } j =
          send.Ip.fragment_frame inst s hp.next first2 fe later2 le icmp body
            { length := len, first := fr1, later := fr2, count := c } j := by
        unfold send.Ip.fragment_frame; rfl
      exact same.trans hfr
    · rw [fbytes, ← hpk]
      simp only [jv, av, bv, fr1v, fr2v, lenv']
      rw [show req.payload = leadOf icmp ++ held bytes body from hpay]
      by_cases kz : k = 0 <;>
        simp only [kz, ↓reduceIte, t1, t2, G1len, G2len, fragmentHead]
  obtain ⟨fr0, -⟩ := frames 0 hc1
  have allFrames : ∀ k, ∃ fr : engine.Frame B, k < c.val →
      (∀ (j : U64) (t : engine.Ip B Q S F H), j.val = k →
        send.Ip.fragment_frame inst t hp.next first2 fe later2 le icmp body
          { length := len, first := fr1, later := fr2, count := c } j = ok fr) ∧
      FrameIn bytes fr ∧ fr.next_hop = hp.next ∧ frameBytes bytes fr = pk k := by
    intro k
    by_cases hk : k < c.val
    · obtain ⟨fr, hf⟩ := frames k hk
      exact ⟨fr, fun _ => hf⟩
    · exact ⟨fr0, fun h => (hk h).elim⟩
  choose frs hfrs using allFrames
  have frameRun : ∀ (j : U64) (t : engine.Ip B Q S F H), j.val < c.val →
      send.Ip.fragment_frame inst t hp.next first2 fe later2 le icmp body
        { length := len, first := fr1, later := fr2, count := c } j = ok (frs j.val) := by
    intro j t hj
    exact (hfrs j.val hj).1 j t rfl
  have frameIn : ∀ k, k < c.val → FrameIn bytes (frs k) :=
    fun k hk => (hfrs k hk).2.1
  have frameNext : ∀ k, k < c.val → (frs k).next_hop = hp.next :=
    fun k hk => (hfrs k hk).2.2.1
  have frameOctets : ∀ k, k < c.val → frameBytes bytes (frs k) = pk k :=
    fun k hk => (hfrs k hk).2.2.2
  have packetLength : ∀ k, k < c.val → (pk k).length =
      (if k = 0 then fe.val else le.val) +
        (IpSpec.planEnd len.val fr1.val fr2.val c.val k -
          IpSpec.planStart fr1.val fr2.val k) := by
    intro k hk
    have bounds := starts k hk
    rw [← hpk]
    have long : 20 ≤ (if k = 0 then (octets first1.val).take fe.val
        else (octets later1.val).take le.val).length := by
      split <;> simp only [G1len, G2len] <;> omega
    rw [List.length_append, fragmentHead_size _ _ _ _ long]
    simp only [slice, List.length_take, List.length_drop]
    simp only [fr1v, fr2v, lenv'] at bounds ⊢
    rw [Nat.min_eq_left (by omega)]
    split <;> simp only [G1len, G2len]
  -- Charge only the prefixes the history retains.
  obtain ⟨ys, hys, hmys, yorder, yin, ytime⟩ := rel.sent
  obtain ⟨d, hdropped, dov, dnv⟩ := dropped_spec inst
    { s with icmp := X, storage := Y } ys hys s.config.discover4 c
  obtain ⟨kc, hkc, kcv⟩ := key_charge_spec (some (.V4 src dst h.protocol id))
  have kcv' : kc.val = 1 + (IpSpec.Key.v4 req.source req.destination req.protocol id.val).storage :=
    by simpa only [Option.map_some, Option.getD_some, key, rs, rd, rproto] using kcv
  have kcle : kc.val = 9 := by
    rw [kcv', IpSpec.Key.storage, rs, rd, length_a4, length_a4]
  obtain ⟨rc, hrc, rcv⟩ := route_charge_spec hp.added
  have rcle : rc.val ≤ 33 := by
    rw [rcv]; rcases hp.added with _ | r
    · simp
    · simp only [Option.map_some, Option.getD_some, route, length_addr]
      split <;> split <;> omega
  obtain ⟨base, hbase, basev⟩ := ok_of_spec (U64.add_spec (x := kc) (y := rc)
    (by scalar_tac))
  let cost := fun k => 1 + (addr hp.next).length +
    ((if k = 0 then fe.val else le.val) +
      (IpSpec.planEnd len.val fr1.val fr2.val c.val k - IpSpec.planStart fr1.val fr2.val k)) +
    (if s.config.discover4 ∧ d.new.val ≤ k then
      1 + min ((if k = 0 then fe.val else le.val) +
        (IpSpec.planEnd len.val fr1.val fr2.val c.val k -
          IpSpec.planStart fr1.val fr2.val k)) 548 else 0)
  have costBound : ((List.range c.val).map cost).sum ≤ c.val * 66149 := by
    have bound := sum_map_bound cost (List.range c.val) 66149 (by
      intro k hk
      have b := starts k (List.mem_range.mp hk)
      dsimp only [cost]
      rw [nlen]
      split <;> split <;> omega)
    simpa only [List.length_range] using bound
  obtain ⟨charge, hcharge, chargev⟩ := transmit_fragments_loop0_spec hp.next fe le
    len fr1 fr2 c s.config.discover4 d fe60 le60 (by omega) (by omega)
    fr1small fr2small (by omega) starts 0#u64 base (by simp) (by
      change base.val + (List.range' 0 (c.val - 0)).foldr
        (fun j acc => acc + cost j) 0 < 2 ^ 64
      rw [Nat.sub_zero, ← List.range_eq_range', foldr_sum]
      have mul := Nat.mul_le_mul_right 66149 (show c.val ≤ 2 ^ 14 by omega)
      omega)
  replace chargev : charge.val = kc.val + rc.val + ((List.range c.val).map cost).sum := by
    simpa only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range', foldr_sum,
      Nat.zero_add, basev] using chargev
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
  let packets := (List.range c.val).map pk
  let routes := m.routes ++ (hp.added.map route).toList
  have txCosts : (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum =
      ((List.range c.val).map (fun k => 1 + (addr hp.next).length +
        ((if k = 0 then fe.val else le.val) +
          (IpSpec.planEnd len.val fr1.val fr2.val c.val k -
            IpSpec.planStart fr1.val fr2.val k)))).sum := by
    dsimp only [packets]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply]
    rw [packetLength k (List.mem_range.mp hk), Nat.add_assoc]
  have keptCosts : ((packets.drop d.new.val).map
      (fun p => 1 + min p.length (IpSpec.quoteRoom false))).sum =
      (((List.range c.val).drop d.new.val).map (fun k => 1 +
        min ((if k = 0 then fe.val else le.val) +
          (IpSpec.planEnd len.val fr1.val fr2.val c.val k -
            IpSpec.planStart fr1.val fr2.val k)) 548)).sum := by
    dsimp only [packets]
    rw [← List.map_drop, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp_apply]
    rw [packetLength k (List.mem_range.mp (List.mem_of_mem_drop hk))]
    rfl
  have costSum : ((List.range c.val).map cost).sum =
      (packets.map (fun p => 1 + ((addr hp.next).length + p.length))).sum +
        (if s.config.discover4 = true then ((packets.drop d.new.val).map
          (fun p => 1 + min p.length (IpSpec.quoteRoom false))).sum else 0) := by
    rw [txCosts, keptCosts]
    dsimp only [cost]
    rw [sum_add]
    congr 1
    by_cases history : s.config.discover4 = true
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
  have storage := fragments_storage bytes (conf s.config Q S F H) m req id.val packets
    (addr hp.next) routes ys (2 * (conf s.config Q S F H).mdl) hmys hys.2.1
    d.old.val d.new.val
    (by simpa only [packets, List.length_map, List.length_range, conf] using dov)
    (by simpa only [packets, List.length_map, List.length_range, conf] using dnv)
  rw [routesCost, ← oldv, rel.storage, ← kcv'] at storage
  have discoverConf : (conf s.config Q S F H).discover4 = s.config.discover4 := rfl
  rw [discoverConf] at storage
  have storageEq : (m.sentFragments4 (conf s.config Q S F H) req id.val packets
      (addr hp.next) routes).storage + old.val = s.storage.val + charge.val := by
    rw [costSum] at chargev
    omega
  obtain ⟨txs, htx, hmtx, txin⟩ := rel.transmitted
  obtain ⟨rxs, ⟨hrx, hcx⟩, hmr, -, -⟩ := rel.recent
  obtain ⟨xs, hxs, hmxs⟩ := rel.routes
  -- The engine checks exactly the storage and rows of this successor.
  have fitsIff : (m.sentFragments4 (conf s.config Q S F H) req id.val packets
      (addr hp.next) routes).Fits (conf s.config Q S F H) ↔
      (Y.val - released.val + charge.val ≤ s.config.state_budget.val ∧
        txs.length + c.val ≤ Q.val ∧
        (true = true → rxs.length < min H.val 65536) ∧
        (hp.added.isSome = true → xs.length < H.val)) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    constructor
    · rintro ⟨g1, -, g3, -, -, -, g7, -, g9, -⟩
      refine ⟨by change _ ≤ s.config.state_budget.val at g1; omega, ?_, ?_, ?_⟩
      · simp only [IpSpec.Machine.sentFragments4, List.length_append, List.length_map,
          packets, List.length_range, hmtx] at g3
        simpa only [List.length_map, conf] using g3
      · intro _
        simp only [IpSpec.Machine.sentFragments4, List.length_append, List.length_singleton,
          conf, hmr, List.length_map] at g7
        omega
      · intro some
        simp only [IpSpec.Machine.sentFragments4, routes, List.length_append, hmxs,
          List.length_map] at g9
        rcases ha : hp.added with _ | r
        · simp [ha] at some
        · simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf] at g9
          omega
    · rintro ⟨g1, g3, g7, g9⟩
      refine ⟨by change _ ≤ s.config.state_budget.val; omega, f2, ?_, f4, f5, f6, ?_, f8,
        ?_, f10⟩
      · simpa only [IpSpec.Machine.sentFragments4, packets, List.length_append,
          List.length_map, List.length_range, hmtx, conf] using g3
      · have bound := g7 rfl
        simp only [IpSpec.Machine.sentFragments4, List.length_append, List.length_singleton,
          conf, hmr, List.length_map]
        omega
      · simp only [IpSpec.Machine.sentFragments4, routes, List.length_append]
        rcases ha : hp.added with _ | r
        · simpa only [ha, Option.map_none, Option.toList_none, List.length_nil,
            Nat.add_zero] using f9
        · have bound := g9 (by simp [ha])
          simp only [ha, Option.map_some, Option.toList_some, List.length_singleton,
            conf, hmxs, List.length_map]
          omega
  have hroom := room_for_any inst { s with icmp := X, storage := Y } txs rxs xs
    htx hrx hxs charge released c true hp.added.isSome releasedle under
  by_cases fit : Y.val - released.val + charge.val ≤ s.config.state_budget.val ∧
      txs.length + c.val ≤ Q.val ∧
      (true = true → rxs.length < min H.val 65536) ∧
      (hp.added.isSome = true → xs.length < H.val)
  · have fitS := fitsIff.mpr fit
    obtain ⟨r1, r2, r3, r4⟩ := fit
    replace hroom : send.Ip.room_for inst { s with icmp := X, storage := Y }
        charge released c true hp.added.isSome = ok true := by
      rw [hroom]; exact congrArg ok (decide_eq_true ⟨r1, r2, r3, r4⟩)
    obtain ⟨rts, hadd, hrts⟩ := add_route_spec inst
      { s with icmp := X, storage := Y } xs hxs hp.added r4
    obtain ⟨rcq, uq, ids', htake, hrcq, hinv, hview⟩ := take_id_spec inst
      { s with icmp := X, storage := Y, routes := rts } rxs hrx hcx
      (some (.V4 src dst h.protocol id)) draws
      (fun _ => by have := r3 rfl; omega) rel.ids.1 (fun _ => by
        change (EntropyProofs.view s.ids).pos + 4 * draws.val ≤ EntropySpec.keystreamLength
        omega)
    obtain ⟨q, D, ps, hloop, hq, hD, inps, bps⟩ := transmit_fragments_loop1_spec bytes
      inst laws body icmp hp.next first2 later2 fe le len fr1 fr2 c s.config.discover4
      d.new frs frameRun frameIn c.val 0#u64
      { s with icmp := X, storage := Y, routes := rts, recent := rcq, id_stamps := uq, ids := ids' }
      txs ys (by simp) (by simp) htx (by simpa using r2) hys
    simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range'] at hq bps
    have psRows : ps.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) =
        (ps.map (sentBytes bytes)).map (fun bs =>
          (⟨false, bs, m.now + 2 * (conf s.config Q S F H).mdl⟩ : IpSpec.SentPacket)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp'
      obtain ⟨_, pat, pv6⟩ := inps p hp'
      simp only [Function.comp_apply, sentRow, pat, pv6, rel.now]
    have recordRows : m.record (conf s.config Q S F H) false packets =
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
      simp only [Bool.false_eq_true, ↓reduceIte, discoverConf]
      by_cases history : s.config.discover4 = true
      · simp only [history, ↓reduceIte]
        have keptBytes : ps.map (sentBytes bytes) = (packets.drop d.new.val).map
            (fun p => p.take (IpSpec.quoteRoom false)) := by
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
          simpa only [history, ↓reduceIte, packets, List.length_map, List.length_range, dov]
            using dnv
        -- Skipping the new packets the history drops preserves its newest rows.
        have skip := keepNewest_skip H.val m.sent
          (packets.map (fun p =>
            (⟨false, p.take (IpSpec.quoteRoom false),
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
    obtain ⟨v, hv, vv⟩ := account_spec inst
      { s with
        icmp := X, storage := Y, routes := rts, recent := rcq, id_stamps := uq, ids := ids'
        transmitted := q, sent := D } released charge releasedle r1
    refine ⟨.Sent, { s with
      icmp := X, storage := v, routes := rts, recent := rcq, id_stamps := uq
      ids := ids', transmitted := q, sent := D }, ?_, rfl, rfl,
      HandlesStep.of_same rfl rfl rfl rfl, fun _ => ?_, fun past => absurd room (by omega)⟩
    · simp only [uncurry_apply_pair, hp1, hp2, hdropped, hkc, hrc, hbase, hcharge, hold, hreleased,
        is_some_eq, hroom, hadd, htake, hloop, hv, bind_ok, ↓reduceIte]
    · refine ⟨id.val, packets, frag, planned, addr hp.next, routes, nh, fitS,
        ?_, draws.val, choice, ?_⟩
      · have taken := taken_rows bytes s m rel rxs hrx
          (some (.V4 src dst h.protocol id))
        apply sentFragments4_rel bytes s m rel req id.val packets (addr hp.next) routes
          rts rcq uq ids' D q v
          ⟨xs ++ hp.added.toList, hrts, by
            dsimp only [routes]
            rw [hmxs, List.map_append]; rcases hp.added <;> rfl⟩
          (nh.routes_nodup rel.oneRoute) (nh.routes_family rel.routeFamily defaults)
          ⟨_, hrcq, by simpa only [Option.map_some, Option.toList_some, key, rs, rd,
            rproto] using taken.1, taken.2.1, taken.2.2⟩
          ⟨hinv, by rw [hview]; exact rel.ids.2⟩
          ⟨_, hD, recordRows, order.drop, fun p hp' =>
            allInside p (List.mem_of_mem_drop hp'), fun p hp' =>
              allBefore p (List.mem_of_mem_drop hp')⟩
          ⟨txs ++ (List.range c.val).map frs, hq, ?_, ?_⟩ ?_ fitS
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
      · simpa only [Option.isSome_some, ↓reduceIte] using hview
  · replace hroom : send.Ip.room_for inst { s with icmp := X, storage := Y }
        charge released c true hp.added.isSome = ok false := by
      rw [hroom]; exact congrArg ok (decide_eq_false fit)
    refine ⟨.Busy, { s with icmp := X, storage := Y }, ?_, rfl, rfl,
      HandlesStep.refl _, fun _ => ⟨rfl, plannable, ?_⟩, fun past => absurd room (by omega)⟩
    · simp only [uncurry_apply_pair, hp1, hp2, hdropped, hkc, hrc, hbase, hcharge, hold, hreleased,
        is_some_eq, hroom, bind_ok, Bool.false_eq_true, ↓reduceIte]
    · intro id' packets' hop' routes' frag' planned' nh' fit'
      exact fit (fitsIff.mp ((IpSpec.sentFragments4_fits_iff d4 rel.routeFamily defaults
        frag frag' planned planned' nh nh').mpr fit'))

/-- `transmit_fragments` meets its contract (`TransmitFragments4`). -/
theorem transmit_fragments4_spec : TransmitFragments4 bytes := by
  intro Draft Q S F H inst draft laws s s0 m rel freed hs0 hst h body hb icmp src dst hs hd len40
    req rs rd rtos rproto rdf rttl ropt sender hpay total room
  obtain ⟨r, s', run, cfg, icmp', handles, inside, -⟩ := transmit_fragments4_any bytes inst laws
    s s0 m rel freed hs0 hst h body hb icmp src dst hs hd len40 req rs rd rtos rproto rdf rttl
    ropt sender hpay total
  exact ⟨r, s', run, cfg, icmp', handles, inside room⟩

end Contract

end IpRust

#print axioms IpRust.room_after_spec
#print axioms IpRust.fragment_room_spec
#print axioms IpRust.fragments_storage
#print axioms IpRust.transmit_fragments4_any
#print axioms IpRust.transmit_fragments4_spec
