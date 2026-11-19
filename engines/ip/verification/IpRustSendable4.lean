import IpRustSendOptions
import IpRustNextHop
import IpRustCharge

/-! # Whether an IPv4 send may go: `sendable4`

`send.Ip.sendable4 r src dst emtu` (`src/send.rs`) decides `IpSpec.Sendable4`
with EMTU_S `emtu`. `send` passes the path's EMTU_S for a datagram that goes
out whole and 65535 for one that may go in fragments; `probe` passes the
probe size (`ProbeSendable`: `Sendable4` with the path's estimate set to it).

`sendable4_at`: for any spec state `m'` with the related state's route cache
whose EMTU_S for the request's path is `emtu`, the engine's answer is
`Sendable4 cfg m' (send bytes r)`, on every request inside its buffers.
`sendable4_whole` instantiates it at the related state and `emtu_s4`,
`sendable4_set` at the related state with the path's estimate set to `mtu`
(the fragments' 65535, the probe's size). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- `beyond` is the sum compared, with no sum formed. -/
theorem beyond_spec (h p l : U64) :
    send.beyond h p l = ok (decide (l.val < h.val + p.val)) := by
  unfold send.beyond
  by_cases hp : p > l
  · have lt : l.val < p.val := (UScalar.lt_equiv _ _).mp hp
    simp only [hp, ↓reduceIte]
    exact congrArg ok (decide_eq_true (by omega)).symm
  · have le : p.val ≤ l.val := by
      have : ¬ l.val < p.val := fun c => hp ((UScalar.lt_equiv _ _).mpr c)
      omega
    obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := l) (y := p) le)
    simp only [hp, ↓reduceIte, hd, bind_ok]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, gt_iff_lt]
    rw [UScalar.lt_equiv]
    omega

theorem emtuS4_setPathMtu (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8)
    (tos mtu : Nat) :
    IpSpec.emtuS4 cfg (m.setPathMtu false src dst tos mtu) src dst tos = mtu := by
  have hfind : ((m.setPathMtu false src dst tos mtu).pathMtu.find?
      (·.on false src dst tos)) = some ⟨false, src, dst, IpSpec.routeTos false tos, mtu,
        none, none, none, none⟩ := by
    simp only [IpSpec.Machine.setPathMtu]
    rw [List.find?_append]
    have : (m.pathMtu.filter (fun e => !e.on false src dst tos)).find?
        (·.on false src dst tos) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_filter, Bool.not_eq_true'] at hx
      simp [hx.2]
    rw [this]
    simp [IpSpec.PathMtu.on]
  simp [IpSpec.emtuS4, IpSpec.Machine.knownMtu, hfind]

theorem routable_routes {cfg : IpSpec.Config} {m m' : IpSpec.Machine}
    (routes : m'.routes = m.routes) (v6 : Bool) (src dst : List UInt8) (tos : Nat) :
    IpSpec.Routable cfg m' v6 src dst tos ↔ IpSpec.Routable cfg m v6 src dst tos := by
  simp only [IpSpec.Routable, IpSpec.Machine.route, routes]

theorem routable_of_nextHop {cfg : IpSpec.Config} {m : IpSpec.Machine} {v6 : Bool}
    {src dst hop : List UInt8} {tos : Nat} {rs : List IpSpec.Route}
    (h : IpSpec.NextHop cfg m v6 src dst tos hop rs) : IpSpec.Routable cfg m v6 src dst tos := by
  cases h with
  | direct here => exact .inl here
  | cached g _ found => exact .inr (.inl (by rw [found]; simp))
  | default g _ _ usable =>
    refine .inr (.inr ?_)
    intro e
    have := usable.1
    rw [e] at this
    simp at this

/-! ## The address, protocol and TTL clauses -/

theorem this_zero (x y : U32) (hy : y.val = x.val / 16777216) :
    decide (y = 0#u32) = IpSpec.thisNetwork4 (a4 x) := by
  simp only [IpSpec.thisNetwork4, byte0_a4, u_eq, hy]
  rfl

theorem this_ne (x y : U32) (hy : y.val = x.val / 16777216) :
    (y != 0#u32) = !IpSpec.thisNetwork4 (a4 x) := by
  rw [← this_zero x y hy]
  cases e : decide (y = 0#u32) <;> simp_all [bne]

theorem icmp_kind (proto kind : U8) :
    (decide (proto = 1#u8) && (decide (kind = 3#u8) || decide (kind = 4#u8) ||
      decide (kind = 5#u8) || decide (kind = 11#u8) || decide (kind = 12#u8))) =
      (decide (proto.val = 1) && IpSpec.icmpError4 kind.val) := by
  simp only [u_eq, IpSpec.icmpError4]
  rfl

theorem ttl_zero (h : Option U8) :
    decide (core.option.Option.unwrap_or h 1#u8 = 0#u8) = decide (h.map (·.val) = some 0) := by
  cases h with
  | none => simp [core.option.Option.unwrap_or]
  | some v => simp [core.option.Option.unwrap_or, u_eq]

theorem assured_val (h : Option U32) :
    (UScalar.cast .U64 (core.option.Option.unwrap_or h 576#u32)).val =
      (h.map (·.val)).getD 576 := by
  cases h with
  | none => simp [core.option.Option.unwrap_or]
  | some v => simp [core.option.Option.unwrap_or]

/-- The engine's one Boolean test of the address, protocol and TTL clauses
of `Sendable4` (RFC 1122 3.2.1.3, 3.2.1.7, 3.2.2), with its atoms read as
the spec's. -/
theorem address_clauses (L Ts V E Td Lb : Bool) (init : Bool) (proto : Nat)
    (hop : Option Nat) (small : ∀ v, hop = some v → v ≤ 255) :
    ((L || (init && Ts)) && V && !(decide (proto = 1) && E) && !Td && !Lb &&
        !decide (hop = some 0)) = true ↔
      (L || (init && Ts)) = true ∧ V = true ∧ (proto = 1 → E = false) ∧ Td = false ∧
        Lb = false ∧ (∀ v, hop = some v → 0 < v ∧ v ≤ 255) := by
  have hz : (∀ v, hop = some v → 0 < v ∧ v ≤ 255) ↔ hop ≠ some 0 := by
    constructor
    · intro h e; have := (h 0 e).1; omega
    · intro h v e
      refine ⟨Nat.pos_of_ne_zero fun z => h (z ▸ e), small v e⟩
  rw [hz]
  by_cases p1 : proto = 1 <;> cases L <;> cases init <;> cases Ts <;> cases V <;> cases E <;>
    cases Td <;> cases Lb <;> simp [p1]

/-! ## The whole test -/

section Sendable

variable {B : Type} (bytes : B → List U8)

/-- `sendable4` with EMTU_S `emtu` decides `Sendable4` for any spec state
`m'` with the related state's route cache whose EMTU_S for the request's
path is `emtu`, on every request inside its buffers. -/
theorem sendable4_at {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m' : IpSpec.Machine) (rel : Rel bytes s m)
    (routes : m'.routes = m.routes) (r : engine.Send B) (hin : SendIn bytes r) (src dst : U32)
    (hs : r.source = .V4 src) (hd : r.destination = .V4 dst) (emtu : U64)
    (he : IpSpec.emtuS4 (conf s.config Q S F H) m' (a4 src) (a4 dst) r.tos.val = emtu.val) :
    ∃ b, send.Ip.sendable4 inst s r src dst emtu = ok b ∧
      (b = true ↔ IpSpec.Sendable4 (conf s.config Q S F H) m' (send bytes r)) := by
  obtain ⟨pl, hpl, hplv⟩ := held_bytes bytes laws r.payload hin.2
  obtain ⟨ol, hol, holv⟩ := held_bytes bytes laws r.options hin.1
  obtain ⟨kind, hk, hkv⟩ := byte_at_spec pl 0#usize
  obtain ⟨i, hi, hiv⟩ := shift24 src
  obtain ⟨i1, hi1, hi1v⟩ := shift24 dst
  have vs : (send bytes r).source = a4 src := by simp [send, hs, addr]
  have vd : (send bytes r).destination = a4 dst := by simp [send, hd, addr]
  have v6 : (send bytes r).ipv6 = false := by simp [send, hd, isV6]
  have vp : (send bytes r).payload = held bytes r.payload := rfl
  have vo : (send bytes r).options = held bytes r.options := rfl
  have vh : (send bytes r).hopLimit = r.hop_limit.map (·.val) := rfl
  have vk : kind.val = FictionetSpec.Ip.byteAt (send bytes r).payload 0 := by
    rw [hkv, hplv, vp]; rfl
  have small : ∀ v, (send bytes r).hopLimit = some v → v ≤ 255 := by
    intro v e
    rw [vh] at e
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp e
    scalar_tac
  have addrs := address_clauses ((conf s.config Q S F H).local4 (a4 src))
    (IpSpec.thisNetwork4 (a4 src)) (IpSpec.validSource4 (conf s.config Q S F H) (a4 src))
    (IpSpec.icmpError4 kind.val) (IpSpec.thisNetwork4 (a4 dst)) (IpSpec.loopback4 (a4 dst))
    r.initializing r.protocol.val ((send bytes r).hopLimit) small
  unfold send.Ip.sendable4
  simp only [local4_spec s.config Q S F H, hi, hpl, hk, valid_source4_spec s.config Q S F H,
    hi1, loopback4_spec, bind_ok, lift, this_zero src i hiv, this_ne dst i1 hi1v, icmp_kind,
    decide_not, Bool.decide_eq_true, ttl_zero]
  rw [← vh]
  -- The Sendable4 clauses, regrouped.
  have unfold4 : IpSpec.Sendable4 (conf s.config Q S F H) m' (send bytes r) ↔
      (((conf s.config Q S F H).local4 (send bytes r).source ||
          ((send bytes r).initializing && IpSpec.thisNetwork4 (send bytes r).source)) = true ∧
        IpSpec.validSource4 (conf s.config Q S F H) (send bytes r).source = true ∧
        ((send bytes r).protocol = 1 →
          IpSpec.icmpError4 (FictionetSpec.Ip.byteAt (send bytes r).payload 0) = false) ∧
        IpSpec.thisNetwork4 (send bytes r).destination = false ∧
        IpSpec.loopback4 (send bytes r).destination = false ∧
        (∀ v, (send bytes r).hopLimit = some v → 0 < v ∧ v ≤ 255)) ∧
      HeaderOK4 (conf s.config Q S F H) m' (send bytes r) ∧
      20 + 4 * (((send bytes r).options.length + 3) / 4) + (send bytes r).payload.length ≤
        min (IpSpec.emtuS4 (conf s.config Q S F H) m' (send bytes r).source
          (send bytes r).destination (send bytes r).tos) 65535 ∧
      ((conf s.config Q S F H).discover4 = true →
        20 + 4 * (((send bytes r).options.length + 3) / 4) + (send bytes r).payload.length ≤
          (send bytes r).receiverLimit.getD 576) ∧
      IpSpec.Routable (conf s.config Q S F H) m' false (send bytes r).source
        (send bytes r).destination (send bytes r).tos := by
    have l4 : (send bytes r).source.length = 4 := by rw [vs]; simp [a4, FictionetSpec.Ip.natBytes]
    have l4' : (send bytes r).destination.length = 4 := by
      rw [vd]; simp [a4, FictionetSpec.Ip.natBytes]
    have tos : (send bytes r).tos ≤ 255 := by simp only [send]; scalar_tac
    have pr : (send bytes r).protocol ≤ 255 := by simp only [send]; scalar_tac
    simp only [IpSpec.Sendable4, HeaderOK4]
    constructor
    · rintro ⟨-, -, -, a, b, c, d, e, f, -, -, g, h, i, j, k, l, n⟩
      exact ⟨⟨a, b, c, d, e, f⟩, ⟨g, h, i, j⟩, k, l, n⟩
    · rintro ⟨⟨a, b, c, d, e, f⟩, ⟨g, h, i, j⟩, k, l, n⟩
      exact ⟨v6, l4, l4', a, b, c, d, e, f, tos, pr, g, h, i, j, k, l, n⟩
  rw [unfold4, vs, vd]
  have vproto : (send bytes r).protocol = r.protocol.val := rfl
  have vinit : (send bytes r).initializing = r.initializing := rfl
  rw [vproto, vinit, ← vk]
  by_cases cond : (((conf s.config Q S F H).local4 (a4 src) ||
      (r.initializing && IpSpec.thisNetwork4 (a4 src))) &&
      IpSpec.validSource4 (conf s.config Q S F H) (a4 src) &&
      !(decide (r.protocol.val = 1) && IpSpec.icmpError4 kind.val) &&
      !IpSpec.thisNetwork4 (a4 dst) && !IpSpec.loopback4 (a4 dst) &&
      !decide ((send bytes r).hopLimit = some 0)) = true
  · have a := addrs.mp cond
    rw [ite_yes cond]
    simp only [hol, bind_ok]
    obtain ⟨res, hres, hok, hlen⟩ := header_end4_spec inst s m' ol src dst (send bytes r)
      (by rw [vo, holv]) vs vd
    rw [hres, bind_ok]
    rcases res with _ | e
    · refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨-, hdr, -⟩
      have := hok.mpr hdr
      simp at this
    · have hdr : HeaderOK4 (conf s.config Q S F H) m' (send bytes r) := hok.mp rfl
      have ev := hlen e rfl
      obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.payload hin.2
      rw [← vp] at hnv
      obtain ⟨cap, hc, hcv⟩ : ∃ cap : U64,
          (if emtu < 65535#u64 then ok emtu else ok 65535#u64) = ok cap ∧
            cap.val = min emtu.val 65535 := by
        by_cases c : emtu < 65535#u64
        · have := (UScalar.lt_equiv _ _).mp c
          refine ⟨emtu, by simp [c], ?_⟩
          simp at this
          omega
        · have : ¬ emtu.val < 65535 := fun h => c ((UScalar.lt_equiv _ _).mpr (by simpa using h))
          refine ⟨65535#u64, by simp [c], ?_⟩
          simp
          omega
      have e60 : e.val ≤ 60 := by
        rw [ev]
        have := hdr.1
        omega
      have ecast : (UScalar.cast .U64 e).val = e.val := by
        rw [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        simp only [UScalarTy.U64_numBits_eq]
        omega
      simp only [hn, hc, bind_ok, beyond_spec, ecast, assured_val, hcv]
      have vt : (send bytes r).tos = r.tos.val := rfl
      have vr : (send bytes r).receiverLimit = r.receiver_limit.map (·.val) := rfl
      have dv : (conf s.config Q S F H).discover4 = s.config.discover4 := rfl
      rw [← vr, ← ev, hnv]
      rw [vt, he, dv]
      by_cases big : (decide (min emtu.val 65535 < e.val + (send bytes r).payload.length) ||
          s.config.discover4 && decide ((send bytes r).receiverLimit.getD 576 <
            e.val + (send bytes r).payload.length)) = true
      · refine ⟨false, by rw [ite_yes big], ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, -, size, assured, -⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at big
        rcases big with big | ⟨on, big⟩
        · omega
        · have := assured on
          omega
      · rw [ite_no big]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and,
          not_lt] at big
        obtain ⟨size, assured⟩ := big
        obtain ⟨o1, ho1, hspec⟩ := next_hop_spec bytes inst s m rel (.V4 src) (.V4 dst) r.tos rfl
        rw [hs, hd, ho1, bind_ok]
        have rr := routable_routes (cfg := conf s.config Q S F H) routes false (a4 src) (a4 dst)
          r.tos.val
        rcases o1 with _ | h
        · refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨-, -, -, -, rt⟩
          exact hspec (rr.mp rt)
        · refine ⟨true, rfl, ?_⟩
          simp only [true_iff]
          exact ⟨a, hdr, by omega, fun on => by have := assured on; omega,
            rr.mpr (routable_of_nextHop hspec.1)⟩
  · refine ⟨false, ?_, ?_⟩
    · rw [ite_no cond]
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨a, -⟩
      exact cond (addrs.mpr a)


/-- `sendable4` at the path's EMTU_S (`emtu_s4`, what `send` passes for a
datagram that goes out whole) decides `Sendable4` of the related state. -/
theorem sendable4_whole {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r) (src dst : U32)
    (hs : r.source = .V4 src) (hd : r.destination = .V4 dst) :
    ∃ emtu b, engine.Ip.emtu_s4 inst s src dst r.tos = ok emtu ∧
      send.Ip.sendable4 inst s r src dst emtu = ok b ∧
      (b = true ↔ IpSpec.Sendable4 (conf s.config Q S F H) m (send bytes r)) := by
  obtain ⟨emtu, he, hev⟩ := emtu_s4_spec inst bytes s m rel src dst r.tos
  obtain ⟨b, hb, hiff⟩ := sendable4_at bytes inst laws s m m rel rfl r hin src dst hs hd emtu
    hev.symm
  exact ⟨emtu, b, he, hb, hiff⟩

/-- `sendable4` at `mtu` decides `Sendable4` of the related state with the
path's estimate set to `mtu` (`Machine.setPathMtu`): the fragments' 65535
(`Transition.sendFragments4`) and a probe's size (`ProbeSendable`). -/
theorem sendable4_set {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r) (src dst : U32)
    (hs : r.source = .V4 src) (hd : r.destination = .V4 dst) (mtu : U64) :
    ∃ b, send.Ip.sendable4 inst s r src dst mtu = ok b ∧
      (b = true ↔ IpSpec.Sendable4 (conf s.config Q S F H)
        (m.setPathMtu false (a4 src) (a4 dst) r.tos.val mtu.val) (send bytes r)) :=
  sendable4_at bytes inst laws s m (m.setPathMtu false (a4 src) (a4 dst) r.tos.val mtu.val) rel rfl
    r hin src dst hs hd mtu
    (emtuS4_setPathMtu _ _ _ _ _ _)

end Sendable

end IpRust

#print axioms IpRust.beyond_spec
#print axioms IpRust.sendable4_at
#print axioms IpRust.sendable4_whole
#print axioms IpRust.sendable4_set
