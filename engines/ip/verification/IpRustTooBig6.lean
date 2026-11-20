import IpRustQuote6
import IpRustPacket4Step
import IpRustPacket6
import IpRustIcmpArms6

/-! # The Packet Too Big arm of `dispatch6`

`receive6::Ip::icmp6` on an ICMPv6 Packet Too Big (type 2) with Path MTU
Discovery on (RFC 8201 4, `IcmpAction.error6` with `reportReceived` and
`receivedPmtu`): `pmtu::Ip::too_big6`, then `put_estimate`. A report below
1280 octets, or one whose quote names no kept sent packet, is discarded with
the released row freed (the spec's empty effect). Otherwise the path's
estimate becomes max(1280, min(estimate, reported)), a lower estimate is
noticed and the transport error goes up; the engine takes it exactly when
the spec's drain of it fits.

* `lowered6`, `loweredState6`: the spec state a named report leaves.
* `tooBig6_apply_quiet`, `tooBig6_apply_named`, `drain_dest6`: the spec's
  drain of the control.
* `path_lookup6`: the path the report names, as `too_big6` looks it up.
* `put_estimate_freed`, `too_big6_freed`: a held row through the action.
* `too_big6_named`: the engine against `loweredState6`.
* `dispatch6_too_big6`, `too_big6_arm`: the arm in the `Icmp6Arm` form.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-! ## The spec side -/

/-- RFC 8201 4 (`receivedPmtu`): the estimate a Packet Too Big `b` (the
ICMPv6 message's octets) leaves for the IPv6 path `src`, `dst`:
max(1280, min(estimate, reported)); its last error is now, its probe is
forgotten. -/
def lowered6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8)
    (b : List UInt8) : IpSpec.PathMtu :=
  { m.pathEntry true src dst 0 cfg.mtu6 with
    mtu := max 1280 (min (m.pathEntry true src dst 0 cfg.mtu6).mtu (FictionetSpec.Ip.be32 b 4))
    lastError := some m.now, probeMtu := none }

/-- The state after a Packet Too Big lowers `src`, `dst`'s estimate: the new
estimate goes last (`putPath`), a lower estimate is noticed
(`pathMtuChanged`), and `errs` (the transport error, if any) follow. -/
def loweredState6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8)
    (b : List UInt8) (errs : List IpSpec.Output) : IpSpec.Machine :=
  { m with
    pathMtu := m.putPath (lowered6 cfg m src dst b)
    received := m.received ++
      ((if (lowered6 cfg m src dst b).mtu < (m.pathEntry true src dst 0 cfg.mtu6).mtu then
        [.pathMtuChanged true src dst 0 (lowered6 cfg m src dst b).mtu] else []) ++ errs) }

/-- RFC 8201 4 (`receivedPmtu`): a Packet Too Big with discovery on,
reporting at least 1280 octets, whose quote names a kept sent packet lowers
the estimate of the quoted path; the new estimate goes last. -/
theorem receivedPmtu_named6 {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (family : c.ipv6 = true) (k2 : byteAt c.bytes 0 = 2) (on : cfg.discover6 = true)
    (big : ¬ FictionetSpec.Ip.be32 c.bytes 4 < 1280)
    (named : m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c)) ≠ none) :
    IpSpec.receivedPmtu cfg m c = m.putPath (lowered6 cfg m (IpSpec.source6 (IpSpec.errorQuote c))
      (IpSpec.destination6 (IpSpec.errorQuote c)) c.bytes) := by
  have nz : FictionetSpec.Ip.be32 c.bytes 4 ≠ 0 := by omega
  have some : (m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c))).isSome = true := by
    cases h : m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c)) with
    | none => exact absurd h named
    | some _ => rfl
  simp [IpSpec.receivedPmtu, family, k2, on, some, big, nz, lowered6]

/-- RFC 8201 4 (`reportReceived`): a Packet Too Big with discovery on that
reports below 1280 octets, or whose quote names no kept sent packet, changes
nothing. -/
theorem tooBig6_apply_quiet {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = true) (k2 : byteAt c.bytes 0 = 2)
    (on : cfg.discover6 = true)
    (quiet : FictionetSpec.Ip.be32 c.bytes 4 < 1280 ∨
      m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c)) = none) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } = m := by
  have empty : IpSpec.reportReceived cfg { m with controls := [c] } c = {} := by
    rcases quiet with h | h
    · simp [IpSpec.reportReceived, family, on, k2, h]
    · have none_ : m.sent.any (IpSpec.quoteMatches true (IpSpec.errorQuote c)) = false := by
        rw [List.any_eq_false]
        intro x hx
        simpa using List.find?_eq_none.mp h x hx
      simp [IpSpec.reportReceived, family, on, k2, none_]
  rw [empty]
  cases m
  simp only at controls
  subst controls
  simp [IpSpec.IcmpEffect.apply]

/-- A received ICMPv6 error, the only ICMP work left, drains through
`IcmpAction.error6` alone: the machine `reportReceived` gives. -/
theorem drain_dest6 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    (errors : m.errors = []) (family : c.ipv6 = true) (kind : byteAt c.bytes 0 < 128) :
    IpSpec.IcmpDrain cfg { m with controls := [c] } after ↔
      after = (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } := by
  have idle : ((IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] }).controls = [] ∧
      ((IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] }).errors = [] := by
    simp [IpSpec.IcmpEffect.apply, errors]
  constructor
  · intro drain
    cases drain with
    | done _ head => simp at head
    | error _ _ _ _ _ head => simp [errors] at head
    | control _ _ c' rest effect head action tail =>
      simp only [List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      have effectEq := icmpAction_error6 family kind action
      subst effectEq
      exact drain_idle idle.1 idle.2 tail
  · rintro rfl
    exact .control _ _ c [] _ rfl (.error6 family kind) (.done _ idle.1 idle.2)

/-- The lowered estimate is noticed exactly when it is below the one the
table held for its path (or the first-hop MTU of a new path); no other row
changes, so no other notice goes up. -/
theorem notices_putPath6 {cfg : IpSpec.Config} {m : IpSpec.Machine} (src dst : List UInt8)
    (b : List UInt8)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (m.putPath (lowered6 cfg m src dst b)).filter (fun e => decide (e.mtu <
        (m.knownMtu e.ipv6 e.source e.destination e.tos).getD
          (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4))) =
      if (lowered6 cfg m src dst b).mtu < (m.pathEntry true src dst 0 cfg.mtu6).mtu then
        [lowered6 cfg m src dst b] else [] := by
  have key := pathEntry_key m true src dst 0 cfg.mtu6
  simp only [Prod.mk.injEq] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  have lk : (lowered6 cfg m src dst b).ipv6 = true ∧
      (lowered6 cfg m src dst b).source = src ∧
      (lowered6 cfg m src dst b).destination = dst ∧
      (lowered6 cfg m src dst b).tos = 0 := by
    simp only [lowered6]; exact ⟨k1, k2, k3, by rw [k4]; rfl⟩
  unfold IpSpec.Machine.putPath
  rw [List.filter_append]
  have others : (m.pathMtu.filter (fun p => !p.on (lowered6 cfg m src dst b).ipv6
      (lowered6 cfg m src dst b).source (lowered6 cfg m src dst b).destination
      (lowered6 cfg m src dst b).tos)).filter (fun e => decide (e.mtu <
        (m.knownMtu e.ipv6 e.source e.destination e.tos).getD
          (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rw [knownMtu_self one normal (List.mem_filter.mp he).1]
    simp
  rw [others, List.nil_append]
  have entry : (m.pathEntry true src dst 0 cfg.mtu6).mtu =
      ((m.knownMtu true src dst 0).getD cfg.mtu6) := by
    unfold IpSpec.Machine.pathEntry IpSpec.Machine.knownMtu
    cases m.pathMtu.find? (·.on true src dst 0) <;> rfl
  simp only [List.filter_cons, List.filter_nil, lk.1, lk.2.1, lk.2.2.1, lk.2.2.2, ← entry,
    ↓reduceIte]
  by_cases h : (lowered6 cfg m src dst b).mtu < (m.pathEntry true src dst 0 cfg.mtu6).mtu
  · simp [h]
  · simp [h]

/-- RFC 8201 4 and 5.2: a Packet Too Big with discovery on, reporting at
least 1280 octets, whose quote names a kept sent packet leaves
`loweredState6` for the quoted path. -/
theorem tooBig6_apply_named {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = true) (k2 : byteAt c.bytes 0 = 2)
    (on : cfg.discover6 = true) (big : ¬ FictionetSpec.Ip.be32 c.bytes 4 < 1280)
    (named : m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c)) ≠ none)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } =
      loweredState6 cfg m (IpSpec.source6 (IpSpec.errorQuote c))
        (IpSpec.destination6 (IpSpec.errorQuote c)) c.bytes (errorOutput6 c) := by
  have pm : IpSpec.receivedPmtu cfg { m with controls := [c] } c =
      m.putPath (lowered6 cfg m (IpSpec.source6 (IpSpec.errorQuote c))
        (IpSpec.destination6 (IpSpec.errorQuote c)) c.bytes) := by
    rw [receivedPmtu_named6 (m := { m with controls := [c] }) family k2 on big named]
    rfl
  have anyT : m.sent.any (IpSpec.quoteMatches true (IpSpec.errorQuote c)) = true := by
    cases h : m.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c)) with
    | none => exact absurd h named
    | some p => exact List.any_eq_true.mpr ⟨p, List.mem_of_find?_eq_some h, List.find?_some h⟩
  have nt := notices_putPath6 (cfg := cfg) (m := m) (IpSpec.source6 (IpSpec.errorQuote c))
    (IpSpec.destination6 (IpSpec.errorQuote c)) c.bytes one normal
  unfold IpSpec.reportReceived IpSpec.IcmpEffect.apply loweredState6
  simp only [family, on, k2, big, anyT, Bool.true_and, Bool.and_true, beq_self_eq_true,
    decide_false, Bool.not_true, Bool.false_or, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, pm]
  have kn : ∀ v s d t, ({ m with controls := [c] } : IpSpec.Machine).knownMtu v s d t =
      m.knownMtu v s d t := fun _ _ _ _ => rfl
  simp only [kn, nt]
  have key := pathEntry_key m true (IpSpec.source6 (IpSpec.errorQuote c))
    (IpSpec.destination6 (IpSpec.errorQuote c)) 0 cfg.mtu6
  simp only [Prod.mk.injEq] at key
  cases m
  simp only at controls
  subst controls
  simp only [Option.getD_some, errorOutput6]
  split <;> simp [lowered6, key, IpSpec.routeTos] <;> split <;> simp_all

/-- `errorOutput6` reads the control only through its storage and octets:
two controls of one storage and one octet string hand up outputs of the
same sizes. -/
theorem errorOutput6_storage {c c' : IpSpec.Control} (b : c.bytes = c'.bytes)
    (st : c.storage = c'.storage) :
    (errorOutput6 c).map IpSpec.Output.storage = (errorOutput6 c').map IpSpec.Output.storage := by
  unfold errorOutput6 IpSpec.errorQuote
  rw [b]
  split <;> simp [IpSpec.Output.storage, st]

/-! ## The path the report names -/

section Paths

variable {B : Type}

/-- RFC 8201 5.2: the IPv6 path a Packet Too Big names, looked up as
`too_big6` does (`path_index`, then `path_entry`, with traffic class 0):
the row held for it, whose view is `Machine.pathEntry`'s, or none and a new
entry at the IPv6 first-hop MTU. -/
theorem path_lookup6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U128) :
    ∃ xs at_ e, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path ∧
      pmtu.Ip.path_index inst s (.V6 src) (.V6 dst) 0#u8 = ok at_ ∧
      pmtu.Ip.path_entry inst s at_ (.V6 src) (.V6 dst) 0#u8 = ok e ∧
      path e = m.pathEntry true (a16 src) (a16 dst) 0 (conf s.config Q S F H).mtu6 ∧
      isV6 e.source = true ∧ isV6 e.destination = true ∧
      ((∃ lt : at_.val < xs.length, xs[at_.val] = e) ∨
        (at_ = H ∧ m.knownMtu true (a16 src) (a16 dst) 0 = none)) := by
  have z : (0#u8 : U8).val = 0 := rfl
  obtain ⟨xs, h, hm⟩ := rel.paths
  have fam := paths_family rel hm
  obtain ⟨at_, run, atv⟩ := path_index_loop_spec s h fam (.V6 src) (.V6 dst) 0#u8 _ 0#usize H rfl
    (by simp)
  rw [ite_yes rfl] at atv
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.add_zero,
    Option.map_id'] at atv
  have out : (∃ lt : at_.val < xs.length,
        (path xs[at_.val]).on (isV6 (.V6 dst)) (addr (.V6 src)) (addr (.V6 dst)) (0#u8).val = true ∧
        ∀ k (hk : k < at_.val),
          (path (xs[k]'(by omega))).on (isV6 (.V6 dst)) (addr (.V6 src)) (addr (.V6 dst))
            (0#u8).val = false) ∨
      (at_ = H ∧ ∀ k (hk : k < xs.length),
        (path xs[k]).on (isV6 (.V6 dst)) (addr (.V6 src)) (addr (.V6 dst)) (0#u8).val = false) := by
    cases hf : xs.findIdx? (onPath (.V6 src) (.V6 dst) 0#u8) with
    | some j =>
      rw [hf] at atv
      obtain ⟨lt, on, before⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have aj : at_.val = j := by simpa using atv
      refine .inl ⟨by omega, ?_, fun k hk => ?_⟩
      · simpa [onPath, aj] using on
      · simpa [onPath] using before k (by omega)
    | none =>
      rw [hf] at atv
      have aH : at_ = H := UScalar.eq_of_val_eq (by simpa using atv)
      refine .inr ⟨aH, fun k hk => ?_⟩
      have := List.findIdx?_eq_none_iff.mp hf xs[k] (List.getElem_mem hk)
      simpa [onPath] using this
  have get := rows_get_spec h at_
  rcases out with ⟨lt, on, before⟩ | ⟨eq, miss⟩
  · rw [List.getElem?_eq_getElem lt] at get
    have found : m.pathMtu.find? (·.on true (a16 src) (a16 dst) 0) =
        some (path xs[at_.val]) := by
      rw [hm, List.find?_eq_some_iff_getElem]
      refine ⟨by simpa [isV6, addr, z] using on, at_.val, by simpa using lt, by simp,
        fun j hj => ?_⟩
      simpa [isV6, addr, z] using before j (by omega)
    have fe := fam xs[at_.val] (List.getElem_mem lt)
    have dv : isV6 xs[at_.val].destination = true := by
      simp only [path, IpSpec.PathMtu.on, Bool.and_eq_true, beq_iff_eq] at on
      exact on.1.1.1
    refine ⟨xs, at_, xs[at_.val], h, hm, run, ?_, ?_, by rw [fe]; exact dv, dv,
      .inl ⟨lt, rfl⟩⟩
    · unfold pmtu.Ip.path_entry
      simp [get]
    · simp [IpSpec.Machine.pathEntry, found]
  · have past : xs.length ≤ at_.val := by rw [eq]; exact h.2.1
    rw [List.getElem?_eq_none past] at get
    have nothing : m.pathMtu.find? (·.on true (a16 src) (a16 dst) 0) = none := by
      rw [hm, List.find?_eq_none]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      simpa [isV6, addr, z] using miss k hk
    let fresh : engine.PathMtu :=
      { source := .V6 src, destination := .V6 dst, tos := 0#u8, mtu := s.config.mtu6,
        last_error := none, last_increase := none, last_probe := none, probe_mtu := none }
    refine ⟨xs, at_, fresh, h, hm, run, ?_, ?_, rfl, rfl, .inr ⟨eq, ?_⟩⟩
    · unfold pmtu.Ip.path_entry
      simp only [get, bind_ok, is_v6_spec, isV6, route_tos_spec, ↓reduceIte]
      rfl
    · simp [fresh, IpSpec.Machine.pathEntry, nothing, path, isV6, addr, IpSpec.routeTos, conf, z]
    · simp [IpSpec.Machine.knownMtu, nothing]

end Paths

/-! ## A held row through `too_big6` -/

section Freed

variable {B : Type} (bytes : B → List U8)

/-- `put_estimate` with a held row is `put_estimate` from the freed engine
with `END`, a refusal leaving `s`. -/
theorem put_estimate_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (at_ : Usize) (updated : engine.PathMtu) (noticed : Bool) (error : Option (engine.Output B)) :
    pmtu.Ip.put_estimate inst s at_ updated noticed error release =
      fromFreed s (pmtu.Ip.put_estimate inst s1 at_ updated noticed error types.END) := by
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold pmtu.Ip.put_estimate
  simp only [hc, slot_charge_end bytes inst _ m1 rel1, free_slot_end bytes inst _ m1 rel1, hfree,
    fits_after_freed bytes inst s m rel cc le l ch f v hv, fromFreed_bind, fromFreed_ite,
    fromFreed_uncurry, fromFreed_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- `too_big6` with a held row is `too_big6` from the freed engine with
`END`, a refusal leaving `s`. -/
theorem too_big6_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) :
    pmtu.Ip.too_big6 inst s c release = fromFreed s (pmtu.Ip.too_big6 inst s1 c types.END) := by
  have pe := put_estimate_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  have pen : ∀ at_ src dst tos, pmtu.Ip.path_entry inst (freedOf s l ch f v) at_ src dst tos =
      pmtu.Ip.path_entry inst s at_ src dst tos := fun _ _ _ _ => rfl
  have teo : ∀ c ipv6, receive.Ip.transport_error_of inst (freedOf s l ch f v) c ipv6 =
      receive.Ip.transport_error_of inst s c ipv6 := fun _ _ => rfl
  unfold pmtu.Ip.too_big6 pmtu.Ip.sent_named6 pmtu.Ip.path_index
  simp only [sent_named6_loop_with, path_index_loop_with, pen, teo, fromFreed_bind,
    fromFreed_ite, ft, pe]

end Freed

/-! ## A named report from the engine with no held row -/

section Named6

variable {B : Type} (bytes : B → List U8)

/-- RFC 8201 4 and 5.2: `too_big6` with no held row, once the report is at
least 1280 octets (`rep`) and its quote names a kept sent packet
(`sent_named6` gives a row below `H`; `i3` and `i4` are the quoted source
and destination) and `transport_error_of` gives `error`. The engine takes it
exactly when `loweredState6` fits, and is then related to it; otherwise
nothing changed. -/
theorem too_big6_named {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (c : engine.Control B) (sl : Slice U8)
    (hsl : types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes = ok sl)
    (rep : U32) (hrep : wire.be32 sl 4#usize = ok rep)
    (repv : rep.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4)
    (big : ¬ rep.val < 1280) (q : Slice U8)
    (hq : (if Slice.len sl ≥ 8#usize then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sl
          { start := 8#usize }
      else core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
          { «end» := 0#usize }) = ok q)
    (named : Usize) (hnamed : pmtu.Ip.sent_named6 inst s q = ok named) (below : named < H)
    (i3 i4 : U128) (hi3 : wire.be128 q 8#usize = ok i3) (hi4 : wire.be128 q 24#usize = ok i4)
    (error : Option (engine.Output B))
    (herror : receive.Ip.transport_error_of inst s c true = ok error)
    (errIn : ∀ x, error = some x → OutputIn bytes x)
    (errFresh : ∀ x, error = some x → HandleFresh bytes s x)
    (errSmall : ∀ x, error = some x → (output bytes x).storage < 2 ^ 60) :
    ∃ r s', pmtu.Ip.too_big6 inst s c types.END = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)
          (error.toList.map (output bytes))).Fits (conf s.config Q S F H) ∧
        Rel bytes s' (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
          (held bytes c.bytes) (error.toList.map (output bytes)))
      else s' = s ∧
        ¬ (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)
          (error.toList.map (output bytes))).Fits (conf s.config Q S F H) := by
  obtain ⟨xs, at_, e, h, hm, hat, hentry, view, srcV6, dstV6, which⟩ :=
    path_lookup6 inst bytes s m rel i3 i4
  have notGe : ¬ named ≥ H := fun ge => by
    have := (UScalar.le_equiv _ _).mp ge; have := (UScalar.lt_equiv _ _).mp below; omega
  have crep : (UScalar.cast .U64 rep).val = rep.val := by simp
  have cold : (UScalar.cast .U64 e.mtu).val = e.mtu.val := by simp
  have notLow : ¬ UScalar.cast .U64 rep < 1280#u64 := fun lt => big (by
    have := (UScalar.lt_equiv _ _).mp lt; rw [crep] at this; simpa using this)
  obtain ⟨lower, hlow, lowv⟩ : ∃ lower : U64,
      (if UScalar.cast .U64 rep < UScalar.cast .U64 e.mtu then ok (UScalar.cast .U64 rep)
        else ok (UScalar.cast .U64 e.mtu) : Result U64) = ok lower ∧
      lower.val = min rep.val e.mtu.val := by
    by_cases lt : UScalar.cast .U64 rep < UScalar.cast .U64 e.mtu
    · have lt' : rep.val < e.mtu.val := by
        have := (UScalar.lt_equiv _ _).mp lt; rw [crep, cold] at this; exact this
      exact ⟨UScalar.cast .U64 rep, by simp only [lt, ↓reduceIte], by rw [crep]; omega⟩
    · have lt' : ¬ rep.val < e.mtu.val := fun e' =>
        lt ((UScalar.lt_equiv _ _).mpr (by rw [crep, cold]; exact e'))
      exact ⟨UScalar.cast .U64 e.mtu, by simp only [lt, ↓reduceIte], by rw [cold]; omega⟩
  obtain ⟨red, hred, redv⟩ : ∃ red : U64,
      (if lower > 1280#u64 then ok lower else ok 1280#u64 : Result U64) = ok red ∧
      red.val = max 1280 lower.val := by
    by_cases g : lower > 1280#u64
    · have g' : 1280 < lower.val := by
        have := (UScalar.lt_equiv _ _).mp g; simpa using this
      exact ⟨lower, by simp only [g, ↓reduceIte], by omega⟩
    · have g' : ¬ 1280 < lower.val := fun e' => g ((UScalar.lt_equiv _ _).mpr (by simpa using e'))
      exact ⟨1280#u64, by simp only [g, ↓reduceIte], by simp; omega⟩
  unfold pmtu.Ip.too_big6
  simp only [hsl, bind_ok, hrep, lift, hq, notLow, ↓reduceIte, hnamed, notGe, hi3, hi4, hat,
    hentry, hlow, hred, herror]
  unfold pmtu.Ip.put_estimate
  simp only [decide_eq_true_eq]
  -- The path and its estimate.
  have key := pathEntry_key m true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6
  rw [← view] at key
  simp only [path, Prod.mk.injEq, IpSpec.routeTos, ↓reduceIte] at key
  obtain ⟨-, eSrc, eDst, eTos⟩ := key
  have lowV : (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes)).mtu = red.val := by
    rw [redv, lowv]; simp only [lowered6, ← view, path]; rw [← repv]; omega
  have entryV : (m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6).mtu =
      e.mtu.val := by rw [← view]; rfl
  have redSmall : red.val < 2 ^ 32 := by
    rw [redv, lowv]
    have := e.mtu.hBounds; simp at this; omega
  have red32 : (UScalar.cast .U32 red).val = red.val := by
    simp only [UScalar.cast_val_eq]; simp; omega
  have noticeIff : red < UScalar.cast .U64 e.mtu ↔
      (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).mtu <
        (m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6).mtu := by
    rw [lowV, entryV, UScalar.lt_equiv, cold]
  -- The charges.
  have oct6 : ∀ a : fictionet_core.net.header.Address, isV6 a = true →
      fictionet_core.endpoints.Address.octets a = ok 16#u64 := by
    intro a ha; cases a with
    | V4 _ => simp [isV6] at ha
    | V6 _ => rfl
  have thirtyThree : ∀ a b : fictionet_core.net.header.Address, isV6 a = true → isV6 b = true →
      (do
        let i5 ← fictionet_core.endpoints.Address.octets a
        let i6 ← 1#u64 + i5
        let i7 ← fictionet_core.endpoints.Address.octets b
        i6 + i7 : Result U64) = ok 33#u64 := by
    intro a b ha hb
    rw [oct6 a ha, oct6 b hb]
    obtain ⟨x, hx, xv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 16#u64) (by scalar_tac))
    obtain ⟨y, hy, yv⟩ := ok_of_spec (U64.add_spec (x := x) (y := 16#u64) (by scalar_tac))
    simp only [bind_ok, hx, hy]
    congr 1
    apply UScalar.eq_of_val_eq
    simp at xv yv ⊢; omega
  obtain ⟨added, hadded, addedv⟩ : ∃ a : U64, (if at_ ≥ H then do
      let i5 ← fictionet_core.endpoints.Address.octets e.source
      let i6 ← 1#u64 + i5
      let i7 ← fictionet_core.endpoints.Address.octets e.destination
      i6 + i7
    else ok 0#u64) = ok a ∧ a.val = if at_ ≥ H then 33 else 0 := by
    split
    · exact ⟨33#u64, thirtyThree _ _ srcV6 dstV6, rfl⟩
    · exact ⟨0#u64, rfl, rfl⟩
  obtain ⟨nc, hnc, ncv⟩ : ∃ a : U64, (if red < UScalar.cast .U64 e.mtu then do
      let i5 ← fictionet_core.endpoints.Address.octets e.source
      let i6 ← 1#u64 + i5
      let i7 ← fictionet_core.endpoints.Address.octets e.destination
      i6 + i7
    else ok 0#u64) = ok a ∧ a.val = if red < UScalar.cast .U64 e.mtu then 33 else 0 := by
    split
    · exact ⟨33#u64, thirtyThree _ _ srcV6 dstV6, rfl⟩
    · exact ⟨0#u64, rfl, rfl⟩
  obtain ⟨cnt, hcnt, cntv⟩ : ∃ n : Usize, pmtu.some_count error = ok n ∧
      n.val = error.toList.length := by
    cases error
    · exact ⟨0#usize, rfl, rfl⟩
    · exact ⟨1#usize, rfl, rfl⟩
  obtain ⟨ec, hec, ecv⟩ : ∃ n : U64,
      pmtu.output_charge inst.coreconvertAsRefSelfSliceU8Inst error = ok n ∧
      n.val = IpSpec.storageList IpSpec.Output.storage (error.toList.map (output bytes)) := by
    cases error with
    | none => exact ⟨0#u64, rfl, by simp [IpSpec.storageList, Admission.charge]⟩
    | some x =>
      obtain ⟨n, hn, nv⟩ := output_charge bytes laws x (errIn x rfl)
        (by have := errSmall x rfl; omega)
      obtain ⟨t, ht, tv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := n)
        (by have := errSmall x rfl; scalar_tac))
      refine ⟨t, by simp [pmtu.output_charge, hn, ht], ?_⟩
      simp [tv, nv, IpSpec.storageList, Admission.charge]
  have ecSmall : ec.val < 2 ^ 61 := by
    rw [ecv]
    cases error with
    | none => simp [IpSpec.storageList, Admission.charge]
    | some x =>
      have := errSmall x rfl
      simp [IpSpec.storageList, Admission.charge]; omega
  have flagV : (UScalar.cast_fromBool .Usize (decide (red < UScalar.cast .U64 e.mtu))).val =
      if red < UScalar.cast .U64 e.mtu then 1 else 0 := by
    split <;> simp_all
  obtain ⟨outs, houts, outsv⟩ := ok_of_spec (Usize.add_spec
    (x := UScalar.cast_fromBool .Usize (decide (red < UScalar.cast .U64 e.mtu))) (y := cnt)
    (by rw [flagV, cntv]; cases error <;> split <;> simp <;> scalar_tac))
  obtain ⟨i7, hi7, i7v⟩ := ok_of_spec (U64.add_spec (x := added) (y := nc)
    (by rw [addedv, ncv]; split <;> split <;> scalar_tac))
  obtain ⟨charge, hcharge, chargev⟩ := ok_of_spec (U64.add_spec (x := i7) (y := ec)
    (by rw [i7v, addedv, ncv]; split <;> split <;> scalar_tac))
  obtain ⟨ys, hys, hmq, yIn, yFresh⟩ := rel.received
  obtain ⟨n9, hn9, n9v⟩ := Upper.len_spec bytes s ys hys
  obtain ⟨n10, hn10, n10v⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n9)
    (by rw [n9v]; exact Upper.length_le bytes hys))
  simp only [hadded, bind_ok, hnc, lift, hcnt, houts, hi7, hec, hcharge, hn9, hn10]
  -- The spec state, its rows and its storage.
  have lkey : ((lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).ipv6,
      (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).source,
      (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).destination,
      (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).tos) =
      (true, a16 i3, a16 i4, IpSpec.routeTos true 0) := by
    simpa [lowered6] using pathEntry_key m true (a16 i3) (a16 i4) 0
      (conf s.config Q S F H).mtu6
  have lsrc : (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes)).source = a16 i3 := by simp at lkey; exact lkey.2.1
  have ldst : (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes)).destination = a16 i4 := by simp at lkey; exact lkey.2.2.1
  have pathsV : (m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes))).length = xs.length + (if at_ ≥ H then 1 else 0) ∧
      IpSpec.storageList (fun p => p.source.length + p.destination.length)
        (m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
          (held bytes c.bytes))) =
        IpSpec.storageList (fun p => p.source.length + p.destination.length) m.pathMtu +
          (if at_ ≥ H then 33 else 0) := by
    rcases which with ⟨lt, rfl⟩ | ⟨rfl, kn⟩
    · have notGe : ¬ at_ ≥ H := fun ge => by
        have := (UScalar.le_equiv _ _).mp ge; have := h.2.1; omega
      have on : (path xs[at_.val]).on true (a16 i3) (a16 i4) 0 = true := by
        rw [on_iff_key, view]
        simpa using pathEntry_key m true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6
      rw [putPath_held hm rel.onePath lt on _ lkey]
      simp only [notGe, ↓reduceIte, List.length_append, List.length_map,
        List.length_eraseIdx_of_lt lt, List.length_singleton, Nat.add_zero]
      refine ⟨by omega, ?_⟩
      rw [hm, ← List.eraseIdx_map]
      apply storageList_moved _ _ _ (by simpa using lt)
      simp only [List.getElem_map, view]
      rfl
    · have none : ∀ p ∈ m.pathMtu, p.on true (a16 i3) (a16 i4) 0 = false := by
        intro p hp
        have nf : m.pathMtu.find? (·.on true (a16 i3) (a16 i4) 0) = none := by
          simpa [IpSpec.Machine.knownMtu] using kn
        simpa using List.find?_eq_none.mp nf p hp
      have ge : at_ ≥ at_ := (UScalar.le_equiv _ _).mpr (le_refl _)
      rw [putPath_fresh none _ lkey]
      simp only [ge, ↓reduceIte, List.length_append, hm, List.length_map,
        List.length_singleton]
      refine ⟨trivial, ?_⟩
      simp only [IpSpec.storageList, Admission.charge, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lsrc, ldst, length_a16]
      omega
  have noticeEq : (if (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes)).mtu <
        (m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6).mtu then
        [IpSpec.Output.pathMtuChanged true (a16 i3) (a16 i4) 0
          (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).mtu]
      else []) =
      (if red < UScalar.cast .U64 e.mtu then
        [output bytes (engine.Output.PathMtuChanged
          { source := e.source, destination := e.destination, tos := e.tos,
            mtu := UScalar.cast .U32 red })]
      else []) := by
    by_cases hn : red < UScalar.cast .U64 e.mtu
    · simp only [hn, noticeIff.mp hn, ↓reduceIte, output, List.cons.injEq, and_true]
      rw [eSrc, eDst, eTos, red32, lowV, dstV6]
    · have hn' := mt noticeIff.mpr hn
      simp only [hn, hn', ↓reduceIte]
  have stor : (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes) (error.toList.map (output bytes))).storage =
      s.storage.val + charge.val := by
    unfold loweredState6
    have base := storage_paths_received m (m.putPath (lowered6 (conf s.config Q S F H) m
      (a16 i3) (a16 i4) (held bytes c.bytes)))
      ((if (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes)).mtu <
        (m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6).mtu then
        [IpSpec.Output.pathMtuChanged true (a16 i3) (a16 i4) 0
          (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).mtu]
      else []) ++ error.toList.map (output bytes))
    rw [pathsV.2] at base
    have rs : IpSpec.storageList IpSpec.Output.storage
        ((if (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
          (held bytes c.bytes)).mtu <
          (m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6).mtu then
          [IpSpec.Output.pathMtuChanged true (a16 i3) (a16 i4) 0
            (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
              (held bytes c.bytes)).mtu]
        else []) ++ error.toList.map (output bytes)) =
        (if red < UScalar.cast .U64 e.mtu then 33 else 0) + ec.val := by
      rw [ecv]
      by_cases hn : red < UScalar.cast .U64 e.mtu
      · simp [hn, noticeIff.mp hn, IpSpec.storageList, Admission.charge,
          IpSpec.Output.storage, length_a16]
      · have hn' := mt noticeIff.mpr hn
        simp [hn, hn', IpSpec.storageList, Admission.charge]
    rw [rs, rel.storage] at base
    rw [chargev, i7v, addedv, ncv]
    omega
  have recV : (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes) (error.toList.map (output bytes))).received.length =
      ys.length + (if red < UScalar.cast .U64 e.mtu then 1 else 0) + error.toList.length := by
    unfold loweredState6
    rw [noticeEq, hmq]
    split
    · simp; omega
    · simp
  have outsv' : outs.val = (if red < UScalar.cast .U64 e.mtu then 1 else 0) +
      error.toList.length := by
    rw [outsv, flagV, cntv]
  have n10v' : n10.val = Q.val - ys.length := by rw [n10v.1, n9v]
  have qroom0 := Upper.length_le bytes hys
  have fitsOf : ∀ {m' : IpSpec.Machine}, m'.storage ≤ (conf s.config Q S F H).stateBudget →
      m'.received.length ≤ (conf s.config Q S F H).receivedRows →
      m'.pathMtu.length ≤ (conf s.config Q S F H).pathRows →
      m'.transmitted = m.transmitted → m'.icmpTransmitted = m.icmpTransmitted →
      m'.delivered = m.delivered → m'.slots = m.slots → m'.recent = m.recent →
      m'.routes = m.routes → m'.failed = m.failed → m'.Fits (conf s.config Q S F H) := by
    intro m' a b c' d e' f g i j k
    have fit := rel.fits
    unfold IpSpec.Machine.Fits at fit ⊢
    rw [d, e', f, g, i, j, k]
    exact ⟨a, b, fit.2.2.1, fit.2.2.2.1, fit.2.2.2.2.1, fit.2.2.2.2.2.1, fit.2.2.2.2.2.2.1, c',
      fit.2.2.2.2.2.2.2.2.1, fit.2.2.2.2.2.2.2.2.2⟩
  by_cases over : outs > n10
  · refine ⟨false, s, by simp only [over, ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => ?_⟩
    have row := fit.2.1
    have big : n10.val < outs.val := (UScalar.lt_equiv _ _).mp over
    rw [recV] at row
    simp only [conf] at row
    omega
  have notOver : ys.length + (if red < UScalar.cast .U64 e.mtu then 1 else 0) +
      error.toList.length ≤ Q.val := by
    have : ¬ n10.val < outs.val := fun e => over ((UScalar.lt_equiv _ _).mpr e)
    omega
  simp only [over, ↓reduceIte]
  have isFull : types.Rows.is_full s.paths = ok (decide (s.paths.len ≥ H)) := rfl
  simp only [isFull, bind_ok]
  by_cases full : (decide (at_ ≥ H) && decide (s.paths.len ≥ H)) = true
  · refine ⟨false, s, by simp only [full, ↓reduceIte], rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => ?_⟩
    have prow : (m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes))).length ≤ H.val := fit.2.2.2.2.2.2.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at full
    have g2 : H.val ≤ s.paths.len.val := (UScalar.le_equiv _ _).mp full.2
    have pl := pathsV.1
    simp only [full.1, ↓reduceIte] at pl
    rw [pl] at prow
    have := h.1
    omega
  simp only [full, Bool.false_eq_true, ↓reduceIte, slot_charge_end bytes inst s m rel, bind_ok,
    fits_after_none bytes inst s m rel charge]
  by_cases room : s.storage.val + charge.val ≤ s.config.state_budget.val
  swap
  · refine ⟨false, s, by simp only [room, decide_false, Bool.false_eq_true, ↓reduceIte], rfl,
      HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun fit => room ?_⟩
    have := fit.1
    rw [stor] at this
    simpa [conf] using this
  -- Taken: the rows, the queue and the storage count.
  simp only [room, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
  have lowEq : lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes) =
      { m.pathEntry true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6 with
        mtu := (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes)).mtu
        lastError := some m.now, probeMtu := none } := rfl
  have updV : path
      { source := e.source, destination := e.destination, tos := e.tos,
        mtu := UScalar.cast .U32 red, last_error := some s.now,
        last_increase := e.last_increase, last_probe := e.last_probe, probe_mtu := none } =
      lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4) (held bytes c.bytes) := by
    rw [lowEq, lowV, ← view]
    simp [path, red32, rel.now]
  have notFull : ¬ (at_ ≥ H ∧ s.paths.len ≥ H) := by
    intro hh; apply full; simp [hh.1, hh.2]
  obtain ⟨r0, base, hself2, hbase, baseRoom, baseP⟩ : ∃ r0 base,
      (if at_ < H then do
          let (_, r) ← s.paths.remove at_
          ok { s with paths := r }
        else ok s) = ok { s with paths := r0 } ∧ RowsHolds r0 base ∧ base.length < H.val ∧
      (base ++
        [({ source := e.source, destination := e.destination, tos := e.tos,
            mtu := UScalar.cast .U32 red, last_error := some s.now,
            last_increase := e.last_increase, last_probe := e.last_probe,
            probe_mtu := none } : engine.PathMtu)]).map path =
        m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
          (held bytes c.bytes)) := by
    rcases which with ⟨lt, rfl⟩ | ⟨rfl, kn⟩
    · have ltH : at_ < H := (UScalar.lt_equiv _ _).mpr (by have := h.2.1; omega)
      obtain ⟨r', hr', hold'⟩ := rows_remove_spec h at_ lt
      have on : (path xs[at_.val]).on true (a16 i3) (a16 i4) 0 = true := by
        rw [on_iff_key, view]
        simpa using pathEntry_key m true (a16 i3) (a16 i4) 0 (conf s.config Q S F H).mtu6
      refine ⟨r', xs.eraseIdx at_.val, by simp [ltH, hr'], hold', ?_, ?_⟩
      · rw [List.length_eraseIdx_of_lt lt]; have := h.2.1; omega
      · rw [putPath_held hm rel.onePath lt on _ lkey, List.map_append, List.map_singleton, updV]
    · have none : ∀ p ∈ m.pathMtu, p.on true (a16 i3) (a16 i4) 0 = false := by
        intro p hp
        have nf : m.pathMtu.find? (·.on true (a16 i3) (a16 i4) 0) = none := by
          simpa [IpSpec.Machine.knownMtu] using kn
        simpa using List.find?_eq_none.mp nf p hp
      refine ⟨s.paths, xs, by simp, h, ?_, ?_⟩
      · have : ¬ s.paths.len ≥ at_ := fun g =>
          notFull ⟨(UScalar.le_equiv _ _).mpr (le_refl _), g⟩
        have := (UScalar.le_equiv _ _).not.mp this
        have := h.1; omega
      · rw [putPath_fresh none _ lkey, List.map_append, List.map_singleton, updV, hm]
  simp only [hself2, bind_ok]
  obtain ⟨r1, hr1, hold1⟩ := rows_push_spec hbase baseRoom
    { source := e.source, destination := e.destination, tos := e.tos,
      mtu := UScalar.cast .U32 red, last_error := some s.now, last_increase := e.last_increase,
      last_probe := e.last_probe, probe_mtu := none }
  simp only [hr1, bind_ok]
  -- The notice, if the estimate went down, then the error, go last in the
  -- upper queue (`hand_up`); nothing else changes.
  have hys' : Upper bytes { s with paths := r1 } ys := hys
  obtain ⟨t1, ht1, ⟨qa, qb, et1⟩, zs, hold2, zsv⟩ : ∃ t1,
      (if red < UScalar.cast .U64 e.mtu then do
          let (_, t4) ← engine.Ip.hand_up inst { s with paths := r1 }
            (engine.Output.PathMtuChanged
              { source := e.source, destination := e.destination, tos := e.tos,
                mtu := UScalar.cast .U32 red })
          ok t4
        else ok { s with paths := r1 }) = ok t1 ∧
      (∃ q q', t1 = { s with paths := r1, received := q, outputs := q' }) ∧
      ∃ zs, Upper bytes t1 zs ∧
        zs = ys ++ (if red < UScalar.cast .U64 e.mtu then
          [engine.Output.PathMtuChanged
            { source := e.source, destination := e.destination, tos := e.tos,
              mtu := UScalar.cast .U32 red }] else []) := by
    by_cases hn : red < UScalar.cast .U64 e.mtu
    · obtain ⟨r, t, hu, cases⟩ := hand_up_spec bytes inst { s with paths := r1 } ys hys'
        (engine.Output.PathMtuChanged
          { source := e.source, destination := e.destination, tos := e.tos,
            mtu := UScalar.cast .U32 red })
      rcases cases with ⟨_, rfl, ⟨q, q', rfl⟩, held'⟩ | ⟨long, -, -⟩
      · exact ⟨_, by simp [hn, hu], ⟨q, q', rfl⟩, _, held', by simp [hn]⟩
      · exfalso; simp [hn] at notOver; omega
    · exact ⟨{ s with paths := r1 }, by simp [hn], ⟨s.received, s.outputs, rfl⟩, ys, hys',
        by simp [hn]⟩
  simp only [uncurry_apply_pair]
  simp only [ht1, bind_ok]
  subst et1
  obtain ⟨qc, qd, hq2, hnone, hold3⟩ : ∃ qc qd,
      (∀ x, error = some x →
        engine.Ip.hand_up inst { s with paths := r1, received := qa, outputs := qb } x =
          ok (true, { s with paths := r1, received := qc, outputs := qd })) ∧
      (error = none → qc = qa ∧ qd = qb) ∧
      Upper bytes { s with paths := r1, received := qc, outputs := qd } (zs ++ error.toList) := by
    cases error with
    | none => exact ⟨qa, qb, by simp, fun _ => ⟨rfl, rfl⟩, by simpa using hold2⟩
    | some x =>
      obtain ⟨r, t, hu, cases⟩ := hand_up_spec bytes inst
        { s with paths := r1, received := qa, outputs := qb } zs hold2 x
      rcases cases with ⟨_, rfl, ⟨q, q', rfl⟩, held'⟩ | ⟨long, -, -⟩
      · refine ⟨q, q', fun y hy => ?_, by simp, by simpa using held'⟩
        cases hy
        exact hu
      · exfalso
        rw [zsv] at long
        by_cases hn : red < UScalar.cast .U64 e.mtu
        · simp only [hn, ↓reduceIte, List.length_append, List.length_singleton,
            Option.toList_some] at long notOver
          omega
        · simp only [hn, ↓reduceIte, List.length_append, List.length_nil,
            Option.toList_some, List.length_singleton] at long notOver
          omega
  have budget := s.config.state_budget.hBounds
  obtain ⟨st, hst, stv⟩ := ok_of_spec (U64.add_spec (x := s.storage) (y := charge)
    (by clear * - room budget; scalar_tac))
  -- The spec state, in the form the engine's moves give it.
  have mEq : loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes) (error.toList.map (output bytes)) =
      { m with
        pathMtu := m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
          (held bytes c.bytes))
        received := m.received ++ ((if red < UScalar.cast .U64 e.mtu then
          [engine.Output.PathMtuChanged
            { source := e.source, destination := e.destination, tos := e.tos,
              mtu := UScalar.cast .U32 red }] else []) ++ error.toList).map (output bytes) } := by
    unfold loweredState6
    rw [noticeEq]
    by_cases hn : red < UScalar.cast .U64 e.mtu <;> simp [hn]
  have fit : (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
      (held bytes c.bytes) (error.toList.map (output bytes))).Fits (conf s.config Q S F H) := by
    apply fitsOf
    · rw [stor]; simpa [conf] using room
    · rw [recV]; simpa [conf] using notOver
    · have pl := pathsV.1
      show (m.putPath (lowered6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes))).length ≤ H.val
      rw [pl]
      have := h.2.1
      split
      · rename_i ge
        have : ¬ s.paths.len ≥ H := fun g => notFull ⟨ge, g⟩
        have := (UScalar.le_equiv _ _).not.mp this
        have := h.1
        omega
      · omega
    all_goals rfl
  have relFinal : Rel bytes { s with paths := r1, received := qc, outputs := qd, storage := st }
      (loweredState6 (conf s.config Q S F H) m (a16 i3) (a16 i4)
        (held bytes c.bytes) (error.toList.map (output bytes))) := by
    rw [mEq]
    refine estimate_rel bytes s m rel r1 hold1 baseP.symm ?_ ?_ qc qd hmq yIn yFresh ?_ ?_ ?_ st ?_
      (mEq ▸ fit)
    · have lk := lkey
      simp only [Prod.mk.injEq] at lk
      exact putPath_one rel.onePath _ (by rw [lk.1, lk.2.2.2]; rfl)
    · exact putPath_family rel.pathFamily _ (by rw [lsrc, ldst, length_a16, length_a16])
    · rw [← List.append_assoc, ← zsv]; exact hold3
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · rw [List.mem_singleton.mp hx]; trivial
        · simp at hx
      · exact errIn x (by simpa using hx)
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · split at hx
        · rw [List.mem_singleton.mp hx]; trivial
        · simp at hx
      · exact errFresh x (by simpa using hx)
    · rw [← mEq, stor, stv]
  refine ⟨true, { s with paths := r1, received := qc, outputs := qd, storage := st }, ?_, rfl,
    HandlesStep.of_same rfl rfl rfl rfl, by simpa using ⟨fit, relFinal⟩⟩
  cases error with
  | none =>
    obtain ⟨rfl, rfl⟩ := hnone rfl
    simp [hst]
  | some x =>
    simp [hq2 x rfl, hst]

end Named6

/-! ## The arm -/

section Arm6

variable {B : Type} (bytes : B → List U8)

/-- A bounded IPv6 packet's control and two copies of its message are far
below a `u64`. -/
theorem control6_storage_small (packet : B) (at_ : receive6.Walking) (position : Usize)
    (src dst : U128) (hop : U8) (spec : Option fictionet_core.net.header.Address)
    (hin : ControlIn bytes (builtControl6 packet at_ position src dst hop spec))
    (bounded : at_.limit.val ≤ 2 ^ 32 + 39) :
    (control bytes (builtControl6 packet at_ position src dst hop spec)).storage +
      2 * (held bytes (builtControl6 packet at_ position src dst hop spec).bytes).length <
        2 ^ 40 := by
  have sa : IpSpec.storageAddress (optAddr spec) ≤ 16 := by
    cases spec with
    | none => simp [optAddr, IpSpec.storageAddress]
    | some a => cases a <;> simp [optAddr, addr, IpSpec.storageAddress, length_a4, length_a16]
  have hh := held_length bytes _ hin.1
  have hb := held_length bytes _ hin.2
  have upper := hin.2.1
  simp only [control_storage_eq, builtControl6, addr, length_a16] at hh hb upper ⊢
  simp only [hh, hb, show (0#usize).val = 0 from rfl, Nat.sub_zero]
  omega

/-- RFC 8201 4 and 5.2, RFC 4443 3.2, `IcmpAction.error6` with
`reportReceived` and `receivedPmtu`: a valid ICMPv6 Packet Too Big with
discovery on, dispatched with fewer than two released rows. A report below
1280 octets, or one whose quote names no kept sent packet, is discarded and
the released row freed. Otherwise the quoted path's estimate is lowered
(never raised, never below 1280), a lower estimate is noticed and the
transport error goes up; the engine takes it exactly when the spec's drain
of it fits, and is otherwise unchanged. -/
theorem dispatch6_too_big6 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 = 2 ∧ (conf s.config Q S F H).discover6 = true)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec))
    (sentLength : ∀ p ∈ m.sent, p.bytes.length ≤ IpSpec.quoteRoom p.ipv6)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨k2, disc⟩ := kind
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  set c6 := IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
    (optAddr spec) with hc6
  have c6b : c6.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := rfl
  have c6v : c6.ipv6 = true := rfl
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = c6.bytes := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have k2b : byteAt c6.bytes 0 = 2 := by rw [c6b]; exact k2
  have ke : k = 2#u8 := UScalar.eq_of_val_eq (by rw [kval, cb, k2b]; rfl)
  have nd : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137) := by rw [k2]; omega
  have front := control6_valid bytes s c hin src dst rfl rfl released payload k hpayload pv hk
    kval (by rw [kval, cb, k2b]; omega) (by rw [view]; exact valid _)
  obtain ⟨lend, settle, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have fcfg := (Freed.of_freedAt freed).config
  have normal1 : ∀ e ∈ m1.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos := by
    rw [frees_pathMtu fr]
    exact normal
  have sent1 : ∀ p ∈ m1.sent, p.bytes.length ≤ IpSpec.quoteRoom p.ipv6 := by
    rw [released6_sent rs]
    exact sentLength
  have disc' : s.config.discover6 = true := disc
  have lt128 : (2#u8 : U8) < 128#u8 := by scalar_tac
  have runFront : ∀ r t, pmtu.Ip.too_big6 inst s c row = ok (r, t) →
      receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, t) := by
    intro r t run
    have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    rw [front, ke]
    simp only [receive6.Ip.icmp6, show (2#u8 = 128#u8) = False by decide,
      show (2#u8 = 129#u8) = False by decide, lt128, ↓reduceIte]
    simp only [lend, bind_ok, uncurry_apply_pair]
    simp only [disc', decide_true, Bool.and_self, ↓reduceIte, inner, bind_ok]
    simp only [run, bind_ok, uncurry_apply_pair, settle]
  have comm := too_big6_freed bytes inst s s1 m m1 rel rel1 row freed c
  have long8 : 8 ≤ (held bytes c.bytes).length := by
    rw [cb, c6b]
    exact (valid (optAddr spec)).2.1
  -- the reported MTU and the quote
  obtain ⟨rep, hrep, repv0⟩ := ok_of_spec (be32_val payload 4#usize (by simp))
  have repv : rep.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4 := by
    have := IpSpec.Interface.be32_eq (held bytes c.bytes) 4
    rw [repv0, pv]
    simp only [show (4#usize).val = 4 from rfl] at this ⊢
    omega
  obtain ⟨q, hq, qv⟩ := quote_after8 payload
  have qo : octets q.val = IpSpec.errorQuote c6 := by
    rw [qv, IpSpec.errorQuote, ← cb, ← pv]; simp [octets, List.map_drop]
  obtain ⟨named, hnamed, which⟩ := sent_named6_spec bytes laws s1 m1 rel1 q sent1
  rw [qo] at which
  have dr := fun after => drain_dest6 (cfg := conf s.config Q S F H) (m := m1) (after := after)
    (c := c6) rel1.errors c6v (by rw [k2b]; omega)
  have mine : IpSpec.Dispatch6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      protocol.val position.val at_.fragmented at_.group m1 { m1 with controls := [c6] } := by
    simpa [rel1.controls] using IpSpec.Dispatch6.icmp (cfg := conf s.config Q S F H)
      (p := octets (bytes packet)) (limit := at_.limit.val) (position := position.val)
      (fragmented := at_.fragmented) (linkGroup := at_.group) m1 (optAddr spec) icmp nd specific
      (valid (optAddr spec))
  by_cases quiet : FictionetSpec.Ip.be32 c6.bytes 4 < 1280 ∨
      m1.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c6)) = none
  · -- discarded: only the released row is freed
    have run1 : pmtu.Ip.too_big6 inst s1 c types.END = ok (true, s1) := by
      unfold pmtu.Ip.too_big6
      simp only [hpayload, bind_ok, hrep, lift, hq]
      by_cases low : UScalar.cast .U64 rep < 1280#u64
      · simp only [low, ↓reduceIte, free_slot_end bytes inst s1 m1 rel1, bind_ok]
      · have notLow : ¬ rep.val < 1280 := fun h => low ((UScalar.lt_equiv _ _).mpr (by simpa using h))
        rcases which with ⟨-, found⟩ | ⟨eqH, -⟩
        · exfalso
          rcases quiet with h | h
          · rw [← cb, ← repv] at h; exact notLow h
          · exact found h
        · have ge : named ≥ H := (UScalar.le_equiv _ _).mpr (by rw [eqH])
          simp only [low, ↓reduceIte, hnamed, ge, free_slot_end bytes inst s1 m1 rel1, bind_ok]
    have run : pmtu.Ip.too_big6 inst s c row = ok (true, s1) := by
      rw [comm, run1, fromFreed_ok]
      rfl
    refine ⟨true, s1, runFront _ _ run, fcfg, (Freed.of_freedAt freed).handles, ?_⟩
    simp only [↓reduceIte]
    refine ⟨_, m1, mine,
      (dr m1).mpr (tooBig6_apply_quiet rel1.controls c6v k2b disc quiet).symm, ?_, rel1⟩
    simpa [fcfg] using rel1.fits
  -- the quote names a kept packet and the report is at least 1280 octets
  have big : ¬ FictionetSpec.Ip.be32 c6.bytes 4 < 1280 := fun h => quiet (.inl h)
  have found : m1.sent.find? (IpSpec.quoteMatches true (IpSpec.errorQuote c6)) ≠ none :=
    fun h => quiet (.inr h)
  have below : named < H := by
    rcases which with ⟨below, -⟩ | ⟨-, h⟩
    · exact below
    · exact absurd h found
  have qlong : 40 ≤ q.val.length := by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp found
    have hit := List.find?_some hp
    by_contra hlt
    have short : ¬ 40 ≤ (IpSpec.errorQuote c6).length := by
      rw [← qo, octets_length]; exact hlt
    have no : quoteMatches6 ((IpSpec.errorQuote c6).take 1232) p.bytes = false := by
      unfold quoteMatches6
      simp [short]
    rw [quoteMatches_true, no] at hit
    simp at hit
  obtain ⟨i3, hi3, i3v⟩ := be128_spec q 8#usize (by simp)
    (by simp only [show (8#usize).val = 8 from rfl]; omega)
  obtain ⟨i4, hi4, i4v⟩ := be128_spec q 24#usize (by simp)
    (by simp only [show (24#usize).val = 24 from rfl]; omega)
  have a3 : a16 i3 = IpSpec.source6 (IpSpec.errorQuote c6) := by rw [i3v, qo]; rfl
  have a4' : a16 i4 = IpSpec.destination6 (IpSpec.errorQuote c6) := by rw [i4v, qo]; rfl
  -- the transport error
  obtain ⟨o, hte, oSpec⟩ := transport_error_of6_spec bytes laws s1 c hin rfl long8
  have oCases : (o = none ∧ IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) = none) ∨
      ∃ pp pos e, IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) = some (pp, pos) ∧
        o = some (.TransportError e) ∧ OutputIn bytes (.TransportError e) ∧
        output bytes (.TransportError e) =
          .transportError ⟨control bytes c, pp, ((held bytes c.bytes).drop 8).take pos,
            ((held bytes c.bytes).drop 8).drop pos,
            .v6 (IpSpec.icmp6Message (held bytes c.bytes))⟩ := by
    cases hqp : IpSpec.quotedProtocol6 ((held bytes c.bytes).drop 8) with
    | none =>
      have := oSpec; simp only [hqp] at this
      exact .inl ⟨this, rfl⟩
    | some found =>
      obtain ⟨pp, pos⟩ := found
      have := oSpec; simp only [hqp] at this
      obtain ⟨e, h1, h2, h3⟩ := this
      exact .inr ⟨pp, pos, e, rfl, h1, h2, h3⟩
  have eo : o.toList.map (output bytes) = errorOutput6 c6 := by
    unfold errorOutput6
    rw [IpSpec.errorQuote, ← cb]
    rcases oCases with ⟨hn, hqp⟩ | ⟨pp, pos, e, hqp, rfl, -, eout⟩
    · simp [hn, hqp]
    · simp [hqp, eout, view]
      exact view
  have oIn : ∀ x, o = some x → OutputIn bytes x := by
    intro x hx
    rcases oCases with ⟨hn, -⟩ | ⟨pp, pos, e, -, he, ein, -⟩
    · rw [hn] at hx; cases hx
    · rw [he] at hx; cases hx; exact ein
  have oFresh : ∀ x, o = some x → HandleFresh bytes s1 x := by
    intro x hx
    rcases oCases with ⟨hn, -⟩ | ⟨pp, pos, e, -, he, -, -⟩
    · rw [hn] at hx; cases hx
    · rw [he] at hx; cases hx; trivial
  have oSmall : ∀ x, o = some x → (output bytes x).storage < 2 ^ 60 := by
    intro x hx
    have total := control6_storage_small bytes cloned at_ position src dst hop spec hin inp.bounded
    change (control bytes c).storage + 2 * (held bytes c.bytes).length < 2 ^ 40 at total
    have mb : (message true (held bytes c.bytes)).storage ≤ (held bytes c.bytes).length := by
      rw [message_storage]; split_ifs <;> omega
    rcases oCases with ⟨hn, -⟩ | ⟨pp, pos, e, -, he, -, eout⟩
    · rw [hn] at hx; cases hx
    · rw [he] at hx; cases hx
      rw [eout]
      change (control bytes c).storage + (((held bytes c.bytes).drop 8).take pos).length +
        (((held bytes c.bytes).drop 8).drop pos).length +
        (message true (held bytes c.bytes)).storage < 2 ^ 60
      simp only [List.length_take, List.length_drop]
      omega
  obtain ⟨r, s', run, cfg', hs, out⟩ := too_big6_named bytes laws s1 m1 rel1 c payload hpayload
    rep hrep repv (by rw [repv, cb]; exact big) q hq named hnamed below i3 i4 hi3 hi4 o hte
    oIn oFresh oSmall
  have spec6 : loweredState6 (conf s.config Q S F H) m1 (a16 i3) (a16 i4) (held bytes c.bytes)
        (o.toList.map (output bytes)) =
      (IpSpec.reportReceived (conf s.config Q S F H) { m1 with controls := [c6] } c6).apply
        { ({ m1 with controls := [c6] } : IpSpec.Machine) with controls := [] } := by
    rw [tooBig6_apply_named rel1.controls c6v k2b disc big found rel1.onePath normal1, a3, a4',
      eo, cb]
  rw [fcfg] at out
  have runS : receive6.Ip.dispatch6 inst s packet at_ protocol position released =
      ok (r, if r then s' else s) := runFront _ _ (by rw [comm, run, fromFreed_ok])
  refine ⟨r, if r then s' else s, runS, ?_⟩
  cases r with
  | true =>
    simp only [↓reduceIte] at out ⊢
    rw [spec6] at out
    obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
    have handles : HandlesStep s s' := by rw [eq] at hs; exact hs
    exact ⟨cfg'.trans fcfg, handles, _, _, mine, (dr _).mpr rfl, out.1, out.2⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    obtain ⟨-, nofit⟩ := out
    rw [spec6] at nofit
    refine ⟨rfl, HandlesStep.refl s, rfl, ⟨_, _, mine, (dr _).mpr rfl⟩, ?_⟩
    rintro ⟨mid, after, step, drain, fit⟩
    cases step with
    | ipsec _ security => omega
    | upper _ other => exact other.1 icmp
    | neighbor _ _ nk => exact nd nk
    | neighborBad _ _ nk => exact nd nk
    | icmpBad spec' _ _ _ bad => exact bad (valid spec')
    | icmp spec' _ _ specific' _ =>
      set c6' := IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val
        at_.fragmented spec' with hc6'
      have c6b' : c6'.bytes = c6.bytes := rfl
      have st' : c6'.storage = c6.storage := control6_choice rel.valid specific' specific
      have q' : IpSpec.errorQuote c6' = IpSpec.errorQuote c6 := rfl
      have endState := (drain_dest6 (cfg := conf s.config Q S F H) (m := m1) (c := c6')
        rel1.errors rfl (by rw [c6b', k2b]; omega)).mp (by simpa [rel1.controls] using drain)
      rw [endState, tooBig6_apply_named rel1.controls rfl (by rw [c6b']; exact k2b) disc
        (by rw [c6b']; exact big) (by rw [q']; exact found) rel1.onePath normal1] at fit
      rw [tooBig6_apply_named rel1.controls c6v k2b disc big found rel1.onePath normal1] at nofit
      apply nofit
      rw [q', c6b'] at fit
      unfold loweredState6 at fit ⊢
      exact (fits_received_iff _ _ _ _ (by
        simp only [List.map_append, errorOutput6_storage c6b' st'])).mp fit

/-- **The Packet Too Big arm** (RFC 8201 4 and 5.2, RFC 4443 3.2) in the
`Icmp6Arm` form `packet6_refines_of_open` takes: at any engine related to a
spec state whose kept sent packets fit the history's room and whose Path MTU
rows are normalized, `dispatch6` on a valid Packet Too Big with discovery on
is `Dispatched6`. -/
theorem too_big6_arm {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) :
    TooBig6Arm bytes (Q := Q) (S := S) (F := F) (H := H) inst := by
  intro t mt relt sentLength normal m1 released rs small packet at_ protocol position inp icmp
    valid kind
  exact dispatch6_too_big6 bytes laws t mt m1 relt packet at_ protocol position released rs small
    inp icmp kind valid sentLength normal

end Arm6

end IpRust

#print axioms IpRust.lowered6
#print axioms IpRust.loweredState6
#print axioms IpRust.receivedPmtu_named6
#print axioms IpRust.tooBig6_apply_quiet
#print axioms IpRust.drain_dest6
#print axioms IpRust.notices_putPath6
#print axioms IpRust.tooBig6_apply_named
#print axioms IpRust.errorOutput6_storage
#print axioms IpRust.path_lookup6
#print axioms IpRust.put_estimate_freed
#print axioms IpRust.too_big6_freed
#print axioms IpRust.too_big6_named
#print axioms IpRust.control6_storage_small
#print axioms IpRust.dispatch6_too_big6
#print axioms IpRust.too_big6_arm
