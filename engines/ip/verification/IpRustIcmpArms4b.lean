import IpRustHeld4

/-! # The received IPv4 ICMP errors: `error4`

`transport_error_of4_spec`: `transport_error_of` reads the quote of a
received IPv4 error (`IpSpec.errorQuote`) as `IpSpec.quotedProtocol4` does,
and when it names a protocol builds the transport error `reportReceived`
hands up: the control, the protocol, the quoted header and what follows it.

`dispatch4_error4`: RFC 1122 3.2.2.1, 3.2.2.4 and 3.2.2.5, a received
Destination Unreachable (other than a Fragmentation Needed with Path MTU
discovery on, which is `too_big4`'s), Time Exceeded or Parameter Problem
goes to the transport its quote names (`IcmpAction.error4`); with no named
protocol, nothing is handed up. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- A Path MTU table with one row per path and every row's TOS as
`routeTos` makes it: each row is the one `knownMtu` finds for its own path. -/
theorem knownMtu_self {m : IpSpec.Machine}
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos)
    {e : IpSpec.PathMtu} (he : e ∈ m.pathMtu) :
    m.knownMtu e.ipv6 e.source e.destination e.tos = some e.mtu := by
  unfold IpSpec.Machine.knownMtu
  have hit : e.on e.ipv6 e.source e.destination e.tos = true := by
    simp [IpSpec.PathMtu.on, normal e he]
  cases found : m.pathMtu.find? (·.on e.ipv6 e.source e.destination e.tos) with
  | none =>
    have := List.find?_eq_none.mp found e he
    simp_all
  | some x =>
    have xin := List.mem_of_find?_eq_some found
    have xon := List.find?_some found
    simp only [IpSpec.PathMtu.on, Bool.and_eq_true, beq_iff_eq] at xon
    have key : (x.ipv6, x.source, x.destination, x.tos) =
        (e.ipv6, e.source, e.destination, e.tos) := by
      rw [xon.1.1.1, xon.1.1.2, xon.1.2, xon.2, normal e he]
    have := List.inj_on_of_nodup_map one xin he key
    subst this
    rfl

/-- A received error that changes no Path MTU estimate reports no change:
every row is its path's known estimate. -/
theorem no_changes {m : IpSpec.Machine} (default : IpSpec.PathMtu → Nat)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    m.pathMtu.filter (fun e =>
      decide (e.mtu < (m.knownMtu e.ipv6 e.source e.destination e.tos).getD (default e))) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro e he
  rw [knownMtu_self one normal he]
  simp

/-- What `reportReceived` hands up for a received IPv4 error that changes no
estimate: the transport error, when the quote names a protocol. -/
def errorOutput4 (c : IpSpec.Control) : List IpSpec.Output :=
  match IpSpec.quotedProtocol4 (IpSpec.errorQuote c) with
  | none => []
  | some (p, pos) => [.transportError ⟨c, p, (IpSpec.errorQuote c).take pos,
      (IpSpec.errorQuote c).drop pos, .v4 (IpSpec.icmp4Message c.bytes)⟩]

/-- The received IPv4 errors `error4` takes from `dispatch4`: Destination
Unreachable other than Fragmentation Needed with discovery on (that one is
`too_big4`'s, RFC 1191 3), Time Exceeded and Parameter Problem. -/
def Error4Kind (cfg : IpSpec.Config) (b : List UInt8) : Prop :=
  (FictionetSpec.Ip.byteAt b 0 = 3 ∧ ¬ (FictionetSpec.Ip.byteAt b 1 = 4 ∧ cfg.discover4 = true)) ∨
    FictionetSpec.Ip.byteAt b 0 = 11 ∨ FictionetSpec.Ip.byteAt b 0 = 12

/-- Such an error changes no Path MTU estimate (RFC 1191 3: only
Fragmentation Needed with discovery on does). -/
theorem receivedPmtu_error4 {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (family : c.ipv6 = false) (kind : Error4Kind cfg c.bytes) :
    IpSpec.receivedPmtu cfg m c = m.pathMtu := by
  unfold IpSpec.receivedPmtu
  simp only [family, Bool.false_eq_true, ↓reduceIte]
  rcases kind with ⟨k, notBig⟩ | k | k
  · by_cases b1 : FictionetSpec.Ip.byteAt c.bytes 1 = 4
    · have d : cfg.discover4 = false := by
        cases h : cfg.discover4
        · rfl
        · exact absurd ⟨b1, h⟩ notBig
      simp [d]
    · simp [k, b1]
  · simp [k]
  · simp [k]

/-- The effect of `IcmpAction.error4` on the machine with the control taken:
the machine with `errorOutput4` handed up. -/
theorem error4_apply {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = false) (kind : Error4Kind cfg c.bytes)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } =
      { m with received := m.received ++ errorOutput4 c } := by
  have pm : IpSpec.receivedPmtu cfg { m with controls := [c] } c = m.pathMtu :=
    receivedPmtu_error4 family kind
  unfold IpSpec.reportReceived IpSpec.IcmpEffect.apply
  simp only [family, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pm]
  have none_ : (m.pathMtu.filter (fun e => decide (e.mtu <
      (({ m with controls := [c] } : IpSpec.Machine).knownMtu e.ipv6 e.source e.destination
        e.tos).getD (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4)))) = [] :=
    no_changes (m := m) _ one normal
  rw [none_]
  cases m
  simp only at controls
  subst controls
  simp only [List.map_nil, List.nil_append, List.append_nil, Option.getD_some, Option.getD_none,
    errorOutput4]
  rfl

/-- From an idle machine given one received IPv4 error, the ICMP drain
ends at the machine with `errorOutput4` handed up, and only there. -/
theorem drain_error4 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (errors : m.errors = []) (family : c.ipv6 = false)
    (kind : Error4Kind cfg c.bytes)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    IpSpec.IcmpDrain cfg { m with controls := [c] } after ↔
      after = { m with received := m.received ++ errorOutput4 c } := by
  have kind3 : FictionetSpec.Ip.byteAt c.bytes 0 = 3 ∨ FictionetSpec.Ip.byteAt c.bytes 0 = 11 ∨
      FictionetSpec.Ip.byteAt c.bytes 0 = 12 := by
    rcases kind with ⟨k, -⟩ | k | k
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr k)
  have idle : IpSpec.IcmpDrain cfg { m with received := m.received ++ errorOutput4 c }
      { m with received := m.received ++ errorOutput4 c } :=
    .done _ controls errors
  constructor
  · intro drain
    cases drain with
    | done _ head => simp at head
    | error _ _ _ _ _ head => simp [errors] at head
    | control _ _ c' rest effect head action tail =>
      simp only [List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      have effectEq : effect = IpSpec.reportReceived cfg { m with controls := [c] } c := by
        rcases kind3 with k | k | k <;> cases action <;> simp_all [IpSpec.icmp4Message]
      subst effectEq
      rw [error4_apply controls family kind one normal] at tail
      exact drain_idle controls errors tail
  · rintro rfl
    refine .control _ _ c [] _ rfl (.error4 family kind3) ?_
    rw [error4_apply controls family kind one normal]
    exact idle

section Arms

variable {B : Type} (bytes : B → List U8)

/-- A range of a clone of `h`'s buffer, inside `h`'s range: `h`'s octets
from `a` for `b - a` octets. -/
theorem held_sub (h : types.Held B) (t : B) (ht : bytes t = bytes h.buf) (a b : Usize)
    (ha : h.span.start.val ≤ a.val) (hb : b.val ≤ h.span.end.val) :
    held bytes ({ buf := t, span := { start := a, «end» := b } } : types.Held B) =
      ((held bytes h).drop (a.val - h.span.start.val)).take (b.val - a.val) := by
  simp only [held, octets, ht, List.map_drop, List.map_take, List.drop_take, List.drop_drop,
    List.take_take]
  congr 2 <;> omega

/-- `transport_error_of` on a received IPv4 error of at least eight octets:
the quote after the first eight octets is parsed as `quotedProtocol4`
parses it, and when that names a protocol `p` with the header ending at
`pos`, the output is the spec's transport error with the quoted header
`q.take pos` and the rest `q.drop pos` (RFC 1122 3.2.2: the quote is passed
unchanged). -/
theorem transport_error_of4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (c : engine.Control B) (cin : ControlIn bytes c)
    (v4 : isV6 c.source = false) (long : 8 ≤ (held bytes c.bytes).length) :
    ∃ o, receive.Ip.transport_error_of inst s c false = ok o ∧
      match IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) with
      | none => o = none
      | some (p, pos) => ∃ e, o = some (.TransportError e) ∧
          OutputIn bytes (.TransportError e) ∧
          output bytes (.TransportError e) =
            .transportError ⟨control bytes c, p, ((held bytes c.bytes).drop 8).take pos,
              ((held bytes c.bytes).drop 8).drop pos,
              .v4 (IpSpec.icmp4Message (held bytes c.bytes))⟩ := by
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws c.bytes cin.2
  have slen : sl.val.length = (held bytes c.bytes).length := by
    rw [← slv, octets_length]
  have not8 : ¬ Slice.len sl < 8#usize := by
    intro h
    have : sl.val.length < 8 := h
    omega
  obtain ⟨q, hq, hqv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 8#usize } sl
      (by simp [Slice.length]; omega))
  have qv : octets q.val = (held bytes c.bytes).drop 8 := by
    rw [hqv.1, ← slv]
    simp [octets, List.map_drop]
  have qlen : q.val.length = (held bytes c.bytes).length - 8 := by
    rw [← octets_length, qv, List.length_drop]
  obtain ⟨b0, hb0, b0v⟩ := byte_at_spec q 0#usize
  rw [qv] at b0v
  have b0lt : b0.val < 256 := by scalar_tac
  have and15 : (b0 &&& 15#u8).val = b0.val % 16 := by
    rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have castv : (UScalar.cast .Usize (b0 &&& 15#u8)).val = b0.val % 16 := by
    rw [U8.cast_Usize_val_eq, and15]
  obtain ⟨ihl, hihl, ihlv⟩ := ok_of_spec
    (Usize.mul_spec (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize)
      (by rw [castv]; scalar_tac))
  have ihlv' : ihl.val = b0.val % 16 * 4 := by rw [ihlv, castv]; rfl
  obtain ⟨ver, hver, verv⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  have verv' : ver.val = b0.val / 16 := by
    rw [verv.1, Nat.shiftRight_eq_div_pow]
    rfl
  have ihlQ : FictionetSpec.Ip.v4Ihl ((held bytes c.bytes).drop 8) = b0.val % 16 := by
    simp only [FictionetSpec.Ip.v4Ihl, b0v]
    rfl
  have front : ∀ y, receive.Ip.transport_error_of inst s c false = y ↔
      (do
        let parsed ←
          if ((20#usize ≤ Slice.len q ∧ ver = 4#u8) ∧ 20#usize ≤ ihl) ∧ ihl ≤ Slice.len q then do
            let i7 ← wire.byte_at q 9#usize
            ok (some (i7, ihl))
          else ok none
        match parsed with
        | none => ok none
        | some found =>
          let (protocol, position) := found
          let base ← c.bytes.span.start + 8#usize
          let t ← inst.corecloneCloneInst.clone c.bytes.buf
          let i1 ← base + position
          ok (some (engine.Output.TransportError
            { control := c, protocol,
              original_header := { buf := t, span := { start := base, «end» := i1 } },
              quoted := { buf := t, span := { c.bytes.span with start := i1 } } }))) = y := by
    intro y
    unfold receive.Ip.transport_error_of
    simp only [hsl, bind_ok, not8, ↓reduceIte, Slice.index_SliceIndexRangeFromUsizeSliceInst, hq,
      Bool.false_eq_true, hb0, lift, hihl, hver, ge_iff_le, decide_eq_true_eq, Bool.and_eq_true]
    exact Iff.rfl
  have lenq : (Slice.len q).val = q.val.length := rfl
  have cond : (((20#usize ≤ Slice.len q ∧ ver = 4#u8) ∧ 20#usize ≤ ihl) ∧ ihl ≤ Slice.len q) ↔
      (20 ≤ ((held bytes c.bytes).drop 8).length ∧
        FictionetSpec.Ip.byteAt ((held bytes c.bytes).drop 8) 0 / 16 = 4 ∧
        5 ≤ FictionetSpec.Ip.v4Ihl ((held bytes c.bytes).drop 8) ∧
        FictionetSpec.Ip.v4Ihl ((held bytes c.bytes).drop 8) * 4 ≤
          ((held bytes c.bytes).drop 8).length) := by
    have b0v' : FictionetSpec.Ip.byteAt ((held bytes c.bytes).drop 8) 0 = b0.val := b0v.symm
    rw [UScalar.le_equiv, UScalar.le_equiv, UScalar.le_equiv, u_eq, lenq, verv', ihlQ, b0v',
      List.length_drop, ← qlen, ihlv']
    simp only [show (20#usize : Usize).val = 20 from rfl, show (4#u8 : U8).val = 4 from rfl]
    omega
  have hin := cin.2
  have hlen := held_length bytes c.bytes hin
  by_cases good : ((20#usize ≤ Slice.len q ∧ ver = 4#u8) ∧ 20#usize ≤ ihl) ∧ ihl ≤ Slice.len q
  · have g := cond.mp good
    have qp : IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) =
        some (FictionetSpec.Ip.v4Protocol ((held bytes c.bytes).drop 8), ihl.val) := by
      unfold IpSpec.quotedProtocol4
      split_ifs
      rw [ihlQ, ihlv']
    obtain ⟨pr, hpr, prv⟩ := byte_at_spec q 9#usize
    rw [qv] at prv
    have ihlLe : ihl.val + 8 ≤ (held bytes c.bytes).length := by
      have := g.2.2.2
      rw [ihlQ, List.length_drop] at this
      omega
    obtain ⟨base, hbase, basev⟩ := ok_of_spec
      (Usize.add_spec (x := c.bytes.span.start) (y := 8#usize) (by scalar_tac))
    have basev' : base.val = c.bytes.span.start.val + 8 := by rw [basev]; rfl
    obtain ⟨t, ht, htv⟩ := laws.clone c.bytes.buf
    obtain ⟨i1, hi1, i1v⟩ := ok_of_spec
      (Usize.add_spec (x := base) (y := ihl) (by scalar_tac))
    have i1v' : i1.val = c.bytes.span.start.val + 8 + ihl.val := by rw [i1v, basev']
    refine ⟨some (.TransportError
      { control := c, protocol := pr,
        original_header := { buf := t, span := { start := base, «end» := i1 } },
        quoted := { buf := t, span := { c.bytes.span with start := i1 } } }),
      (front _).mpr (by simp only [good, and_self, ↓reduceIte, hpr, bind_ok, hbase, ht]; simp [hi1]), ?_⟩
    rw [qp]
    have ohIn : HeldIn bytes ({ buf := t, span := { start := base, «end» := i1 } } : types.Held B) := by
      refine ⟨by simp only; omega, ?_⟩
      simp only [htv]
      have := hin.2
      omega
    have qIn : HeldIn bytes ({ buf := t, span := { c.bytes.span with start := i1 } } : types.Held B) := by
      refine ⟨by simp only; omega, ?_⟩
      simp only [htv]
      exact hin.2
    refine ⟨_, rfl, ⟨cin, ohIn, qIn⟩, ?_⟩
    have oh : held bytes ({ buf := t, span := { start := base, «end» := i1 } } : types.Held B) =
        ((held bytes c.bytes).drop 8).take ihl.val := by
      rw [held_sub bytes c.bytes t htv base i1 (by omega) (by omega), basev', i1v']
      congr 2 <;> omega
    have qq : held bytes ({ buf := t, span := { c.bytes.span with start := i1 } } : types.Held B) =
        ((held bytes c.bytes).drop 8).drop ihl.val := by
      rw [held_sub bytes c.bytes t htv i1 c.bytes.span.end (by omega) (by omega), i1v',
        List.drop_drop]
      rw [show c.bytes.span.start.val + 8 + ihl.val - c.bytes.span.start.val = 8 + ihl.val by omega]
      apply List.take_of_length_le
      rw [List.length_drop, hlen]
      omega
    simp only [output, message, v4, Bool.false_eq_true, ↓reduceIte, oh, qq]
    congr 1
    rw [prv]
    rfl
  · have qp : IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) = none := by
      unfold IpSpec.quotedProtocol4
      split_ifs with h
      · exact absurd (cond.mpr h) good
      · rfl
    refine ⟨none, (front _).mpr (by simp only [good, ↓reduceIte, bind_ok]), ?_⟩
    rw [qp]

/-- RFC 1122 3.2.2.1, 3.2.2.4 and 3.2.2.5, `IcmpAction.error4`: a received
Destination Unreachable (other than Fragmentation Needed with discovery on),
Time Exceeded or Parameter Problem goes to the transport its quote names,
unchanged, when the output fits; with no protocol named, nothing goes up
and the engine takes it. -/
theorem dispatch4_error4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : Error4Kind (conf s.config Q S F H) (held bytes payload))
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec))
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨k, hk, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨k1, hk1, k1v⟩ := byte_at_spec sl 1#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  let c : engine.Control B :=
    { source := .V4 src, destination := .V4 dst, hop_limit := ttl,
      fragment_header := fragmented, spec_dest := spec, header := h', bytes := payload }
  set c4 := IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
    (held bytes payload) fragmented (optAddr spec) with hc4
  have c4b : c4.bytes = held bytes payload := by rw [hc4]; rfl
  have view : control bytes c = c4 :=
    control_view4 bytes m inp spec fragmented ttl (by simpa [hdrv] using tv) hv'
  obtain ⟨checkedKind, checked, iff⟩ := valid_icmp4_spec c4 rfl sl (by rw [slv, c4b])
  have accepted : checkedKind = true := iff.mpr (valid (optAddr spec))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  rw [slv] at kv k1v
  have kv' : FictionetSpec.Ip.byteAt (held bytes payload) 0 = k.val := kv.symm
  have k1v' : FictionetSpec.Ip.byteAt (held bytes payload) 1 = k1.val := k1v.symm
  have kinds : k = 3#u8 ∨ k = 11#u8 ∨ k = 12#u8 := by
    rcases kind with ⟨k3, -⟩ | k11 | k12
    · exact .inl (UScalar.eq_of_val_eq (kv'.symm.trans k3))
    · exact .inr (.inl (UScalar.eq_of_val_eq (kv'.symm.trans k11)))
    · exact .inr (.inr (UScalar.eq_of_val_eq (kv'.symm.trans k12)))
  have noecho : (k = 8#u8) = False := by
    rcases kinds with rfl | rfl | rfl <;> decide
  have notBig : k = 3#u8 → (decide (k1 = 4#u8) && s.config.discover4) = false := by
    intro k3
    rcases kind with ⟨-, nb⟩ | k11 | k12
    · cases d : s.config.discover4
      · simp
      · have ne : k1 ≠ 4#u8 := fun e => nb ⟨by rw [k1v', e]; rfl, d⟩
        simp [ne]
    · rw [kv', k3] at k11
      simp at k11
    · rw [kv', k3] at k12
      simp at k12
  have toTE : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
      types.END = receive.Ip.transport_error inst s c false types.END := by
    unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hk, noecho, Bool.and_false, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok]
    rcases kinds with rfl | rfl | rfl
    · simp only [hk1, bind_ok, notBig rfl, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rfl
    · rfl
  have cin : ControlIn bytes c := ⟨hin', inp.payloadIn⟩
  have long8 : 8 ≤ (held bytes payload).length := by
    have := (valid (optAddr spec)).2.1
    rw [← c4b]
    exact this
  obtain ⟨o, hte, oSpec⟩ := transport_error_of4_spec bytes laws s c cin rfl long8
  have dr := fun after => drain_error4 (cfg := conf s.config Q S F H) (m := m) (after := after)
    (c := c4) rel.controls rel.errors rfl (by rw [c4b]; exact kind) rel.onePath normal
  have mine : IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header) (held bytes payload)
      fragmented rep (held bytes invoking) m { m with controls := [c4] } := by
    simpa [rel.controls] using IpSpec.Dispatch4.icmp (cfg := conf s.config Q S F H)
      (h := held bytes header) (payload := held bytes payload) (fragmented := fragmented)
      (reportable := rep) (invoking := held bytes invoking) m (optAddr spec)
      (by rw [inp.protocol]; exact icmp) specific (valid (optAddr spec))
  cases hq : IpSpec.quotedProtocol4 ((held bytes payload).drop 8) with
  | none =>
    have hn : o = none := by
      have := oSpec
      simp only [c, hq] at this
      exact this
    have eo : errorOutput4 c4 = [] := by
      simp only [errorOutput4, IpSpec.errorQuote, c4b, hq]
    have runN : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (true, s) := by
      rw [toTE]
      unfold receive.Ip.transport_error
      simp only [hte, bind_ok, hn, free_slot_end bytes inst s m rel]
    refine ⟨true, s, runN, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    refine ⟨_, m, mine, (dr m).mpr ?_, rel.fits, rel⟩
    rw [eo, List.append_nil]
  | some found =>
    obtain ⟨p, pos⟩ := found
    have he : ∃ e, o = some (.TransportError e) ∧ OutputIn bytes (.TransportError e) ∧
        output bytes (.TransportError e) =
          .transportError ⟨control bytes c, p, ((held bytes payload).drop 8).take pos,
            ((held bytes payload).drop 8).drop pos,
            .v4 (IpSpec.icmp4Message (held bytes payload))⟩ := by
      have := oSpec
      simp only [c, hq] at this
      exact this
    obtain ⟨e, rfl, ein, eout⟩ := he
    rw [view] at eout
    have eo : errorOutput4 c4 = [output bytes (.TransportError e)] := by
      rw [eout]
      simp only [errorOutput4, IpSpec.errorQuote, c4b, hq]
    have bound : (output bytes (.TransportError e)).storage < 2 ^ 19 := by
      have db := (delivery_bound4 bytes inp spec v4 rep hin' hl').2
      have cb : (control bytes c).storage ≤
          (delivery bytes (built4 src dst proto spec rep h' payload invoking)).storage := by
        simp only [control_storage_eq, delivery_storage_eq, c, built4]
        omega
      have mb : (message false (held bytes payload)).storage ≤ (held bytes payload).length := by
        rw [message_storage]
        split_ifs <;> omega
      have small := inp.small
      rw [view] at cb
      rw [eout]
      change c4.storage + (((held bytes payload).drop 8).take pos).length +
        (((held bytes payload).drop 8).drop pos).length +
        (message false (held bytes payload)).storage < 2 ^ 19
      simp only [List.length_take, List.length_drop]
      omega
    obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.TransportError e) ein (by omega)
    obtain ⟨r, s', run, cfg', hs, out⟩ := emit_spec bytes inst s m rel (.TransportError e)
      charge charged cv (by omega) ein (by trivial)
    have runS : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') := by
      rw [toTE]
      unfold receive.Ip.transport_error
      simp only [hte, bind_ok]
      exact run
    have emitEq : m.emit (output bytes (.TransportError e)) =
        { m with received := m.received ++ errorOutput4 c4 } := by
      rw [eo]
      rfl
    refine ⟨r, s', runS, cfg', hs, ?_⟩
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, mine, (dr _).mpr emitEq, out.1, out.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, ⟨_, _, mine, (dr _).mpr emitEq⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      have protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = 1 := by
        rw [inp.protocol]; exact icmp
      cases step with
      | ipsec _ security => omega
      | upper _ protocol' => omega
      | unknown protocol' => omega
      | echoBroadcast _ echo =>
        rw [kv'] at echo
        rcases kinds with rfl | rfl | rfl <;> simp at echo
      | icmpBad spec' _ _ bad => exact bad (valid spec')
      | icmp spec' _ specific' _ =>
        set c4' := IpSpec.control4 (IpSpec.stampHeader4 m.now spec' (held bytes header))
          (held bytes payload) fragmented spec' with hc4'
        have c4b' : c4'.bytes = held bytes payload := by rw [hc4']; rfl
        have endState := (drain_error4 (cfg := conf s.config Q S F H) (m := m) (c := c4')
          rel.controls rel.errors rfl (by rw [c4b']; exact kind) rel.onePath normal).mp
          (by simpa [rel.controls] using drain)
        have eo' : errorOutput4 c4' = [.transportError ⟨c4', p,
            ((held bytes payload).drop 8).take pos, ((held bytes payload).drop 8).drop pos,
            .v4 (IpSpec.icmp4Message (held bytes payload))⟩] := by
          simp only [errorOutput4, IpSpec.errorQuote, c4b', hq]
        rw [endState, eo'] at fit
        apply nofit
        rw [eout]
        refine (emit_fits_iff ?_).mpr fit
        simp only [IpSpec.Output.storage]
        rw [control4_choice rel.valid inp.long inp.exact inp.clean specific specific']

/-- A state `Frees` names has the Path MTU table of the state it frees from:
`put` changes only the reassemblies. -/
theorem frees_pathMtu {Q S F H : Usize} {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine}
    {release : Usize} (fr : Frees s m release m1) : m1.pathMtu = m.pathMtu := by
  rcases fr with ⟨-, rfl⟩ | ⟨p, k, -, -, rfl⟩
  · rfl
  · rw [IpSpec.Machine.put_eq]

/-- `dispatch4_error4` with the held row `Frees` names. -/
theorem dispatch4_error4_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : Error4Kind (conf s.config Q S F H) (held bytes payload))
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec))
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_error4 bytes laws _ m1 rel1 inp fragmented rep icmp kind valid
        (by rw [frees_pathMtu fr]; exact normal)

/-! ### Queueing an outgoing ICMP message -/

/-- The machine with one more outgoing ICMP message queued. -/
def queueOut (m : IpSpec.Machine) (o : IpSpec.IcmpOutgoing) : IpSpec.Machine :=
  { m with icmpTransmitted := m.icmpTransmitted ++ [o] }

theorem storage_queueOut (m : IpSpec.Machine) (o : IpSpec.IcmpOutgoing) :
    (queueOut m o).storage = m.storage + (1 + o.storage) := by
  simp only [queueOut, IpSpec.Machine.storage, IpSpec.storageList,
    Admission.charge, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-- A queued message's spec storage is what `outgoing_storage` charges: its
addresses, its options and its data (the types the engine queues carry their
data after the eight-octet header). -/
theorem outgoing_storage_view (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o) :
    (outgoing bytes o).storage = (addr o.source).length + (addr o.destination).length +
      (held bytes o.options).length + (held bytes o.message.data).length := by
  obtain ⟨-, -, kind, -, -, -⟩ := oin
  have b0 : FictionetSpec.Ip.byteAt ([octet o.message.kind, octet o.message.code, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data) 0 =
      o.message.kind.val := by
    simp [FictionetSpec.Ip.byteAt, octet_toNat]
  have len : ([octet o.message.kind, octet o.message.code, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 o.message.rest.val ++ held bytes o.message.data).length =
      8 + (held bytes o.message.data).length := by
    simp [FictionetSpec.Ip.natBytes]
    omega
  simp only [outgoing, IpSpec.IcmpOutgoing.storage, message_storage, b0, len]
  unfold QueuedKind at kind
  split_ifs at kind ⊢ <;> omega

/-- `outgoing` with no reassembly to free (`END`): on success the spec queues
the message's view from the related state and the result fits; otherwise
nothing changed and the result does not fit (the outgoing queue is full or
the budget is spent). -/
theorem outgoing_end_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (o : engine.IcmpOutgoing B) (oin : OutgoingIn bytes o)
    (small : (outgoing bytes o).storage < 2 ^ 63) :
    ∃ r s', receive.Ip.outgoing inst s o types.END = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        (queueOut m (outgoing bytes o)).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (queueOut m (outgoing bytes o))
      else s' = s ∧ ¬ (queueOut m (outgoing bytes o)).Fits (conf s.config Q S F H) := by
  obtain ⟨xs, ring, hm, hout⟩ := rel.icmp
  have sv := outgoing_storage_view bytes o oin
  obtain ⟨n, hn, hnv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o oin.1
    oin.2.1 (by omega)
  obtain ⟨charge, hc, hcv⟩ := add_ok 1#u64 n (by rw [show (1#u64).val = 1 from rfl]; omega)
  have cv : charge.val = 1 + (outgoing bytes o).storage := by
    rw [hcv, hnv, sv]; rfl
  obtain ⟨len, hlen, hlenv⟩ := DequeProofs.len_spec s.icmp xs ring
  have room := rel.room
  unfold receive.Ip.outgoing
  simp only [hn, hc, hlen, bind_ok]
  have stor : (queueOut m (outgoing bytes o)).storage = s.storage.val + charge.val := by
    rw [storage_queueOut, rel.storage, cv]
  by_cases full : len ≥ Q
  · simp only [full, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    intro fit
    have rows := fit.2.2.2.1
    have nq : Q.val ≤ len.val := (UScalar.le_equiv _ _).mp full
    simp only [queueOut, List.length_append, List.length_singleton, hm, List.length_map,
      conf] at rows
    omega
  have open_row : xs.length < Q.val := by
    have : ¬ Q.val ≤ len.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [full, ↓reduceIte, slot_charge_end bytes inst s m rel, bind_ok]
  rw [fits_after_spec inst s charge 0#u64 (by simp) room]
  by_cases fits : s.storage.val - (0#u64 : U64).val + charge.val ≤ s.config.state_budget.val
  · simp only [fits, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
    obtain ⟨r, d, push, cases⟩ := DequeProofs.push_back_spec s.icmp xs ring o
    rw [push]
    rcases cases with ⟨_, rfl, ring'⟩ | ⟨long, -, -⟩
    · have fz : s.storage.val + charge.val ≤ s.config.state_budget.val := by simpa using fits
      obtain ⟨total, ht, htv⟩ := add_ok s.storage charge (by
        have := s.config.state_budget.hBounds
        simp only [UScalarTy.U64_numBits_eq] at this
        omega)
      simp only [ht, bind_ok]
      refine ⟨true, _, rfl, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
      have fit : (queueOut m (outgoing bytes o)).Fits (conf s.config Q S F H) := by
        have f := rel.fits
        unfold IpSpec.Machine.Fits at f ⊢
        simp only [queueOut, List.length_append, List.length_singleton] at f ⊢
        refine ⟨?_, f.2.1, f.2.2.1, ?_, f.2.2.2.2⟩
        · have := stor
          simp only [queueOut] at this
          rw [this]
          simp only [conf]
          omega
        · simp only [hm, List.length_map, conf]
          omega
      simp only [↓reduceIte]
      refine ⟨fit, ?_⟩
      exact
        { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
          icmp := ⟨xs ++ [o], ring', by simp [queueOut, hm], by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hout y hy
            · rw [List.mem_singleton.mp hy]; exact oin⟩
          delivered := rel.delivered, slots := rel.slots, recent := rel.recent, sent := rel.sent
          paths := rel.paths, routes := rel.routes, failed := rel.failed
          controls := rel.controls, errors := rel.errors
          storage := by rw [stor, htv]
          fits := fit
          distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
          pathFamily := rel.pathFamily
          routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
          freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders
          valid := rel.valid, issued := rel.issued, ids := rel.ids }
    · omega
  · simp only [fits, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    intro fit
    have budget := fit.1
    rw [stor] at budget
    simp only [conf] at budget
    simp at fits
    omega

/-! ### Echo Request: `echo4` -/

/-- The Echo Reply `IcmpAction.echo4` queues for an Echo Request control `c`
answered from `src` (RFC 792, RFC 1122 3.2.2.6): its identifier, sequence
number and data. -/
def echoOut4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (c : IpSpec.Control)
    (src : List UInt8) : IpSpec.IcmpOutgoing :=
  IpSpec.echoReply4 cfg m c src (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
    (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8)

/-- From an idle machine given one Echo Request addressed to this host (not
to a group), with specific destination `src`, the ICMP drain ends at the
machine with the Echo Reply queued when the sender defines a single host
(`IcmpAction.echo4`), else at the machine itself
(`IcmpAction.echo4NoDestination`), and only there. -/
theorem drain_echo4 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    {src : List UInt8} (controls : m.controls = []) (errors : m.errors = [])
    (family : c.ipv6 = false) (k8 : FictionetSpec.Ip.byteAt c.bytes 0 = 8)
    (specific : c.specDest = some src)
    (notGroup : (IpSpec.broadcastTo4 cfg c.destination || IpSpec.multicast4 c.destination) = false) :
    IpSpec.IcmpDrain cfg { m with controls := [c] } after ↔
      after = if IpSpec.singleHost4 cfg c.source = true then queueOut m (echoOut4 cfg m c src)
        else m := by
  have reply : (({ outgoing := [IpSpec.echoReply4 cfg { m with controls := [c] } c src
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8)] } :
        IpSpec.IcmpEffect).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] }) =
      queueOut m (echoOut4 cfg m c src) := by
    cases m
    simp only at controls
    subst controls
    simp only [IpSpec.IcmpEffect.apply, queueOut, List.append_nil, Option.getD_none]
    rfl
  have silent : ({} : IpSpec.IcmpEffect).apply
      { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } = m := by
    cases m
    simp only at controls
    subst controls
    simp only [IpSpec.IcmpEffect.apply, List.append_nil, Option.getD_none]
  have message : IpSpec.icmp4Message c.bytes = .echo (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt c.bytes 1))
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 4))
      (BitVec.ofNat 16 (FictionetSpec.Ip.be16 c.bytes 6)) (c.bytes.drop 8) := by
    simp only [IpSpec.icmp4Message, k8]
  have queuedIdle : IpSpec.IcmpDrain cfg (queueOut m (echoOut4 cfg m c src))
      (queueOut m (echoOut4 cfg m c src)) := .done _ controls errors
  constructor
  · intro drain
    cases drain with
    | done _ head => simp at head
    | error _ _ _ _ _ head => simp [errors] at head
    | control _ _ c' rest effect head action tail =>
      simp only [List.cons.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      cases action with
      | echo4 code id sq data source _ message' specific' replyable =>
        rw [message] at message'
        simp only [FictionetSpec.Ip.Icmp4Message.echo.injEq] at message'
        obtain ⟨-, rfl, rfl, rfl⟩ := message'
        rw [specific] at specific'
        cases specific'
        rw [reply] at tail
        rw [drain_idle (show (queueOut m (echoOut4 cfg m c src)).controls = [] from controls)
          (show (queueOut m (echoOut4 cfg m c src)).errors = [] from errors) tail, replyable]
        rfl
      | echo4Group _ _ _ _ _ _ group =>
        rw [notGroup] at group
        cases group
      | echo4NoDestination _ _ _ _ _ _ invalid =>
        rw [silent] at tail
        rw [drain_idle controls errors tail, invalid]
        rfl
      | _ => simp_all [IpSpec.icmp4Message]
  · intro e
    subst e
    cases single : IpSpec.singleHost4 cfg c.source
    · refine .control _ _ c [] {} rfl
        (.echo4NoDestination _ _ _ _ family message single) ?_
      rw [silent]
      exact .done _ controls errors
    · refine .control _ _ c [] _ rfl (.echo4 _ _ _ _ src family message specific single) ?_
      rw [reply]
      exact queuedIdle

/-- The Echo Reply frame `echo4` queues (type 0, code 0, the request's
second word, the data) reads as an Echo Reply with the identifier and the
sequence number of that word. -/
theorem echo_reply_reads (rest : U32) (data : List UInt8) :
    message false ([octet 0#u8, octet 0#u8, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data) =
      .v4 (.echoReply 0 (BitVec.ofNat 16 (rest.val / 65536)) (BitVec.ofNat 16 (rest.val % 65536))
        data) := by
  obtain ⟨b0, b1, -, -, b6, d8⟩ := frame_reads 0#u8 0#u8 rest data
  have hr : rest.val < 4294967296 := by scalar_tac
  have b4 : FictionetSpec.Ip.be16 ([octet 0#u8, octet 0#u8, 0, 0] ++
      FictionetSpec.Ip.natBytes 4 rest.val ++ data) 4 = rest.val / 65536 := by
    simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
      FictionetSpec.Ip.natBytes]
    omega
  simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message, b0, b1, b4, b6, d8]
  rfl

/-- The second word of an ICMP message is its identifier and its sequence
number. -/
theorem be32_split (p : List UInt8) (i : Nat) :
    FictionetSpec.Ip.be32 p i = FictionetSpec.Ip.be16 p i * 65536 + FictionetSpec.Ip.be16 p (i + 2) := by
  simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
  ring_nf

/-- A 16-bit field is below 65536. -/
theorem be16_lt (p : List UInt8) (i : Nat) : FictionetSpec.Ip.be16 p i < 65536 := by
  have a := IpSpec.Interface.byteAt_lt p i
  have b := IpSpec.Interface.byteAt_lt p (i + 1)
  simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, List.range_succ]
  omega

/-- `echo_options4` against `IpSpec.echoOptions4` and `returnRoute4`, on the
received header stamped on arrival (`IpRustEchoOptions4.echo_options4_spec`
states it). -/
def EchoOptions4Contract : Prop :=
  ∀ (h : Slice U8) (sender me : U32) (s : IpSpec.Machine) (c : IpSpec.Control)
    (header : List UInt8) (now : Nat), c.header = octets h.val → c.source = a4 sender →
    octets h.val = IpSpec.stampHeader4 now (some (a4 me)) header → 20 ≤ header.length →
    header.length = FictionetSpec.Ip.v4Ihl header * 4 → IpSpec.optionsFault4 header = none →
    ∃ r d, options.echo_options4 h sender me = ok (r, d) ∧ r.len.val ≤ 40 ∧
      octets (r.bytes.val.take r.len.val) = IpSpec.echoOptions4 s c (a4 me) ∧
      a4 d = (IpSpec.returnRoute4 c).1

/-- `echo4` from a single-host sender, with the specific destination `dst`:
it builds the Echo Reply `echoOut4` makes (RFC 1122 3.2.2.6: identifier,
sequence number and the data whole up to the 65535-octet datagram, the
reflected options, to the first hop of the return route) and queues it with
`outgoing`. -/
theorem echo4_run {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (c : engine.Control B) (src dst : U32) (header : List UInt8)
    (hsrc : c.source = .V4 src) (hspec : c.spec_dest = some (.V4 dst)) (cin : ControlIn bytes c)
    (single : IpSpec.singleHost4 (conf s.config Q S F H) (a4 src) = true)
    (stamped : held bytes c.header = IpSpec.stampHeader4 m.now (some (a4 dst)) header)
    (long : 20 ≤ header.length) (exact : header.length = FictionetSpec.Ip.v4Ihl header * 4)
    (clean : IpSpec.optionsFault4 header = none)
    (long8 : 8 ≤ (held bytes c.bytes).length) (small : (held bytes c.bytes).length < 2 ^ 17)
    (opts : EchoOptions4Contract) :
    ∃ o, receive.Ip.echo4 inst s c types.END = receive.Ip.outgoing inst s o types.END ∧
      OutgoingIn bytes o ∧ (outgoing bytes o).storage < 2 ^ 32 ∧
      outgoing bytes o = echoOut4 (conf s.config Q S F H) m (control bytes c) (a4 dst) := by
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws c.header cin.1
  have csrc : (control bytes c).source = a4 src := by simp [control, hsrc, addr]
  have chdr : (control bytes c).header = octets hdr.val := by simp [control, hdrv]
  obtain ⟨area, destination, hopts, alen, aopts, adst⟩ := opts hdr src dst m (control bytes c)
    header m.now chdr csrc (by rw [hdrv]; exact stamped) long exact clean
  obtain ⟨i, hi, hiv⟩ : ∃ i : U64, lift (UScalar.cast .U64 area.len) = ok i ∧ i.val = area.len.val :=
    ⟨_, rfl, by simp [UScalar.cast_val_eq]; omega⟩
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.div_ceil.spec i 4#u64 (by simp))
  have i1v : i1.val = (area.len.val + 3) / 4 := by
    rw [hi1v, Nat.ceilDiv_eq_add_pred_div, hiv]; rfl
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.mul_spec (x := 4#u64) (y := i1) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.add_spec (x := 28#u64) (y := i2) (by scalar_tac))
  have i3v : i3.val = 28 + 4 * ((area.len.val + 3) / 4) := by
    simp at hi3v hi2v; rw [hi3v, hi2v, i1v]
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (U64.sub_spec (x := 65535#u64) (y := i3) (by
    simp; omega))
  have roomv : room.val = 65535 - (28 + 4 * ((area.len.val + 3) / 4)) := by
    simp at hroomv; omega
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws c.bytes cin.2
  have sllen : sl.val.length = (held bytes c.bytes).length := by rw [← slv, octets_length]
  obtain ⟨idSeq, hidSeq, idSeqv⟩ := ok_of_spec (be32_val sl 4#usize (by simp))
  have idSeqv' : idSeq.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4 := by
    rw [idSeqv, ← slv]
    simp [FictionetSpec.Ip.be32, FictionetSpec.Ip.beNat, List.range_succ]
    ring
  obtain ⟨length, hlength, lengthv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes
    cin.2
  obtain ⟨avail, havail, availv⟩ : ∃ a : U64,
      (if length > 8#u64 then length - 8#u64 else ok 0#u64) = ok a ∧
        a.val = (held bytes c.bytes).length - 8 := by
    by_cases g : length > 8#u64
    · obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.sub_spec (x := length) (y := 8#u64) (by
        have := (UScalar.lt_equiv _ _).mp g; simp at this ⊢; omega))
      refine ⟨a, by simp [g, ha], by simp at hav; omega⟩
    · refine ⟨0#u64, by simp [g], ?_⟩
      have : ¬ 8 < length.val := fun h => g ((UScalar.lt_equiv _ _).mpr h)
      simp; omega
  obtain ⟨taken, htaken, takenv⟩ : ∃ x : U64,
      (if avail < room then ok avail else ok room) = ok x ∧ x.val = min avail.val room.val := by
    by_cases g : avail < room
    · exact ⟨avail, by simp [g], by have := (UScalar.lt_equiv _ _).mp g; omega⟩
    · exact ⟨room, by simp [g], by
        have : ¬ avail.val < room.val := fun h => g ((UScalar.lt_equiv _ _).mpr h); omega⟩
  have hl := held_length bytes c.bytes cin.2
  have endb := cin.2.2
  obtain ⟨start, hstart, startv⟩ := ok_of_spec
    (Usize.add_spec (x := c.bytes.span.start) (y := 8#usize) (by scalar_tac))
  have startv' : start.val = c.bytes.span.start.val + 8 := by rw [startv]; rfl
  obtain ⟨t, ht, htv⟩ := laws.clone c.bytes.buf
  have takenSmall : taken.val ≤ (held bytes c.bytes).length - 8 := by omega
  obtain ⟨i4, hi4, hi4v⟩ : ∃ x : Usize, lift (UScalar.cast .Usize taken) = ok x ∧
      x.val = taken.val := ⟨_, rfl, by
        simp only [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have : 2 ^ 16 ≤ 2 ^ UScalarTy.Usize.numBits := by
          apply Nat.pow_le_pow_right (by norm_num)
          simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
        omega⟩
  obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := start) (y := i4) (by scalar_tac))
  obtain ⟨t1, i6, hti, optHeld, optIn⟩ : ∃ (t1 : B) (i6 : Usize),
      (if area.len = 0#usize then ok (t, 0#usize) else do
        let draft ← inst.draft area.len
        let s1 ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := area.len }
          area.bytes.to_slice
        let draft1 ← inst.write draft 0#usize s1
        let t2 ← inst.«seal» draft1
        ok (t2, area.len)) = ok (t1, i6) ∧
      held bytes ({ buf := t1, span := { start := 0#usize, «end» := i6 } } : types.Held B) =
        octets (area.bytes.val.take area.len.val) ∧
      HeldIn bytes ({ buf := t1, span := { start := 0#usize, «end» := i6 } } : types.Held B) := by
    by_cases z : area.len = 0#usize
    · refine ⟨t, 0#usize, by simp [z], by simp [held, octets, z], ⟨le_refl _, by simp⟩⟩
    · obtain ⟨d, hd, dv⟩ := laws.fresh area.len (by unfold maxDraft; omega)
      obtain ⟨s1, hs1, s1v⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := area.len }
          area.bytes.to_slice (by simp; omega))
      obtain ⟨d', hd', d'v⟩ := laws.write d 0#usize s1 (by
        rw [dv]; have h2 := s1v.2; simp only [Slice.length] at h2; simp; omega)
      obtain ⟨b, hb, bv⟩ := laws.finish d'
      have bval : bytes b = area.bytes.val.take area.len.val := by
        rw [bv, d'v, dv, s1v.1]
        have h2 := s1v.2
        simp only [Slice.length] at h2
        simp [List.slice]
        omega
      refine ⟨b, area.len, ?_, ?_, ⟨by simp, ?_⟩⟩
      · simp only [z, ↓reduceIte, hd, hs1, hd', hb,
          bind_ok]
      · simp [held, bval, octets]
      · simp only [bval, List.length_take]
        simp; omega
  let o : engine.IcmpOutgoing B :=
    { source := .V4 dst, destination := .V4 destination, tos := 0#u8, hop_limit := s.ttl,
      options := { buf := t1, span := { start := 0#usize, «end» := i6 } },
      message := ⟨0#u8, 0#u8, idSeq, ⟨t, ⟨start, i5⟩⟩⟩,
      fragment := true }
  have dataIn : HeldIn bytes o.message.data := by
    refine ⟨by simp only [o]; omega, ?_⟩
    simp only [o, htv]
    omega
  have dataHeld : held bytes o.message.data =
      ((held bytes c.bytes).drop 8).take taken.val := by
    simp only [o]
    rw [held_sub bytes c.bytes t htv start i5 (by omega) (by omega), startv', hi5v, hi4v]
    congr 2 <;> omega
  have oin : OutgoingIn bytes o := by
    refine ⟨optIn, dataIn, by simp [o, QueuedKind, isV6], by simp [o, RestOk, isV6], rfl, ?_⟩
    rw [dataHeld]
    simp only [List.length_take, List.length_drop]
    unfold maxDraft
    omega
  refine ⟨o, ?_, oin, ?_, ?_⟩
  · unfold receive.Ip.echo4
    simp only [hspec, hsrc, single_host4_spec s.config Q S F H src, single, ↓reduceIte, hhdr,
      bind_ok, hopts, hsl, hidSeq, hlength, havail, hstart, ht]
    simp [hi, core.num.U64.div_ceil, hi1, hi2, hi3, hroom]
    have hT : (if avail.val < room.val then ok avail else ok room) = (ok taken : Result U64) := by
      split_ifs with g
      · simpa [(UScalar.lt_equiv _ _).mpr g] using htaken
      · simpa [show ¬ avail < room from fun h => g ((UScalar.lt_equiv _ _).mp h)] using htaken
    rw [hT]
    simp only [bind_ok, hi4, hi5, hti]
    rfl
  · rw [outgoing_storage_view bytes o oin]
    have ol : (held bytes o.options).length ≤ 40 := by
      simp only [o]
      rw [optHeld, octets_length, List.length_take]
      omega
    have dl : (held bytes o.message.data).length ≤ (held bytes c.bytes).length := by
      rw [dataHeld]
      simp only [List.length_take, List.length_drop]
      omega
    simp only [o, addr, length_a4] at ol dl ⊢
    omega
  · have r16 := be32_split (held bytes c.bytes) 4
    have cb : (control bytes c).bytes = held bytes c.bytes := rfl
    simp only [outgoing, o, addr, isV6, echo_reply_reads, dataHeld, echoOut4, IpSpec.echoReply4]
    rw [← adst, ← aopts, optHeld, rel.ttl, cb, idSeqv', r16]
    have id16 : (FictionetSpec.Ip.be16 (held bytes c.bytes) 4 * 65536 +
        FictionetSpec.Ip.be16 (held bytes c.bytes) 6) / 65536 =
          FictionetSpec.Ip.be16 (held bytes c.bytes) 4 := by
      have := be16_lt (held bytes c.bytes) 6
      omega
    have sq16 : (FictionetSpec.Ip.be16 (held bytes c.bytes) 4 * 65536 +
        FictionetSpec.Ip.be16 (held bytes c.bytes) 6) % 65536 =
          FictionetSpec.Ip.be16 (held bytes c.bytes) 6 := by
      have := be16_lt (held bytes c.bytes) 6
      omega
    rw [id16, sq16]
    have alen' : (octets (area.bytes.val.take area.len.val)).length = area.len.val := by
      rw [octets_length, List.length_take]
      simp; omega
    rw [alen', takenv, availv, roomv]
    congr 3
    rw [← List.take_take, List.take_of_length_le (by simp [List.length_take])]
    congr 1
    omega

/-- RFC 1122 3.2.1.3: a datagram for a single host's address has that
address as its only specific destination. -/
theorem specDest_single {cfg : IpSpec.Config} {d : List UInt8} {spec : Option (List UInt8)}
    (notGroup : (IpSpec.broadcastTo4 cfg d || IpSpec.multicast4 d) = false)
    (h : IpSpec.SpecDest cfg false d spec) : spec = some d := by
  unfold IpSpec.SpecDest at h
  simp only [Bool.false_eq_true, ↓reduceIte, notGroup] at h
  exact h

/-- RFC 792 and RFC 1122 3.2.2.6, `IcmpAction.echo4`: an Echo Request to
this host's address from a sender that defines a single host is answered
with an Echo Reply (its identifier, sequence number and data, the reflected
options, to the first hop of the return route), queued when it fits; from
any other sender it is discarded (`echo4NoDestination`). -/
theorem dispatch4_echo4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1) (k8 : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8)
    (notGroup : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = false)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec))
    (opts : EchoOptions4Contract) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  rw [inp.destination] at specific
  have sd := specDest_single notGroup specific
  have specv : spec = some (.V4 dst) := by
    cases spec with
    | none => simp [optAddr] at sd
    | some a =>
      obtain ⟨x, rfl⟩ := v4 a rfl
      simp only [optAddr, addr, Option.some.injEq] at sd
      rw [a4_inj sd]
  subst specv
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨k, hk, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  let c : engine.Control B :=
    { source := .V4 src, destination := .V4 dst, hop_limit := ttl,
      fragment_header := fragmented, spec_dest := some (.V4 dst), header := h', bytes := payload }
  set c4 := IpSpec.control4 (IpSpec.stampHeader4 m.now (some (a4 dst)) (held bytes header))
    (held bytes payload) fragmented (some (a4 dst)) with hc4
  have view : control bytes c = c4 :=
    control_view4 bytes m inp (some (.V4 dst)) fragmented ttl (by simpa [hdrv] using tv) hv'
  obtain ⟨checkedKind, checked, iff⟩ := valid_icmp4_spec c4 rfl sl (by rw [slv]; rfl)
  have accepted : checkedKind = true := iff.mpr (valid (some (a4 dst)))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  rw [slv] at kv
  have ke : k = 8#u8 := UScalar.eq_of_val_eq (kv.trans k8)
  have toEcho : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
      types.END = receive.Ip.echo4 inst s c types.END := by
    unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, notGroup, Bool.false_and, hsl, hk, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok, ke]
    rfl
  have stampAddr := IpSpec.Interface.stamp_addresses m.now (some (a4 dst)) (held bytes header)
    inp.long
  have c4src : c4.source = a4 src := by rw [hc4]; simp [IpSpec.control4, stampAddr.1, inp.source]
  have c4dst : c4.destination = a4 dst := by
    rw [hc4]; simp [IpSpec.control4, stampAddr.2, inp.destination]
  have dr := fun after => drain_echo4 (cfg := conf s.config Q S F H) (m := m) (after := after)
    (c := c4) (src := a4 dst) rel.controls rel.errors rfl k8 rfl (by rw [c4dst]; exact notGroup)
  have mine : IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header) (held bytes payload)
      fragmented rep (held bytes invoking) m { m with controls := [c4] } := by
    simpa [rel.controls] using IpSpec.Dispatch4.icmp (cfg := conf s.config Q S F H)
      (h := held bytes header) (payload := held bytes payload) (fragmented := fragmented)
      (reportable := rep) (invoking := held bytes invoking) m (some (a4 dst))
      (by rw [inp.protocol]; exact icmp) (by rw [inp.destination]; exact specific)
      (valid (some (a4 dst)))
  -- Every dispatch from `m` with a drain is this one.
  have unique : ∀ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header)
      (held bytes payload) fragmented rep (held bytes invoking) m mid →
      IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
      after = if IpSpec.singleHost4 (conf s.config Q S F H) c4.source = true then
        queueOut m (echoOut4 (conf s.config Q S F H) m c4 (a4 dst)) else m := by
    intro mid after step drain
    have protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = 1 := by
      rw [inp.protocol]; exact icmp
    cases step with
    | ipsec _ security => omega
    | upper _ protocol' => omega
    | unknown protocol' => omega
    | echoBroadcast _ echo group =>
      rw [inp.destination, notGroup] at group
      cases group
    | icmpBad spec' _ _ bad => exact absurd (valid spec') bad
    | icmp spec' _ specific' _ =>
      rw [inp.destination] at specific'
      have e := specDest_single notGroup specific'
      subst e
      exact (dr after).mp (by simpa [rel.controls] using drain)
  cases single : IpSpec.singleHost4 (conf s.config Q S F H) (a4 src) with
  | false =>
    have run : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (true, s) := by
      rw [toEcho]
      unfold receive.Ip.echo4
      simp only [c, single_host4_spec s.config Q S F H src, single, Bool.false_eq_true, ↓reduceIte,
        bind_ok, free_slot_end bytes inst s m rel]
    refine ⟨true, s, run, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    refine ⟨_, m, mine, (dr m).mpr (by rw [c4src, single]; rfl), rel.fits, rel⟩
  | true =>
    obtain ⟨o, runE, oin, osmall, oview⟩ := echo4_run bytes laws s m rel c src dst
      (held bytes header) rfl rfl ⟨hin', inp.payloadIn⟩ single hv' inp.long inp.exact inp.clean
      (by have := (valid (some (a4 dst))).2.1; exact this)
      (by have := inp.small; show (held bytes payload).length < 2 ^ 17; omega) opts
    rw [view] at oview
    obtain ⟨r, s', run, cfg', hs, out⟩ := outgoing_end_spec bytes inst s m rel o oin
      (by omega)
    have runS : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') := by
      rw [toEcho, runE]
      exact run
    have afterEq : queueOut m (outgoing bytes o) =
        if IpSpec.singleHost4 (conf s.config Q S F H) c4.source = true then
          queueOut m (echoOut4 (conf s.config Q S F H) m c4 (a4 dst)) else m := by
      rw [c4src, single, oview]
      rfl
    refine ⟨r, s', runS, cfg', hs, ?_⟩
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, mine, (dr _).mpr afterEq, out.1, out.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      refine ⟨same, ⟨_, _, mine, (dr _).mpr afterEq⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      rw [unique mid after step drain, ← afterEq] at fit
      exact nofit fit

/-- `dispatch4_echo4` with the held row `Frees` names. -/
theorem dispatch4_echo4_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1) (k8 : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8)
    (notGroup : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = false)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec))
    (opts : EchoOptions4Contract) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_echo4 bytes laws _ m1 rel1 inp fragmented rep icmp k8 notGroup valid opts

end Arms

end IpRust

#print axioms IpRust.knownMtu_self
#print axioms IpRust.no_changes
#print axioms IpRust.receivedPmtu_error4
#print axioms IpRust.error4_apply
#print axioms IpRust.drain_error4
#print axioms IpRust.held_sub
#print axioms IpRust.transport_error_of4_spec
#print axioms IpRust.dispatch4_error4
#print axioms IpRust.frees_pathMtu
#print axioms IpRust.dispatch4_error4_frees
#print axioms IpRust.storage_queueOut
#print axioms IpRust.outgoing_storage_view
#print axioms IpRust.outgoing_end_spec
#print axioms IpRust.drain_echo4
#print axioms IpRust.echo_reply_reads
#print axioms IpRust.be32_split
#print axioms IpRust.be16_lt
#print axioms IpRust.echo4_run
#print axioms IpRust.specDest_single
#print axioms IpRust.dispatch4_echo4
#print axioms IpRust.dispatch4_echo4_frees
