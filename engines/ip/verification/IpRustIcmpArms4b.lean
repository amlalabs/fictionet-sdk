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
