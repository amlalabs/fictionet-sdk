import IpRustWhole4

/-! # The IPv4 Redirect and Fragmentation Needed arms of `dispatch4`

A valid ICMP message of type 5 (Redirect, RFC 792, RFC 1122 3.2.2.2) and of
type 3 code 4 with IPv4 Path MTU Discovery on (Fragmentation Needed and DF
Set, RFC 1191 3), dispatched with no held row (`END`), against
`IpSpec.Dispatch4.icmp` and the drain of its one control
(`IcmpAction.redirect4`, `redirect4Bad`, `error4`). The shape is the one of
`dispatch4_user4` (`IpRustIcmpArms4.lean`); `IpRustHeld4.dispatch4_frees`
lifts it to a held row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- The state an IPv4 Redirect's action leaves, from `m` with only that
control queued: `Machine.redirect`. -/
theorem redirect4_effect {m : IpSpec.Machine} (controls : m.controls = []) (c : IpSpec.Control)
    (sender destination : List UInt8) (tos : Option Nat) (gateway : List UInt8) :
    IpSpec.IcmpEffect.apply
      { paths := some (({ m with controls := [c] } : IpSpec.Machine).redirect false sender
          destination tos gateway).pathMtu
        output := (({ m with controls := [c] } : IpSpec.Machine).redirect false sender destination
          tos gateway).received.drop m.received.length
        routes := some (({ m with controls := [c] } : IpSpec.Machine).redirect false sender
          destination tos gateway).routes
        failed := some (m.failed.filter (· != (false, sender))) }
      { m with controls := [] } =
      m.redirect false sender destination tos gateway := by
  cases m
  simp_all [IpSpec.IcmpEffect.apply, IpSpec.Machine.redirect]

/-- An IPv4 Redirect control's drain, the only ICMP work left: the valid
one ends in `Machine.redirect`. -/
theorem drain_redirect4 {cfg : IpSpec.Config} {m after : IpSpec.Machine}
    {c : IpSpec.Control} (controls : m.controls = []) (errors : m.errors = [])
    (family : c.ipv6 = false) {code : BitVec 8} {gateway : BitVec 32} {q : List UInt8}
    (message : IpSpec.icmp4Message c.bytes = .redirect code gateway q)
    (drain : IpSpec.IcmpDrain cfg { m with controls := [c] } after) :
    (code.toNat ≤ 3 ∧ IpSpec.quotedProtocol4 q ≠ none ∧
      IpSpec.RedirectValid cfg m false c.source (IpSpec.destination4 q)
        (if code.toNat ≥ 2 then some (FictionetSpec.Ip.byteAt q 1) else none)
        (FictionetSpec.Ip.natBytes 4 gateway.toNat) ∧
      after = m.redirect false c.source (IpSpec.destination4 q)
        (if code.toNat ≥ 2 then some (FictionetSpec.Ip.byteAt q 1) else none)
        (FictionetSpec.Ip.natBytes 4 gateway.toNat)) ∨
    ((3 < code.toNat ∨ IpSpec.quotedProtocol4 q = none ∨
      ¬ IpSpec.RedirectValid cfg m false c.source (IpSpec.destination4 q)
        (if code.toNat ≥ 2 then some (FictionetSpec.Ip.byteAt q 1) else none)
        (FictionetSpec.Ip.natBytes 4 gateway.toNat)) ∧ after = m) := by
  cases drain with
  | done _ head => simp at head
  | error _ _ _ _ _ head => simp [errors] at head
  | control _ _ c' rest effect head action tail =>
    simp only [List.cons.injEq] at head
    obtain ⟨rfl, rfl⟩ := head
    cases action with
    | redirect4 code' gateway' q' family' message' known complete valid =>
      rw [message] at message'
      simp only [FictionetSpec.Ip.Icmp4Message.redirect.injEq] at message'
      obtain ⟨rfl, rfl, rfl⟩ := message'
      refine .inl ⟨known, complete, valid, ?_⟩
      rw [redirect4_effect controls] at tail
      exact drain_idle (by simpa [IpSpec.Machine.redirect] using controls)
        (by simpa [IpSpec.Machine.redirect] using errors) tail
    | redirect4Bad code' gateway' q' family' message' bad =>
      rw [message] at message'
      simp only [FictionetSpec.Ip.Icmp4Message.redirect.injEq] at message'
      obtain ⟨rfl, rfl, rfl⟩ := message'
      refine .inr ⟨bad, ?_⟩
      have idle : IpSpec.IcmpEffect.apply {} { m with controls := [] } = m := by
        cases m; simp_all [IpSpec.IcmpEffect.apply]
      rw [idle] at tail
      exact drain_idle controls errors tail
    | echo4 _ _ _ _ _ _ message' => rw [message] at message'; cases message'
    | echo4Group _ _ _ _ _ message' => rw [message] at message'; cases message'
    | echo4NoDestination _ _ _ _ _ message' => rw [message] at message'; cases message'
    | echo6 _ _ _ _ _ family' => simp [family] at family'
    | echo6NoDestination _ _ _ _ family' => simp [family] at family'
    | error6 family' => simp [family] at family'
    | user6 family' => simp [family] at family'
    | service6 family' => simp [family] at family'
    | error4 _ kind =>
      simp only [IpSpec.icmp4Message] at message
      rcases kind with k | k | k <;> simp [k] at message
    | user4 _ kind =>
      simp only [IpSpec.icmp4Message] at message
      rcases kind with k | k <;> simp [k] at message
    | service4 _ kind =>
      simp only [IpSpec.icmp4Message] at message
      rcases kind with k | k <;> simp [k] at message
    | timestampDisabled _ kind =>
      simp only [IpSpec.icmp4Message] at message
      simp [kind] at message

/-- The quote after an ICMP header's first eight octets, as `redirect4`
and `too_big4` take it: all of the message past octet 8, or nothing. -/
theorem quote_after8 (sl : Slice U8) :
    ∃ q, (if Slice.len sl ≥ 8#usize then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sl
          { start := 8#usize }
      else core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
          { «end» := 0#usize }) = ok q ∧ q.val = sl.val.drop 8 := by
  split
  · rename_i h
    have h' : 8 ≤ sl.length := by simpa [Slice.len, Slice.length] using h
    refine ⟨sl.drop 8#usize, ?_, ?_⟩
    · simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, h']
    · simp [Slice.drop]
  · rename_i h
    have h' : sl.val.length < 8 := by
      simp [Slice.len] at h; scalar_tac
    refine ⟨Slice.from [] (by simp), by simp [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index], ?_⟩
    simp [List.drop_eq_nil_of_le (Nat.le_of_lt h')]

section Arms

variable {B : Type} (bytes : B → List U8)

/-- RFC 792 and RFC 1122 3.2.2.2: `redirect4` with no held row. A Redirect
with an unknown code (above 3) or a quote with no complete IPv4 header is
discarded with nothing changed; otherwise it is the Redirect upper message
for the sender, the quoted destination, the quoted TOS (codes 2 and 3) and
the Gateway Internet Address. -/
theorem redirect4_end {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (c : engine.Control B) (cin : HeldIn bytes c.bytes) :
    (3 < FictionetSpec.Ip.byteAt (held bytes c.bytes) 1 ∨
        IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) = none →
      receive.Ip.redirect4 inst s c types.END = ok (true, s)) ∧
    (FictionetSpec.Ip.byteAt (held bytes c.bytes) 1 ≤ 3 →
      IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) ≠ none →
      ∃ d g tos, a4 d = IpSpec.destination4 ((held bytes c.bytes).drop 8) ∧
        g.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4 ∧
        tos.map (·.val) = (if 2 ≤ FictionetSpec.Ip.byteAt (held bytes c.bytes) 1 then
          some (FictionetSpec.Ip.byteAt ((held bytes c.bytes).drop 8) 1) else none) ∧
        receive.Ip.redirect4 inst s c types.END =
          send.Ip.redirect inst s c.source (.V4 d) tos (.V4 g)) := by
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws c.bytes cin
  obtain ⟨code, hcode, cv⟩ := byte_at_spec sl 1#usize
  obtain ⟨g, hg, gv⟩ := ok_of_spec (be32_val sl 4#usize (by simp))
  obtain ⟨q, hq, qv⟩ := quote_after8 sl
  obtain ⟨k0, hk0, k0v⟩ := byte_at_spec q 0#usize
  have qo : octets q.val = (held bytes c.bytes).drop 8 := by
    rw [qv, ← slv]; simp [octets, List.map_drop]
  rw [qo] at k0v
  rw [slv] at cv gv
  have free := free_slot_end bytes inst s m rel
  have b15 : (k0 &&& 15#u8).val = k0.val % 16 := by
    rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have i3v : (UScalar.cast .Usize (k0 &&& 15#u8)).val = k0.val % 16 := by
    rw [U8.cast_Usize_val_eq, b15]
  obtain ⟨ihl, hihl, ihlv⟩ := ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (k0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  obtain ⟨i5, hi5, v5, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec k0 4#i32 (by simp) (by simp))
  have v5' : i5.val = k0.val / 16 := by rw [v5, Nat.shiftRight_eq_div_pow]; rfl
  have qlen : q.val.length = ((held bytes c.bytes).drop 8).length := by
    rw [← qo, octets_length]
  have complete : ((((Slice.len q ≥ 20#usize) && (i5 = 4#u8)) && (ihl ≥ 20#usize)) &&
      (ihl ≤ Slice.len q)) = true ↔
      IpSpec.quotedProtocol4 ((held bytes c.bytes).drop 8) ≠ none := by
    have k0v' : k0.val = FictionetSpec.Ip.byteAt ((held bytes c.bytes).drop 8) 0 := by
      simpa using k0v
    have e5 : i5 = 4#u8 ↔ k0.val / 16 = 4 := by
      rw [← v5']; exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    have hl : (Slice.len q).val = ((held bytes c.bytes).drop 8).length := by
      simp [Slice.len, qlen]
    have ihl' : ihl.val = k0.val % 16 * 4 := by rw [ihlv, i3v]; rfl
    have e1 : Slice.len q ≥ 20#usize ↔ 20 ≤ ((held bytes c.bytes).drop 8).length := by
      rw [← hl]; exact UScalar.le_equiv _ _
    have e3 : ihl ≥ 20#usize ↔ 20 ≤ k0.val % 16 * 4 := by
      rw [← ihl']; exact UScalar.le_equiv _ _
    have e4 : ihl ≤ Slice.len q ↔ k0.val % 16 * 4 ≤ ((held bytes c.bytes).drop 8).length := by
      rw [← ihl', ← hl]; exact UScalar.le_equiv _ _
    simp only [Bool.and_eq_true, decide_eq_true_eq, e1, e5, e3, e4, IpSpec.quotedProtocol4,
      FictionetSpec.Ip.v4Ihl, ← k0v']
    split <;> simp_all <;> omega
  have cv' : code.val = FictionetSpec.Ip.byteAt (held bytes c.bytes) 1 := by simpa using cv
  constructor
  · intro bad
    unfold receive.Ip.redirect4
    simp only [hsl, hcode, bind_ok]
    by_cases hc : code > 3#u8
    · simp [hc, free]
    · have known : code.val ≤ 3 := by
        have := (UScalar.lt_equiv _ _).not.mp hc; simp at this; omega
      have no : ¬ ((((Slice.len q ≥ 20#usize) && (i5 = 4#u8)) && (ihl ≥ 20#usize)) &&
          (ihl ≤ Slice.len q)) = true := by
        rw [complete]
        rcases bad with b | b
        · omega
        · simpa using b
      simp only [hc, ↓reduceIte, hg, bind_ok, hq, hk0, lift, hihl, hi5]
      simp only [no]
      simp [free]
  · intro known compl
    have long : 20 ≤ ((held bytes c.bytes).drop 8).length := by
      by_contra h
      apply compl
      simp only [IpSpec.quotedProtocol4]
      split
      · rename_i hh; exact absurd hh.1 h
      · rfl
    obtain ⟨d, hd, dv⟩ := ok_of_spec (be32_val q 16#usize (by simp))
    have da : a4 d = IpSpec.destination4 ((held bytes c.bytes).drop 8) := by
      rw [← qo]
      exact (slice_a4 _ 16 d (by omega) (by rw [qo]; omega) (by simpa using dv)).symm
    have gv' : g.val = FictionetSpec.Ip.be32 (held bytes c.bytes) 4 := by
      simp [gv, IpSpec.Interface.be32_eq]; omega
    have yes : ((((Slice.len q ≥ 20#usize) && (i5 = 4#u8)) && (ihl ≥ 20#usize)) &&
        (ihl ≤ Slice.len q)) = true := complete.mpr compl
    have hc : ¬ code > 3#u8 := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    by_cases two : code ≥ 2#u8
    · have two' : 2 ≤ code.val := (UScalar.le_equiv _ _).mp two
      obtain ⟨t, ht, tv⟩ := byte_at_spec q 1#usize
      refine ⟨d, g, some t, da, gv', ?_, ?_⟩
      · rw [qo] at tv
        simp [two', ← cv', tv]
      · unfold receive.Ip.redirect4
        simp only [hsl, hcode, bind_ok, hc, ↓reduceIte, hg, hq, hk0, lift, hihl, hi5, yes,
          hd, two, ht]
        rfl
    · have two' : ¬ 2 ≤ code.val := fun h => two ((UScalar.le_equiv _ _).mpr h)
      refine ⟨d, g, none, da, gv', ?_, ?_⟩
      · simp [← cv', two']
      · unfold receive.Ip.redirect4
        simp only [hsl, hcode, bind_ok, hc, ↓reduceIte, hg, hq, hk0, lift, hihl, hi5, yes,
          hd, two]
        rfl

/-- RFC 792 and RFC 1122 3.2.2.2: a valid IPv4 Redirect is taken exactly
when the spec's drain of it fits. One with an unknown code, an incomplete
quote, or that is not `RedirectValid` is discarded with nothing changed
(`redirect4Bad`); a valid one updates the route cache entries through the
sender (`redirect4`, `Machine.redirect`), and is refused with nothing changed
when that state does not fit. -/
theorem dispatch4_redirect4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 5)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨spec, h', hspec, hh', specific, v4, hin', hv', hl'⟩ :=
    dispatch4_front bytes laws s m rel inp
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws payload inp.payloadIn
  obtain ⟨k, hk, kv⟩ := byte_at_spec sl 0#usize
  obtain ⟨hdr, hhdr, hdrv⟩ := held_bytes bytes laws h' hin'
  obtain ⟨ttl, httl, tv⟩ := byte_at_spec hdr 8#usize
  let c : engine.Control B :=
    { source := .V4 src, destination := .V4 dst, hop_limit := ttl,
      fragment_header := fragmented, spec_dest := spec, header := h', bytes := payload }
  let cs := IpSpec.control4 (IpSpec.stampHeader4 m.now (optAddr spec) (held bytes header))
    (held bytes payload) fragmented (optAddr spec)
  obtain ⟨checkedKind, checked, iff⟩ := valid_icmp4_spec cs rfl sl slv
  have accepted : checkedKind = true := iff.mpr (valid (optAddr spec))
  have pe : proto = 1#u8 := UScalar.eq_of_val_eq icmp
  have k5 : k = 5#u8 := by
    rw [slv] at kv
    exact UScalar.eq_of_val_eq (kv.trans kind)
  subst k5
  have noecho : (5#u8 = 8#u8) = False := by decide
  have reduce : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
      types.END = receive.Ip.redirect4 inst s c types.END := by
    unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hk, noecho, Bool.and_false, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok]
    rfl
  -- The spec's control and its message.
  have csSource : ∀ sp, (IpSpec.control4 (IpSpec.stampHeader4 m.now sp (held bytes header))
      (held bytes payload) fragmented sp).source = a4 src := fun sp => by
    simp only [IpSpec.control4, (IpSpec.Interface.stamp_addresses m.now sp _ inp.long).1,
      inp.source]
  have message : IpSpec.icmp4Message (held bytes payload) =
      .redirect (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1))
        (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4))
        ((held bytes payload).drop 8) := by
    simp [IpSpec.icmp4Message, kind]
  have codeN : (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat =
      FictionetSpec.Ip.byteAt (held bytes payload) 1 := by
    have : FictionetSpec.Ip.byteAt (held bytes payload) 1 < 256 := by
      simp only [FictionetSpec.Ip.byteAt]
      cases (held bytes payload)[1]? with
      | none => simp
      | some x => simpa using x.toNat_lt
    simp [Nat.mod_eq_of_lt this]
  have protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = 1 := by
    rw [inp.protocol]; exact icmp
  let mine := IpSpec.Dispatch4.icmp (cfg := conf s.config Q S F H)
    (h := held bytes header) (payload := held bytes payload) (fragmented := fragmented)
    (reportable := rep) (invoking := held bytes invoking) m (optAddr spec)
    protocol specific (valid (optAddr spec))
  have mid : ({ m with controls := m.controls ++ [cs] } : IpSpec.Machine) =
      { m with controls := [cs] } := by simp [rel.controls]
  rw [mid] at mine
  -- Every dispatch of this datagram drains like ours.
  have every : ∀ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header)
      (held bytes payload) fragmented rep (held bytes invoking) m mid →
      IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
      IpSpec.IcmpDrain (conf s.config Q S F H) { m with controls := [cs] } after := by
    intro mid after step drain
    cases step with
    | ipsec _ security => omega
    | upper _ protocol' => omega
    | unknown protocol' => omega
    | echoBroadcast _ echo => omega
    | icmpBad spec' _ _ bad => exact absurd (valid spec') bad
    | icmp spec' _ specific' _ =>
      rw [rel.controls, List.nil_append] at drain
      rcases drain_redirect4 rel.controls rel.errors rfl message drain with
        ⟨known, complete, ok, after'⟩ | ⟨bad, after'⟩
      · rw [csSource] at ok after'
        rw [after']
        refine .control _ _ cs [] _ rfl
          (.redirect4 _ _ _ rfl message known complete (by rw [csSource]; exact ok)) ?_
        rw [redirect4_effect rel.controls, csSource]
        exact .done _ (by simpa [IpSpec.Machine.redirect] using rel.controls)
          (by simpa [IpSpec.Machine.redirect] using rel.errors)
      · rw [csSource] at bad
        rw [after']
        refine .control _ _ cs [] {} rfl
          (.redirect4Bad _ _ _ rfl message (by rw [csSource]; exact bad)) ?_
        simpa [IpSpec.IcmpEffect.apply, ← rel.controls] using
          (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H) m rel.controls rel.errors)
  have csS : cs.source = a4 src := csSource _
  have idle : IpSpec.IcmpDrain (conf s.config Q S F H)
      (IpSpec.IcmpEffect.apply {} { ({ m with controls := [cs] } : IpSpec.Machine) with
        controls := [] }) m := by
    simpa [IpSpec.IcmpEffect.apply, ← rel.controls] using
      (IpSpec.IcmpDrain.done (cfg := conf s.config Q S F H) m rel.controls rel.errors)
  obtain ⟨badRun, goodRun⟩ := redirect4_end bytes laws s m rel c inp.payloadIn
  by_cases good : FictionetSpec.Ip.byteAt (held bytes payload) 1 ≤ 3 ∧
      IpSpec.quotedProtocol4 ((held bytes payload).drop 8) ≠ none
  swap
  · -- An unknown code or an incomplete quote: discarded.
    have bad : 3 < FictionetSpec.Ip.byteAt (held bytes payload) 1 ∨
        IpSpec.quotedProtocol4 ((held bytes payload).drop 8) = none := by
      by_cases h : FictionetSpec.Ip.byteAt (held bytes payload) 1 ≤ 3
      · exact .inr (by by_contra hn; exact good ⟨h, hn⟩)
      · exact .inl (by omega)
    refine ⟨true, s, by rw [reduce]; exact badRun bad, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    refine ⟨_, m, mine, ?_, rel.fits, rel⟩
    refine .control _ _ cs [] {} rfl (.redirect4Bad _ _ _ rfl message ?_) idle
    rw [codeN]
    rcases bad with b | b
    · exact .inl b
    · exact .inr (.inl b)
  obtain ⟨known, compl⟩ := good
  have knownN : (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat ≤ 3 := by
    rw [codeN]; exact known
  obtain ⟨d, g, tos, da, gv, tosv, run⟩ := goodRun known compl
  obtain ⟨r, s', go, cfg', hs, up⟩ :=
    redirect_refines bytes inst s m rel (.V4 src) (.V4 d) tos (.V4 g)
  have gb : g.val < 2 ^ 32 := by scalar_tac
  have gw : (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4)).toNat = g.val := by
    rw [BitVec.toNat_ofNat, ← gv, Nat.mod_eq_of_lt gb]
  have msg : IpSpec.Message.redirect (isV6 (types.Address.V4 d)) (addr (.V4 src))
      (addr (.V4 d)) (tos.map (·.val)) (addr (.V4 g)) =
      .redirect false cs.source (IpSpec.destination4 ((held bytes payload).drop 8))
        (if (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat ≥ 2 then
          some (FictionetSpec.Ip.byteAt ((held bytes payload).drop 8) 1) else none)
        (FictionetSpec.Ip.natBytes 4
          (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4)).toNat) := by
    rw [csS, codeN, gw, ← da]
    simp only [isV6, addr, a4]
    rw [show tos.map (·.val) = _ from tosv]
  rw [msg] at up
  have drainOk : IpSpec.RedirectValid (conf s.config Q S F H) m false cs.source
      (IpSpec.destination4 ((held bytes payload).drop 8))
      (if (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat ≥ 2 then
        some (FictionetSpec.Ip.byteAt ((held bytes payload).drop 8) 1) else none)
      (FictionetSpec.Ip.natBytes 4
        (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4)).toNat) →
      IpSpec.IcmpDrain (conf s.config Q S F H) { m with controls := [cs] }
        (m.redirect false cs.source (IpSpec.destination4 ((held bytes payload).drop 8))
          (if (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat ≥ 2 then
            some (FictionetSpec.Ip.byteAt ((held bytes payload).drop 8) 1) else none)
          (FictionetSpec.Ip.natBytes 4
            (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4)).toNat)) := by
    intro ok
    refine .control _ _ cs [] _ rfl (.redirect4 _ _ _ rfl message knownN compl ok) ?_
    rw [redirect4_effect rel.controls]
    exact .done _ (by simpa [IpSpec.Machine.redirect] using rel.controls)
      (by simpa [IpSpec.Machine.redirect] using rel.errors)
  refine ⟨r, s', by rw [reduce, run]; exact go, cfg', hs, ?_⟩
  cases r with
  | true =>
    simp only [↓reduceIte] at up ⊢
    obtain ⟨m', adm, relM⟩ := up
    rcases (IpSpec.redirect_admitted _ _ _ _ _ _ _ _).mp adm with
      ⟨ok, rfl, fit⟩ | ⟨nv, rfl, fit⟩
    · exact ⟨_, _, mine, drainOk ok, fit, relM⟩
    · exact ⟨_, _, mine,
        .control _ _ cs [] {} rfl (.redirect4Bad _ _ _ rfl message (.inr (.inr nv))) idle,
        fit, relM⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at up ⊢
    obtain ⟨same, none'⟩ := up
    have ok : IpSpec.RedirectValid (conf s.config Q S F H) m false cs.source
        (IpSpec.destination4 ((held bytes payload).drop 8))
        (if (BitVec.ofNat 8 (FictionetSpec.Ip.byteAt (held bytes payload) 1)).toNat ≥ 2 then
          some (FictionetSpec.Ip.byteAt ((held bytes payload).drop 8) 1) else none)
        (FictionetSpec.Ip.natBytes 4
          (BitVec.ofNat 32 (FictionetSpec.Ip.be32 (held bytes payload) 4)).toNat) := by
      by_contra nv
      exact none' ⟨m, (IpSpec.redirect_admitted _ _ _ _ _ _ _ _).mpr (.inr ⟨nv, rfl, rel.fits⟩)⟩
    refine ⟨same, ⟨_, _, mine, drainOk ok⟩, ?_⟩
    rintro ⟨mid', after, step, drain, fit⟩
    rcases drain_redirect4 rel.controls rel.errors rfl message (every mid' after step drain) with
      ⟨-, -, -, e⟩ | ⟨bad, -⟩
    · rw [e] at fit
      exact none' ⟨_, (IpSpec.redirect_admitted _ _ _ _ _ _ _ _).mpr (.inl ⟨ok, rfl, fit⟩)⟩
    · rcases bad with b | b | b
      · omega
      · exact compl b
      · exact b ok

end Arms
end IpRust

#print axioms IpRust.redirect4_effect
#print axioms IpRust.drain_redirect4
#print axioms IpRust.quote_after8
#print axioms IpRust.redirect4_end
#print axioms IpRust.dispatch4_redirect4
