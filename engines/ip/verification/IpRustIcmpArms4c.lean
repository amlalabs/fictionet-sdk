import IpRustIcmpArms4b
import IpRustProbe4
import IpGood
import IpRustSendOptions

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
  have msg : IpSpec.Message.redirect (isV6 (fictionet_core.net.header.Address.V4 d)) (addr (.V4 src))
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

section Paths

variable {B : Type}

/-- RFC 1191 6.2: the IPv4 path a Too Big names, looked up as `too_big4`
does (`path_index`, then `path_entry`): the row held for it, whose view is
`Machine.pathEntry`'s, or none and a new entry at the first-hop MTU. -/
theorem path_lookup4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : U32) (tos : U8) :
    ∃ xs at_ e, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path ∧
      pmtu.Ip.path_index inst s (.V4 src) (.V4 dst) tos = ok at_ ∧
      pmtu.Ip.path_entry inst s at_ (.V4 src) (.V4 dst) tos = ok e ∧
      path e = m.pathEntry false (a4 src) (a4 dst) tos.val (conf s.config Q S F H).mtu4 ∧
      isV6 e.source = false ∧ isV6 e.destination = false ∧
      ((∃ lt : at_.val < xs.length, xs[at_.val] = e ∧
          m.knownMtu false (a4 src) (a4 dst) tos.val = some e.mtu.val) ∨
        (at_ = H ∧ m.knownMtu false (a4 src) (a4 dst) tos.val = none ∧
          (path e).mtu = (conf s.config Q S F H).mtu4)) := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  have fam := paths_family rel hm
  obtain ⟨at_, run, atv⟩ := path_index_loop_spec s h fam (.V4 src) (.V4 dst) tos _ 0#usize H rfl
    (by simp)
  rw [ite_yes rfl] at atv
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.add_zero,
    Option.map_id'] at atv
  have out : (∃ lt : at_.val < xs.length,
        (path xs[at_.val]).on (isV6 (.V4 dst)) (addr (.V4 src)) (addr (.V4 dst)) tos.val = true ∧
        ∀ k (hk : k < at_.val),
          (path (xs[k]'(by omega))).on (isV6 (.V4 dst)) (addr (.V4 src)) (addr (.V4 dst))
            tos.val = false) ∨
      (at_ = H ∧ ∀ k (hk : k < xs.length),
        (path xs[k]).on (isV6 (.V4 dst)) (addr (.V4 src)) (addr (.V4 dst)) tos.val = false) := by
    cases hf : xs.findIdx? (onPath (.V4 src) (.V4 dst) tos) with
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
    have found : m.pathMtu.find? (·.on false (a4 src) (a4 dst) tos.val) =
        some (path xs[at_.val]) := by
      rw [hm, List.find?_eq_some_iff_getElem]
      refine ⟨on, at_.val, by simpa using lt, by simp, fun j hj => ?_⟩
      simpa [isV6, addr] using before j (by omega)
    have fe := fam xs[at_.val] (List.getElem_mem lt)
    have dv : isV6 xs[at_.val].destination = false := by
      have := (path_on_spec xs[at_.val] fe (.V4 src) (.V4 dst) tos)
      simp only [path, IpSpec.PathMtu.on, Bool.and_eq_true, beq_iff_eq] at on
      exact on.1.1.1
    refine ⟨xs, at_, xs[at_.val], h, hm, run, ?_, ?_, by rw [fe]; exact dv, dv,
      .inl ⟨lt, rfl, ?_⟩⟩
    · unfold pmtu.Ip.path_entry
      simp [get]
    · simp [IpSpec.Machine.pathEntry, found]
    · simp [IpSpec.Machine.knownMtu, found, path]
  · have past : xs.length ≤ at_.val := by rw [eq]; exact h.2.1
    rw [List.getElem?_eq_none past] at get
    have nothing : m.pathMtu.find? (·.on false (a4 src) (a4 dst) tos.val) = none := by
      rw [hm, List.find?_eq_none]
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      simpa [isV6, addr] using miss k hk
    let fresh : engine.PathMtu :=
      { source := .V4 src, destination := .V4 dst, tos := tos, mtu := s.config.mtu4,
        last_error := none, last_increase := none, last_probe := none, probe_mtu := none }
    refine ⟨xs, at_, fresh, h, hm, run, ?_, ?_, rfl, rfl, .inr ⟨eq, ?_, rfl⟩⟩
    · unfold pmtu.Ip.path_entry
      simp only [get, bind_ok, is_v6_spec, isV6, route_tos_spec, Bool.false_eq_true,
        ↓reduceIte]
      rfl
    · simp [fresh, IpSpec.Machine.pathEntry, nothing, path, isV6, addr, IpSpec.routeTos, conf]
    · simp [IpSpec.Machine.knownMtu, nothing]

end Paths

/-- The plateau search of `legacy_mtu` from position `i`: once found, the
found plateau; otherwise the first plateau from `i` on below `bound`, or
`found`. -/
theorem legacy_mtu_loop_spec (bound : U64) (pl : Array U64 11#usize) :
    ∀ n (i : Usize) (found : U64) (done : Bool), 11 - i.val = n → i.val ≤ 11 →
      ∃ r, pmtu.legacy_mtu_loop bound pl i found done = ok r ∧
        r.val = if done then found.val else
          (((pl.val.drop i.val).find? (fun x => x.val < bound.val)).map (·.val)).getD found.val
  | n, i, found, done, hn, hi => by
    rw [pmtu.legacy_mtu_loop]
    by_cases lt : i < 11#usize
    · have lt' : i.val < 11 := (UScalar.lt_equiv _ _).mp lt
      have len : pl.val.length = 11 := by simp
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Array.index_usize_spec pl i (by simpa using lt'))
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      have drop : pl.val.drop i.val = x :: pl.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
        simp [xv]
      by_cases take : (decide (¬ done = true) && decide (x < bound)) = true
      · obtain ⟨r, run, rv⟩ := legacy_mtu_loop_spec bound pl (n - 1) i2 x true (by omega)
          (by omega)
        refine ⟨r, ?_, ?_⟩
        · simp only [lt, ↓reduceIte, hx, bind_ok, take, hi2]
          exact run
        · simp only [Bool.and_eq_true,
            decide_eq_true_eq] at take
          have xb : x.val < bound.val := (UScalar.lt_equiv _ _).mp take.2
          simp [take.1, rv, drop, xb]
      · obtain ⟨r, run, rv⟩ := legacy_mtu_loop_spec bound pl (n - 1) i2 found done (by omega)
          (by omega)
        refine ⟨r, ?_, ?_⟩
        · simp only [lt, ↓reduceIte, hx, bind_ok, take, Bool.false_eq_true, hi2]
          exact run
        · rw [rv, hv]
          cases done
          · have xb : ¬ x.val < bound.val := fun e => by
              simp [(UScalar.lt_equiv _ _).mpr e] at take
            simp [drop, xb]
          · rfl
    · have ge : 11 ≤ i.val := by
        have : ¬ (11#usize).val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        simp at this; omega
      simp only [lt, ↓reduceIte]
      refine ⟨found, rfl, ?_⟩
      cases done
      · simp [List.drop_eq_nil_of_le (by simp; omega : pl.val.length ≤ i.val)]
      · rfl
  termination_by n => n
  decreasing_by all_goals omega

/-- RFC 1191 5: `legacy_mtu` is the spec's `legacyMtu`, the configured
`oldMtu`, for estimates and lengths a 16-bit field and a 32-bit estimate
hold. -/
theorem legacy_mtu_spec (current total header : U64) :
    ∃ r, pmtu.legacy_mtu current total header = ok r ∧
      r.val = IpSpec.legacyMtu current.val total.val header.val := by
  have corr : ∃ k, (if current ≤ total then if total > header then total - header else ok 0#u64
      else ok total) = ok k ∧
      k.val = if current.val ≤ total.val then total.val - header.val else total.val := by
    by_cases h1 : current ≤ total
    · have h1' : current.val ≤ total.val := (UScalar.le_equiv _ _).mp h1
      by_cases h2 : total > header
      · have h2' : header.val < total.val := (UScalar.lt_equiv _ _).mp h2
        obtain ⟨k, hk, kv⟩ := ok_of_spec (U64.sub_spec (x := total) (y := header)
          (by omega))
        exact ⟨k, by simp [h1, h2, hk], by simp [h1', kv]⟩
      · have h2' : ¬ header.val < total.val := fun e => h2 ((UScalar.lt_equiv _ _).mpr e)
        exact ⟨0#u64, by simp [h1, h2], by simp [h1']; omega⟩
    · have h1' : ¬ current.val ≤ total.val := fun e => h1 ((UScalar.le_equiv _ _).mpr e)
      exact ⟨total, by simp [h1], by simp [h1']⟩
  obtain ⟨k, hk, kv⟩ := corr
  have bnd : ∃ b, (if current < k then ok current else ok k : Result U64) = ok b ∧
      b.val = min current.val k.val := by
    by_cases h : current < k
    · have h' : current.val < k.val := (UScalar.lt_equiv _ _).mp h
      exact ⟨current, by simp [h], by omega⟩
    · have h' : ¬ current.val < k.val := fun e => h ((UScalar.lt_equiv _ _).mpr e)
      exact ⟨k, by simp [h], by omega⟩
  obtain ⟨b, hb, bv⟩ := bnd
  obtain ⟨r, run, rv⟩ := legacy_mtu_loop_spec b _ 11 0#usize 68#u64 false rfl (by simp)
  refine ⟨r, ?_, ?_⟩
  · unfold pmtu.legacy_mtu
    simp only [hk, bind_ok, hb]
    exact run
  · have e : ∀ l : List U64, (l.find? (fun x => decide (x.val < b.val))).map (·.val) =
        (l.map (·.val)).find? (fun n => decide (n < b.val)) := by
      intro l; rw [List.find?_map]; rfl
    rw [rv, IpSpec.legacyMtu]
    simp only [Bool.false_eq_true, ↓reduceIte, e, ← kv, ← bv]
    rfl

/-- RFC 1191 3, 5 and 6.3 (`receivedPmtu`): a Fragmentation Needed and DF
Set with discovery on whose quote names a kept sent packet `p` lowers the
estimate of `p`'s path, keyed by the quoted source and `p`'s destination and
TOS; the new estimate goes last. -/
theorem receivedPmtu_named4 {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (family : c.ipv6 = false) (k3 : FictionetSpec.Ip.byteAt c.bytes 0 = 3)
    (k4 : FictionetSpec.Ip.byteAt c.bytes 1 = 4) (on : cfg.discover4 = true)
    {p : IpSpec.SentPacket}
    (named : m.sent.find? (IpSpec.quoteMatches false (IpSpec.errorQuote c)) = some p) :
    IpSpec.receivedPmtu cfg m c = m.putPath
      { m.pathEntry false (IpSpec.source4 (IpSpec.errorQuote c)) (IpSpec.destination4 p.bytes)
          (FictionetSpec.Ip.byteAt p.bytes 1) cfg.mtu4 with
        mtu := if FictionetSpec.Ip.be16 c.bytes 6 = 0 then
            cfg.oldMtu (m.pathEntry false (IpSpec.source4 (IpSpec.errorQuote c))
              (IpSpec.destination4 p.bytes) (FictionetSpec.Ip.byteAt p.bytes 1) cfg.mtu4).mtu
              (FictionetSpec.Ip.v4TotalLength (IpSpec.errorQuote c))
              (FictionetSpec.Ip.v4Ihl (IpSpec.errorQuote c) * 4)
          else max 68 (min (m.pathEntry false (IpSpec.source4 (IpSpec.errorQuote c))
              (IpSpec.destination4 p.bytes) (FictionetSpec.Ip.byteAt p.bytes 1) cfg.mtu4).mtu
            (FictionetSpec.Ip.be16 c.bytes 6))
        lastError := some m.now, probeMtu := none } := by
  simp [IpSpec.receivedPmtu, family, k3, k4, on, named]

/-- A quote that names no kept sent packet changes no estimate. -/
theorem receivedPmtu_unnamed4 {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (family : c.ipv6 = false)
    (none : m.sent.find? (IpSpec.quoteMatches false (IpSpec.errorQuote c)) = none) :
    IpSpec.receivedPmtu cfg m c = m.pathMtu := by
  simp [IpSpec.receivedPmtu, family, none]

/-- `PathMtu.on` holds exactly for the entries of one key. -/
theorem on_iff_key (p : IpSpec.PathMtu) (v : Bool) (src dst : List UInt8) (tos : Nat) :
    p.on v src dst tos = true ↔
      (p.ipv6, p.source, p.destination, p.tos) = (v, src, dst, IpSpec.routeTos v tos) := by
  simp [IpSpec.PathMtu.on, and_assoc]

/-- `putPath` of an estimate for a path the table holds at row `at_`: the
row goes, the estimate goes last. -/
theorem putPath_held {m : IpSpec.Machine} {xs : List engine.PathMtu}
    (hm : m.pathMtu = xs.map path)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    {v : Bool} {src dst : List UInt8} {tos at_ : Nat} (lt : at_ < xs.length)
    (on : (path xs[at_]).on v src dst tos = true) (e : IpSpec.PathMtu)
    (key : (e.ipv6, e.source, e.destination, e.tos) = (v, src, dst, IpSpec.routeTos v tos)) :
    m.putPath e = (xs.eraseIdx at_).map path ++ [e] := by
  have key' : ∀ p : IpSpec.PathMtu,
      p.on e.ipv6 e.source e.destination e.tos = p.on v src dst tos := by
    intro p
    simp only [Prod.mk.injEq] at key
    obtain ⟨a, b, c, d⟩ := key
    rw [a, b, c, d]
    simp [IpSpec.PathMtu.on, IpSpec.routeTos]
    cases v <;> simp
  unfold IpSpec.Machine.putPath
  simp only [key']
  congr 1
  rw [hm, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]
  set l := xs.map path with hl
  have llt : at_ < l.length := by simp [hl, lt]
  have lon : l[at_].on v src dst tos = true := by simpa [hl] using on
  rw [hm] at one
  have single : ∀ j (hj : j < l.length), l[j].on v src dst tos = true → j = at_ := by
    intro j hj hon
    have kj := (on_iff_key _ _ _ _ _).mp hon
    have ka := (on_iff_key _ _ _ _ _).mp lon
    have := (List.Nodup.getElem_inj_iff one (i := j) (j := at_) (hi := by simpa using hj)
      (hj := by simpa using llt)).mp (by simp [kj, ka])
    exact this
  conv_lhs => rw [← List.take_append_drop at_ l, List.drop_eq_getElem_cons llt]
  rw [List.filter_append, List.filter_cons]
  simp only [lon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  congr 1
  · apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_take] at hj
    have hj' : j < at_ := by omega
    rw [List.getElem_take]
    cases h : l[j].on v src dst tos
    · rfl
    · exact absurd (single j (by omega) h) (by omega)
  · apply List.filter_eq_self.mpr
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_drop] at hj
    rw [List.getElem_drop]
    cases h : l[at_ + 1 + j].on v src dst tos
    · rfl
    · exact absurd (single (at_ + 1 + j) (by omega) h) (by omega)

/-- `putPath` of an estimate for a path the table does not hold: it goes
last. -/
theorem putPath_fresh {m : IpSpec.Machine} {v : Bool} {src dst : List UInt8} {tos : Nat}
    (none : ∀ p ∈ m.pathMtu, p.on v src dst tos = false) (e : IpSpec.PathMtu)
    (key : (e.ipv6, e.source, e.destination, e.tos) = (v, src, dst, IpSpec.routeTos v tos)) :
    m.putPath e = m.pathMtu ++ [e] := by
  unfold IpSpec.Machine.putPath
  congr 1
  apply List.filter_eq_self.mpr
  intro p hp
  simp only [Prod.mk.injEq] at key
  obtain ⟨a, b, c, d⟩ := key
  rw [a, b, c, d]
  have := none p hp
  have e2 : p.on v src dst (IpSpec.routeTos v tos) = p.on v src dst tos := by
    simp [IpSpec.PathMtu.on, IpSpec.routeTos]; cases v <;> simp
  simp [e2, this]

/-- `putPath` keeps one estimate per path, for an estimate whose TOS is as
`routeTos` makes it. -/
theorem putPath_one {m : IpSpec.Machine}
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (e : IpSpec.PathMtu) (normal : IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    ((m.putPath e).map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup := by
  unfold IpSpec.Machine.putPath
  rw [List.map_append, List.nodup_append]
  refine ⟨(List.filter_sublist).map _ |>.nodup one, by simp, ?_⟩
  intro a ha b hb
  simp at hb
  subst hb
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  have off := (List.mem_filter.mp hp).2
  intro same
  have : p.on e.ipv6 e.source e.destination e.tos = true := by
    rw [on_iff_key, normal]; exact same
  simp [this] at off

/-- The rows `putPath` leaves hold addresses of one family each, when the
estimate does. -/
theorem putPath_family {m : IpSpec.Machine}
    (fam : ∀ e ∈ m.pathMtu, e.source.length = e.destination.length)
    (e : IpSpec.PathMtu) (same : e.source.length = e.destination.length) :
    ∀ x ∈ m.putPath e, x.source.length = x.destination.length := by
  intro x hx
  unfold IpSpec.Machine.putPath at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact fam x (List.mem_filter.mp hx).1
  · rw [List.mem_singleton.mp hx]; exact same

/-- An engine that changed only its Path MTU rows, its upper queue (outputs
added at the end) and its storage count is related to the spec state with
the same changes, when that state fits and keeps one estimate per path. -/
theorem estimate_rel {Q S F H : Usize} (bytes : B → List U8) (s : engine.Ip B Q S F H)
    (m : IpSpec.Machine) (rel : Rel bytes s m) {P : List IpSpec.PathMtu}
    {outs : List (engine.Output B)} {ys : List engine.PathMtu}
    (p' : types.Rows engine.PathMtu H) (hp' : RowsHolds p' ys) (hP : P = ys.map path)
    (one : (P.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (fam : ∀ e ∈ P, e.source.length = e.destination.length)
    {xs : List (engine.Output B)} (q' : fictionet_core.queue.Queue engine.Pending Q)
    (o' : fictionet_core.queue.Queue (engine.Output B) Q)
    (hmq : m.received = xs.map (output bytes))
    (hin : ∀ x ∈ xs, OutputIn bytes x) (hfresh : ∀ x ∈ xs, HandleFresh bytes s x)
    (hq' : Upper bytes { s with received := q', outputs := o' } (xs ++ outs))
    (outsIn : ∀ x ∈ outs, OutputIn bytes x) (outsFresh : ∀ x ∈ outs, HandleFresh bytes s x)
    (st : U64)
    (hst : st.val = ({ m with pathMtu := P, received := m.received ++ outs.map (output bytes) } :
      IpSpec.Machine).storage)
    (fit : ({ m with pathMtu := P, received := m.received ++ outs.map (output bytes) } :
      IpSpec.Machine).Fits (conf s.config Q S F H)) :
    Rel bytes { s with paths := p', received := q', outputs := o', storage := st }
      { m with pathMtu := P, received := m.received ++ outs.map (output bytes) } :=
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes
    received := ⟨xs ++ outs, hq', by simp [hmq], by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hin x hx
      · exact outsIn x hx, by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hfresh x hx
      · exact outsFresh x hx⟩
    transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
    slots := rel.slots, recent := rel.recent, sent := rel.sent
    paths := ⟨ys, hp', hP⟩
    routes := rel.routes, failed := rel.failed, controls := rel.controls
    errors := rel.errors, storage := hst.symm, fits := fit, distinct := rel.distinct
    oneRoute := rel.oneRoute, onePath := one, pathFamily := fam
    routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
    freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
    ids := rel.ids, issued := rel.issued }

/-- RFC 1191 3 and 5 (`receivedPmtu`): the estimate a Fragmentation Needed
`b` (the ICMP message's octets) leaves for the IPv4 path `src`, `dst`,
`tos`: max(68, min(estimate, reported)), or the configured search below the
estimate when the router reports 0; its last error is now, its probe is
forgotten. -/
def lowered4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8) (tos : Nat)
    (b : List UInt8) : IpSpec.PathMtu :=
  { m.pathEntry false src dst tos cfg.mtu4 with
    mtu := if FictionetSpec.Ip.be16 b 6 = 0 then
        cfg.oldMtu (m.pathEntry false src dst tos cfg.mtu4).mtu
          (FictionetSpec.Ip.v4TotalLength (b.drop 8)) (FictionetSpec.Ip.v4Ihl (b.drop 8) * 4)
      else max 68 (min (m.pathEntry false src dst tos cfg.mtu4).mtu (FictionetSpec.Ip.be16 b 6))
    lastError := some m.now, probeMtu := none }

/-- The state after a Fragmentation Needed lowers `src`, `dst`, `tos`'s
estimate: the new estimate goes last (`putPath`), a lower estimate is
noticed (`pathMtuChanged`), and `errs` (the transport error, if any)
follow. -/
def loweredState4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8) (tos : Nat)
    (b : List UInt8) (errs : List IpSpec.Output) : IpSpec.Machine :=
  { m with
    pathMtu := m.putPath (lowered4 cfg m src dst tos b)
    received := m.received ++
      ((if (lowered4 cfg m src dst tos b).mtu < (m.pathEntry false src dst tos cfg.mtu4).mtu then
        [.pathMtuChanged false src dst tos (lowered4 cfg m src dst tos b).mtu] else []) ++ errs) }

/-- `pathEntry` is an estimate for the path it is asked for. -/
theorem pathEntry_key (m : IpSpec.Machine) (v : Bool) (src dst : List UInt8) (tos init : Nat) :
    ((m.pathEntry v src dst tos init).ipv6, (m.pathEntry v src dst tos init).source,
      (m.pathEntry v src dst tos init).destination, (m.pathEntry v src dst tos init).tos) =
      (v, src, dst, IpSpec.routeTos v tos) := by
  unfold IpSpec.Machine.pathEntry
  cases h : m.pathMtu.find? (·.on v src dst tos) with
  | none => rfl
  | some x =>
    have hit : x.on v src dst tos = true := by
      have := List.find?_some h; simpa using this
    simpa using (on_iff_key x v src dst tos).mp hit

/-- The configured search of RFC 1191 5 returns a plateau of at most 65535. -/
theorem legacyMtu_le (current total header : Nat) :
    IpSpec.legacyMtu current total header ≤ 65535 := by
  unfold IpSpec.legacyMtu
  simp only
  generalize hf : List.find? _ _ = f
  cases f with
  | none => simp
  | some x =>
    have mem := List.mem_of_find?_eq_some hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    simp only [Option.getD_some]
    omega

/-- The storage of a state whose Path MTU table and upper queue changed. -/
theorem storage_paths_received (m : IpSpec.Machine) (P : List IpSpec.PathMtu)
    (R : List IpSpec.Output) :
    ({ m with pathMtu := P, received := m.received ++ R } : IpSpec.Machine).storage +
        IpSpec.storageList (fun p => p.source.length + p.destination.length) m.pathMtu =
      m.storage + IpSpec.storageList (fun p => p.source.length + p.destination.length) P +
        IpSpec.storageList IpSpec.Output.storage R := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, List.map_append,
    List.sum_append]
  omega

/-- Replacing row `k` of a table by an entry of the same size, moved last,
keeps its storage. -/
theorem storageList_moved {α : Type} (f : α → Nat) (l : List α) (k : Nat) (hk : k < l.length)
    (x : α) (same : f x = f l[k]) :
    IpSpec.storageList f (l.eraseIdx k ++ [x]) = IpSpec.storageList f l := by
  conv_rhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  rw [List.eraseIdx_eq_take_drop_succ]
  simp only [IpSpec.storageList, Admission.charge, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, same]
  omega

/-- RFC 1191 3 and 5: the new estimate `too_big4` computes from the reported
Next-Hop MTU `i3` (octets 6 and 7 of the message) and the current estimate
`old`, as `lowered4` states it. -/
theorem too_big4_reduced (q : Slice U8) (b : List UInt8) (qv : octets q.val = b.drop 8)
    (i3 : U16) (i3v : i3.val = FictionetSpec.Ip.be16 b 6) (old : U32) :
    ∃ red : U64, (if UScalar.cast .U64 i3 = 0#u64 then do
        let i4 ← wire.byte_at q 0#usize
        let ihl ← UScalar.cast .U64 (i4 &&& 15#u8) * 4#u64
        let i7 ← wire.be16 q 2#usize
        pmtu.legacy_mtu (UScalar.cast .U64 old) (UScalar.cast .U64 i7) ihl
      else do
        let lower ← if UScalar.cast .U64 i3 < UScalar.cast .U64 old then
            ok (UScalar.cast .U64 i3) else ok (UScalar.cast .U64 old)
        if lower > 68#u64 then ok lower else ok 68#u64) = ok red ∧
      red.val = if FictionetSpec.Ip.be16 b 6 = 0 then
          IpSpec.legacyMtu old.val (FictionetSpec.Ip.v4TotalLength (b.drop 8))
            (FictionetSpec.Ip.v4Ihl (b.drop 8) * 4)
        else max 68 (min old.val (FictionetSpec.Ip.be16 b 6)) := by
  have c3 : (UScalar.cast .U64 i3).val = i3.val := by simp
  have co : (UScalar.cast .U64 old).val = old.val := by simp
  by_cases z : UScalar.cast .U64 i3 = 0#u64
  · have z' : FictionetSpec.Ip.be16 b 6 = 0 := by
      have := congrArg UScalar.val z; simp at this; omega
    obtain ⟨k, hk, kv⟩ := byte_at_spec q 0#usize
    have b15 : (k &&& 15#u8).val = k.val % 16 := by
      rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have ck : (UScalar.cast .U64 (k &&& 15#u8)).val = k.val % 16 := by
      rw [U8.cast_U64_val_eq, b15]
    obtain ⟨ihl, hihl, ihlv⟩ := ok_of_spec (U64.mul_spec
      (x := UScalar.cast .U64 (k &&& 15#u8)) (y := 4#u64) (by scalar_tac))
    obtain ⟨t, ht, tv⟩ := ok_of_spec (be16_val q 2#usize (by simp))
    obtain ⟨r, hr, rv⟩ := legacy_mtu_spec (UScalar.cast .U64 old) (UScalar.cast .U64 t) ihl
    refine ⟨r, by simp only [z, ↓reduceIte, hk, bind_ok, hihl, ht, hr], ?_⟩
    have e1 : (UScalar.cast .U64 t).val = FictionetSpec.Ip.v4TotalLength (b.drop 8) := by
      rw [U16.cast_U64_val_eq, tv, qv, FictionetSpec.Ip.v4TotalLength,
        IpSpec.Interface.be16_eq]
      rfl
    have e2 : ihl.val = FictionetSpec.Ip.v4Ihl (b.drop 8) * 4 := by
      rw [ihlv, ck, kv, qv]; simp [FictionetSpec.Ip.v4Ihl]
    rw [rv, co, z', e1, e2]
    simp only [↓reduceIte]
  · have z' : FictionetSpec.Ip.be16 b 6 ≠ 0 := by
      intro h; apply z; apply UScalar.eq_of_val_eq; rw [c3, i3v, h]; rfl
    by_cases lt : UScalar.cast .U64 i3 < UScalar.cast .U64 old
    · have lt' : i3.val < old.val := by have := (UScalar.lt_equiv _ _).mp lt; omega
      by_cases big : UScalar.cast .U64 i3 > 68#u64
      · have big' : 68 < i3.val := by have := (UScalar.lt_equiv _ _).mp big; simp at this; omega
        refine ⟨UScalar.cast .U64 i3, by simp only [z, lt, big, ↓reduceIte, bind_ok], ?_⟩
        simp only [z', ↓reduceIte, c3]; omega
      · have big' : ¬ 68 < i3.val := fun e => big ((UScalar.lt_equiv _ _).mpr (by simp; omega))
        refine ⟨68#u64, by simp only [z, lt, big, ↓reduceIte, bind_ok], ?_⟩
        simp only [z', ↓reduceIte]; simp; omega
    · have lt' : ¬ i3.val < old.val := fun e => lt ((UScalar.lt_equiv _ _).mpr (by simp; omega))
      by_cases big : UScalar.cast .U64 old > 68#u64
      · have big' : 68 < old.val := by have := (UScalar.lt_equiv _ _).mp big; simp at this; omega
        refine ⟨UScalar.cast .U64 old, by simp only [z, lt, big, ↓reduceIte, bind_ok], ?_⟩
        simp only [z', ↓reduceIte, co]; omega
      · have big' : ¬ 68 < old.val := fun e => big ((UScalar.lt_equiv _ _).mpr (by simp; omega))
        refine ⟨68#u64, by simp only [z, lt, big, ↓reduceIte, bind_ok], ?_⟩
        simp only [z', ↓reduceIte]; simp; omega

/-- RFC 1191 3, 5 and 6.2 to 6.4: `too_big4` with no held row, once its quote
names a kept sent packet (`sent_named4` gives a row below `H` holding `p`;
`i1` is the quoted source, `i2` and `tos` are `p`'s destination and TOS) and
`transport_error_of` gives `error`. The engine takes it exactly when
`loweredState4` fits, and is then related to it; otherwise nothing changed. -/
theorem too_big4_named {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (bytes : B → List U8) (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (c : engine.Control B) (sl : Slice U8)
    (hsl : types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes = ok sl)
    (slv : octets sl.val = held bytes c.bytes) (q : Slice U8)
    (hq : (if Slice.len sl ≥ 8#usize then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) sl
          { start := 8#usize }
      else core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sl
          { «end» := 0#usize }) = ok q)
    (qv : q.val = sl.val.drop 8)
    (named : Usize) (hnamed : pmtu.Ip.sent_named4 inst s q = ok named) (below : named < H)
    (p : engine.Sent B) (hget : fictionet_core.deque.Deque.get s.sent named = ok (some p))
    (i1 i2 : U32) (tos : U8) (hi1 : wire.be32 q 12#usize = ok i1)
    (hi2 : pmtu.sent_be32 inst.coreconvertAsRefSelfSliceU8Inst p 16#usize = ok i2)
    (htos : pmtu.sent_at inst.coreconvertAsRefSelfSliceU8Inst p 1#usize = ok tos)
    (error : Option (engine.Output B))
    (herror : receive.Ip.transport_error_of inst s c false = ok error)
    (errIn : ∀ x, error = some x → OutputIn bytes x)
    (errFresh : ∀ x, error = some x → HandleFresh bytes s x)
    (errSmall : ∀ x, error = some x → (output bytes x).storage < 2 ^ 60) :
    ∃ r s', pmtu.Ip.too_big4 inst s c types.END = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)
          (error.toList.map (output bytes))).Fits (conf s.config Q S F H) ∧
        Rel bytes s' (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes) (error.toList.map (output bytes)))
      else s' = s ∧
        ¬ (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)
          (error.toList.map (output bytes))).Fits (conf s.config Q S F H) := by
  obtain ⟨xs, at_, e, h, hm, hat, hentry, view, srcV4, dstV4, which⟩ :=
    path_lookup4 inst bytes s m rel i1 i2 tos
  have notGe : ¬ named ≥ H := fun ge => by
    have := (UScalar.le_equiv _ _).mp ge; have := (UScalar.lt_equiv _ _).mp below; omega
  obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (be16_val sl 6#usize (by simp))
  unfold pmtu.Ip.too_big4
  simp only [hsl, bind_ok, hq, hnamed, notGe, ↓reduceIte, hget, hi1, hi2, htos, hat, hentry,
    hi3, herror, lift]
  -- The new estimate.
  have qo : octets q.val = (held bytes c.bytes).drop 8 := by
    rw [qv, ← slv]; simp [octets, List.map_drop]
  have i3v' : i3.val = FictionetSpec.Ip.be16 (held bytes c.bytes) 6 := by
    rw [slv] at i3v; rw [i3v, IpSpec.Interface.be16_eq]; rfl
  obtain ⟨red, hred, redv⟩ := too_big4_reduced q (held bytes c.bytes) qo i3 i3v' e.mtu
  simp only [hred, bind_ok]
  -- The path and its estimate.
  have key := pathEntry_key m false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4
  rw [← view] at key
  simp only [path, Prod.mk.injEq, IpSpec.routeTos, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨-, eSrc, eDst, eTos⟩ := key
  have eTos' : e.tos = tos := UScalar.eq_of_val_eq eTos
  have lowV : (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes)).mtu = red.val := by
    rw [redv]; simp only [lowered4, ← view, path]; rfl
  have entryV : (m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4).mtu =
      e.mtu.val := by rw [← view]; rfl
  have redSmall : red.val < 2 ^ 32 := by
    rw [redv]
    split
    · have := legacyMtu_le e.mtu.val (FictionetSpec.Ip.v4TotalLength ((held bytes c.bytes).drop 8))
        (FictionetSpec.Ip.v4Ihl ((held bytes c.bytes).drop 8) * 4)
      omega
    · have := e.mtu.hBounds; simp at this; omega
  have red32 : (UScalar.cast .U32 red).val = red.val := by
    simp only [UScalar.cast_val_eq]; simp; omega
  have noticeIff : red < UScalar.cast .U64 e.mtu ↔
      (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)).mtu <
        (m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4).mtu := by
    rw [lowV, entryV, UScalar.lt_equiv]; simp
  -- The charges.
  have oct4 : ∀ a : fictionet_core.net.header.Address, isV6 a = false →
      fictionet_core.endpoints.Address.octets a = ok 4#u64 := by
    intro a ha; cases a with
    | V4 _ => rfl
    | V6 _ => simp [isV6] at ha
  have nine : ∀ a b : fictionet_core.net.header.Address, isV6 a = false → isV6 b = false →
      (do
        let i5 ← fictionet_core.endpoints.Address.octets a
        let i6 ← 1#u64 + i5
        let i7 ← fictionet_core.endpoints.Address.octets b
        i6 + i7 : Result U64) = ok 9#u64 := by
    intro a b ha hb
    rw [oct4 a ha, oct4 b hb]
    obtain ⟨x, hx, xv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := 4#u64) (by scalar_tac))
    obtain ⟨y, hy, yv⟩ := ok_of_spec (U64.add_spec (x := x) (y := 4#u64) (by scalar_tac))
    simp only [bind_ok, hx, hy]
    congr 1
    apply UScalar.eq_of_val_eq
    simp at xv yv ⊢; omega
  obtain ⟨added, hadded, addedv⟩ : ∃ a : U64, (if at_ ≥ H then do
      let i5 ← fictionet_core.endpoints.Address.octets (fictionet_core.net.header.Address.V4 i1)
      let i6 ← 1#u64 + i5
      let i7 ← fictionet_core.endpoints.Address.octets (fictionet_core.net.header.Address.V4 i2)
      i6 + i7
    else ok 0#u64) = ok a ∧ a.val = if at_ ≥ H then 9 else 0 := by
    split
    · exact ⟨9#u64, nine _ _ rfl rfl, rfl⟩
    · exact ⟨0#u64, rfl, rfl⟩
  obtain ⟨nc, hnc, ncv⟩ : ∃ a : U64, (if red < UScalar.cast .U64 e.mtu then do
      let i5 ← fictionet_core.endpoints.Address.octets e.source
      let i6 ← 1#u64 + i5
      let i7 ← fictionet_core.endpoints.Address.octets e.destination
      i6 + i7
    else ok 0#u64) = ok a ∧ a.val = if red < UScalar.cast .U64 e.mtu then 9 else 0 := by
    split
    · exact ⟨9#u64, nine _ _ srcV4 dstV4, rfl⟩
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
  simp only [hadded, bind_ok, hnc, hcnt, houts, hi7, hec, hcharge, hn9, hn10]
  -- The spec state, its rows and its storage.
  have lkey : ((lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes)).ipv6,
      (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)).source,
      (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes)).destination,
      (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)).tos) =
      (false, a4 i1, a4 i2, IpSpec.routeTos false tos.val) := by
    simpa [lowered4] using pathEntry_key m false (a4 i1) (a4 i2) tos.val
      (conf s.config Q S F H).mtu4
  have lsrc : (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes)).source = a4 i1 := by simp at lkey; exact lkey.2.1
  have ldst : (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes)).destination = a4 i2 := by simp at lkey; exact lkey.2.2.1
  have len4 : ∀ x : U32, (a4 x).length = 4 := fun x => by simp [a4, FictionetSpec.Ip.natBytes]
  have pathsV : (m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes))).length = xs.length + (if at_ ≥ H then 1 else 0) ∧
      IpSpec.storageList (fun p => p.source.length + p.destination.length)
        (m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes))) =
        IpSpec.storageList (fun p => p.source.length + p.destination.length) m.pathMtu +
          (if at_ ≥ H then 9 else 0) := by
    rcases which with ⟨lt, rfl, -⟩ | ⟨rfl, kn, -⟩
    · have notGe : ¬ at_ ≥ H := fun ge => by
        have := (UScalar.le_equiv _ _).mp ge; have := h.2.1; omega
      have on : (path xs[at_.val]).on false (a4 i1) (a4 i2) tos.val = true := by
        rw [on_iff_key, view]
        simpa using pathEntry_key m false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4
      rw [putPath_held hm rel.onePath lt on _ lkey]
      simp only [notGe, ↓reduceIte, List.length_append, List.length_map,
        List.length_eraseIdx_of_lt lt, List.length_singleton, Nat.add_zero]
      refine ⟨by omega, ?_⟩
      rw [hm, ← List.eraseIdx_map]
      apply storageList_moved _ _ _ (by simpa using lt)
      simp only [List.getElem_map, view]
      rfl
    · have none : ∀ p ∈ m.pathMtu, p.on false (a4 i1) (a4 i2) tos.val = false := by
        intro p hp
        have nf : m.pathMtu.find? (·.on false (a4 i1) (a4 i2) tos.val) = none := by
          simpa [IpSpec.Machine.knownMtu] using kn
        simpa using List.find?_eq_none.mp nf p hp
      have ge : at_ ≥ at_ := (UScalar.le_equiv _ _).mpr (le_refl _)
      rw [putPath_fresh none _ lkey]
      simp only [ge, ↓reduceIte, List.length_append, hm, List.length_map,
        List.length_singleton]
      refine ⟨trivial, ?_⟩
      simp only [IpSpec.storageList, Admission.charge, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lsrc, ldst, len4]
      rfl
  have noticeEq : (if (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes)).mtu <
        (m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4).mtu then
        [IpSpec.Output.pathMtuChanged false (a4 i1) (a4 i2) tos.val
          (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)).mtu]
      else []) =
      (if red < UScalar.cast .U64 e.mtu then
        [output bytes (engine.Output.PathMtuChanged
          { source := e.source, destination := e.destination, tos := e.tos,
            mtu := UScalar.cast .U32 red })]
      else []) := by
    by_cases hn : red < UScalar.cast .U64 e.mtu
    · simp only [hn, noticeIff.mp hn, ↓reduceIte, output, List.cons.injEq, and_true]
      rw [eSrc, eDst, eTos, red32, lowV, dstV4]
    · have hn' := mt noticeIff.mpr hn
      simp only [hn, hn', ↓reduceIte]
  have stor : (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes) (error.toList.map (output bytes))).storage =
      s.storage.val + charge.val := by
    unfold loweredState4
    have base := storage_paths_received m (m.putPath (lowered4 (conf s.config Q S F H) m
      (a4 i1) (a4 i2) tos.val (held bytes c.bytes)))
      ((if (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes)).mtu <
        (m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4).mtu then
        [IpSpec.Output.pathMtuChanged false (a4 i1) (a4 i2) tos.val
          (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes)).mtu]
      else []) ++ error.toList.map (output bytes))
    rw [pathsV.2] at base
    have rs : IpSpec.storageList IpSpec.Output.storage
        ((if (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes)).mtu <
          (m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4).mtu then
          [IpSpec.Output.pathMtuChanged false (a4 i1) (a4 i2) tos.val
            (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
              (held bytes c.bytes)).mtu]
        else []) ++ error.toList.map (output bytes)) =
        (if red < UScalar.cast .U64 e.mtu then 9 else 0) + ec.val := by
      rw [ecv]
      by_cases hn : red < UScalar.cast .U64 e.mtu
      · simp [hn, noticeIff.mp hn, IpSpec.storageList, Admission.charge,
          IpSpec.Output.storage, len4]
      · have hn' := mt noticeIff.mpr hn
        simp [hn, hn', IpSpec.storageList, Admission.charge]
    rw [rs, rel.storage] at base
    rw [chargev, i7v, addedv, ncv]
    omega
  have recV : (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes) (error.toList.map (output bytes))).received.length =
      ys.length + (if red < UScalar.cast .U64 e.mtu then 1 else 0) + error.toList.length := by
    unfold loweredState4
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
    have prow : (m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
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
  have lowEq : lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes) =
      { m.pathEntry false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4 with
        mtu := (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes)).mtu
        lastError := some m.now, probeMtu := none } := rfl
  have updV : path
      { source := e.source, destination := e.destination, tos := e.tos,
        mtu := UScalar.cast .U32 red, last_error := some s.now,
        last_increase := e.last_increase, last_probe := e.last_probe, probe_mtu := none } =
      lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val (held bytes c.bytes) := by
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
        m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes)) := by
    rcases which with ⟨lt, rfl, -⟩ | ⟨rfl, kn, -⟩
    · have ltH : at_ < H := (UScalar.lt_equiv _ _).mpr (by have := h.2.1; omega)
      obtain ⟨r', hr', hold'⟩ := rows_remove_spec h at_ lt
      have on : (path xs[at_.val]).on false (a4 i1) (a4 i2) tos.val = true := by
        rw [on_iff_key, view]
        simpa using pathEntry_key m false (a4 i1) (a4 i2) tos.val (conf s.config Q S F H).mtu4
      refine ⟨r', xs.eraseIdx at_.val, by simp [ltH, hr'], hold', ?_, ?_⟩
      · rw [List.length_eraseIdx_of_lt lt]; have := h.2.1; omega
      · rw [putPath_held hm rel.onePath lt on _ lkey, List.map_append, List.map_singleton, updV]
    · have none : ∀ p ∈ m.pathMtu, p.on false (a4 i1) (a4 i2) tos.val = false := by
        intro p hp
        have nf : m.pathMtu.find? (·.on false (a4 i1) (a4 i2) tos.val) = none := by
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
  have mEq : loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes) (error.toList.map (output bytes)) =
      { m with
        pathMtu := m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
          (held bytes c.bytes))
        received := m.received ++ ((if red < UScalar.cast .U64 e.mtu then
          [engine.Output.PathMtuChanged
            { source := e.source, destination := e.destination, tos := e.tos,
              mtu := UScalar.cast .U32 red }] else []) ++ error.toList).map (output bytes) } := by
    unfold loweredState4
    rw [noticeEq]
    by_cases hn : red < UScalar.cast .U64 e.mtu <;> simp [hn]
  have fit : (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
      (held bytes c.bytes) (error.toList.map (output bytes))).Fits (conf s.config Q S F H) := by
    apply fitsOf
    · rw [stor]; simpa [conf] using room
    · rw [recV]; simpa [conf] using notOver
    · have pl := pathsV.1
      show (m.putPath (lowered4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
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
      (loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes) (error.toList.map (output bytes))) := by
    rw [mEq]
    refine estimate_rel bytes s m rel r1 hold1 baseP.symm ?_ ?_ qc qd hmq yIn yFresh ?_ ?_ ?_ st ?_
      (mEq ▸ fit)
    · have lk := lkey
      simp only [Prod.mk.injEq] at lk
      exact putPath_one rel.onePath _ (by rw [lk.1, lk.2.2.2]; rfl)
    · exact putPath_family rel.pathFamily _ (by rw [lsrc, ldst, len4, len4])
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

section Named

variable {B : Type}

/-- Once a packet is found, `sent_named4_loop` keeps it. -/
theorem sent_named4_loop_found {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (q : Slice U8) (found : Usize) (ne : found ≠ H) :
    ∀ n (i : Usize), s.sent.len.val - i.val = n →
      pmtu.Ip.sent_named4_loop inst s q i found = ok found
  | n, i, hn => by
    rw [pmtu.Ip.sent_named4_loop]
    by_cases lt : i < s.sent.len
    · have lt' : i.val < s.sent.len.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      have := sent_named4_loop_found inst s q found ne (n - 1) i2 (by omega)
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, ne, hi2, this]
    · simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

/-- `sent_named4_loop` from packet `i` with nothing found yet: the first kept
packet from `i` on that `quote_matches4` accepts, or `H` when none is.
`P` is what `quote_matches4` computes of each kept packet. -/
theorem sent_named4_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List (engine.Sent B)} (h : DequeProofs.Holds s.sent xs)
    (q : Slice U8) (P : engine.Sent B → Bool)
    (qm : ∀ p ∈ xs, pmtu.quote_matches4 inst.coreconvertAsRefSelfSliceU8Inst q p = ok (P p)) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      ∃ named, pmtu.Ip.sent_named4_loop inst s q i H = ok named ∧
        ((i.val ≤ named.val ∧ ∃ lt : named.val < xs.length, P xs[named.val] = true ∧
            ∀ k (hk : k < named.val), i.val ≤ k → P (xs[k]'(by omega)) = false) ∨
          (named = H ∧ ∀ k (hk : k < xs.length), i.val ≤ k → P xs[k] = false))
  | n, i, hn, hi => by
    rw [pmtu.Ip.sent_named4_loop]
    have hl := h.1
    have hN := h.2.1
    by_cases lt : i < s.sent.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := DequeProofs.get_spec s.sent xs h i
      rw [List.getElem?_eq_getElem lt'] at get
      have qi := qm xs[i.val] (List.getElem_mem lt')
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      by_cases hit : P xs[i.val] = true
      · have neH : i ≠ H := fun e => by
          have : i.val = H.val := by rw [e]
          omega
        have keep := sent_named4_loop_found inst s q i neH (s.sent.len.val - i2.val) i2 rfl
        refine ⟨i, ?_, .inl ⟨le_refl _, lt', hit, fun k hk hik => by omega⟩⟩
        simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, qi, hit,
          hi2, keep]
      · have miss : P xs[i.val] = false := by simpa using hit
        obtain ⟨named, run, out⟩ := sent_named4_loop_spec inst s h q P qm (n - 1) i2
          (by omega) (by omega)
        refine ⟨named, ?_, ?_⟩
        · simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, get, qi,
            miss, Bool.false_eq_true, hi2, run]
        · rcases out with ⟨le, lt2, on, before⟩ | ⟨eq, none⟩
          · refine .inl ⟨by omega, lt2, on, fun k hk hik => ?_⟩
            by_cases e : k = i.val
            · subst e; exact miss
            · exact before k hk (by omega)
          · refine .inr ⟨eq, fun k hk hik => ?_⟩
            by_cases e : k = i.val
            · subst e; exact miss
            · exact none k hk (by omega)
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.sent.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte]
      exact ⟨H, rfl, .inr ⟨rfl, fun k hk hik => by omega⟩⟩
  termination_by n => n
  decreasing_by omega

end Named

section Sent

variable {B : Type} (bytes : B → List U8)

/-- Octet `at` of a kept sent packet is octet `at` of what the spec keeps
of it (`sentBytes`): its headers, then its body; zero past the end. -/
theorem sent_at_spec {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (p : engine.Sent B) (pin : SentIn bytes p)
    (at_ : Usize) :
    ∃ b, pmtu.sent_at inst.coreconvertAsRefSelfSliceU8Inst p at_ = ok b ∧
      b.val = FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val := by
  have hl : (UScalar.cast .Usize p.head_len).val = p.head_len.val := by simp
  have head72 : p.head.val.length = 72 := by simp
  have tl : (octets (p.head.val.take p.head_len.val)).length = p.head_len.val := by
    rw [octets_length, List.length_take, head72]; have := pin.1; omega
  unfold pmtu.sent_at
  simp only [lift, bind_ok]
  by_cases lt : at_ < UScalar.cast .Usize p.head_len
  · have lt' : at_.val < p.head_len.val := by rw [← hl]; exact (UScalar.lt_equiv _ _).mp lt
    obtain ⟨x, hx, xv⟩ := index_ok p.head at_ (by have := pin.1; simp; omega)
    refine ⟨x, by simp [lt, hx], ?_⟩
    rw [sentBytes, IpSpec.Interface.byteAt_append_left _ _ _ (by rw [tl]; exact lt')]
    simp only [FictionetSpec.Ip.byteAt, octets, List.getElem?_map, List.getElem?_take, lt',
      ↓reduceIte, xv, Option.map_some, Option.getD_some]
    simp [octet_toNat]
  · have ge : p.head_len.val ≤ at_.val := by
      have := (UScalar.lt_equiv _ _).not.mp lt; rw [hl] at this; omega
    obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws p.body pin.2
    obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := at_)
      (y := UScalar.cast .Usize p.head_len) (by rw [hl]; exact ge))
    obtain ⟨b, hb, bv⟩ := byte_at_spec sl d
    refine ⟨b, by simp [lt, hsl, hd, hb], ?_⟩
    rw [bv, slv, sentBytes, IpSpec.Interface.byteAt_append_right _ _ _ (by rw [tl]; exact ge),
      tl, dv.1, hl]

/-- Octets `at .. at + 4` of a kept sent packet, most significant first. -/
theorem sent_be32_spec {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (p : engine.Sent B) (pin : SentIn bytes p)
    (at_ : Usize) (small : at_.val + 3 < 2 ^ 32) :
    ∃ v, pmtu.sent_be32 inst.coreconvertAsRefSelfSliceU8Inst p at_ = ok v ∧
      v.val = FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val * 16777216 +
        FictionetSpec.Ip.byteAt (sentBytes bytes p) (at_.val + 1) * 65536 +
        FictionetSpec.Ip.byteAt (sentBytes bytes p) (at_.val + 2) * 256 +
        FictionetSpec.Ip.byteAt (sentBytes bytes p) (at_.val + 3) := by
  obtain ⟨b0, h0, v0⟩ := sent_at_spec bytes laws p pin at_
  obtain ⟨a1, ha1, va1⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  obtain ⟨a2, ha2, va2⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
  obtain ⟨a3, ha3, va3⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 3#usize) (by scalar_tac))
  obtain ⟨b1, h1, v1⟩ := sent_at_spec bytes laws p pin a1
  obtain ⟨b2, h2, v2⟩ := sent_at_spec bytes laws p pin a2
  obtain ⟨b3, h3, v3⟩ := sent_at_spec bytes laws p pin a3
  have lt0 := b0.hBounds; have lt1 := b1.hBounds; have lt2 := b2.hBounds; have lt3 := b3.hBounds
  simp at lt0 lt1 lt2 lt3
  obtain ⟨s0, hs0, vs0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (UScalar.cast .U32 b0) (24#i32) U32.size (by decide) (by decide)
    (by simp [U32.size, U32.numBits]))
  obtain ⟨s1, hs1, vs1, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (UScalar.cast .U32 b1) (16#i32) U32.size (by decide) (by decide)
    (by simp [U32.size, U32.numBits]))
  obtain ⟨s2, hs2, vs2, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (UScalar.cast .U32 b2) (8#i32) U32.size (by decide) (by decide)
    (by simp [U32.size, U32.numBits]))
  refine ⟨s0 ||| s1 ||| s2 ||| UScalar.cast .U32 b3,
    by simp only [pmtu.sent_be32, h0, lift, bind_ok, hs0, ha1, h1, hs1, ha2, h2, hs2,
    ha3, h3], ?_⟩
  simp only [UScalar.val_or, vs0, vs1, vs2, cast8_32]
  have e24 : (24#i32).toNat = 24 := rfl
  have e16 : (16#i32).toNat = 16 := rfl
  have e8 : (8#i32).toNat = 8 := rfl
  rw [e24, e16, e8, small_shift _ _ (by omega) (by omega), small_shift _ _ (by omega) (by omega),
    small_shift _ _ (by omega) (by omega), bytes4_or _ _ _ _ (by omega) (by omega) (by omega),
    v0, v1, v2, v3]
  simp at va1 va2 va3
  rw [va1, va2, va3]

/-- Whether one of the addresses of the source route at `o` (as many as its
length octet counts) is `a`. -/
def routeHit (p : List UInt8) (a o : Nat) : Bool :=
  (List.range ((FictionetSpec.Ip.byteAt p (o + 1) - 3) / 4)).any
    (fun k => FictionetSpec.Ip.be32 p (o + 3 + 4 * k) == a)

/-- `routed_via`'s walk, as a function of the octets: whether a source route
the walk of `option_end` from `o` up to `L` meets has the address `a`. -/
def routedFrom (p : List UInt8) (L a o : Nat) : Bool :=
  if _lt : o < L then
    ((FictionetSpec.Ip.byteAt p o == 131 || FictionetSpec.Ip.byteAt p o == 137) &&
      routeHit p a o) || routedFrom p L a (endNat p L o)
  else false
termination_by L - o
decreasing_by have := endNat_gt p L o _lt; omega

/-- The address loop of `routed_via` from address `k`. -/
theorem routed_via_inner {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (p : engine.Sent B) (pin : SentIn bytes p)
    (address : U32) (at_ count : Usize) (small : at_.val + 3 + 4 * count.val + 3 < 2 ^ 32) :
    ∀ n (k : Usize) (found : Bool), count.val - k.val = n → k.val ≤ count.val →
      pmtu.routed_via_loop0_loop0 inst.coreconvertAsRefSelfSliceU8Inst p address at_ found
          count k =
        ok (found || ((List.range count.val).drop k.val).any
          (fun j => FictionetSpec.Ip.be32 (sentBytes bytes p) (at_.val + 3 + 4 * j) ==
            address.val))
  | n, k, found, hn, hk => by
    rw [pmtu.routed_via_loop0_loop0]
    by_cases lt : k < count
    · have lt' : k.val < count.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 3#usize)
        (by scalar_tac))
      obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := k)
        (by scalar_tac))
      obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := i1)
        (by simp at iv i1v; rw [iv, i1v]; scalar_tac))
      simp at iv i1v i2v
      obtain ⟨v, hv, vv⟩ := sent_be32_spec bytes laws p pin i2 (by rw [i2v, iv, i1v]; omega)
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := routed_via_inner laws p pin address at_ count small (n - 1) k1
        (found || decide (v = address)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hi, hi1, hi2, hv, hk1, bind_ok, rest]
      congr 1
      have dk : (List.range count.val).drop k.val =
          k.val :: (List.range count.val).drop k1.val := by
        rw [List.drop_eq_getElem_cons (by simpa using lt'), k1v]; simp
      rw [dk, List.any_cons]
      have e : decide (v = address) = (FictionetSpec.Ip.be32 (sentBytes bytes p)
          (at_.val + 3 + 4 * k.val) == address.val) := by
        have : FictionetSpec.Ip.be32 (sentBytes bytes p) (at_.val + 3 + 4 * k.val) = v.val := by
          rw [vv, IpSpec.Interface.be32_eq, i2v, iv, i1v]; ring_nf
        rw [this]
        by_cases h : v = address
        · simp [h]
        · have : v.val ≠ address.val := fun e => h (UScalar.eq_of_val_eq e)
          simp [h, this]
      rw [e, Bool.or_assoc]
    · have ge : count.val ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; omega
      simp only [lt, ↓reduceIte]
      simp [List.drop_eq_nil_of_le (by simpa using ge : (List.range count.val).length ≤ k.val)]
  termination_by n => n
  decreasing_by omega

/-- The option walk of `routed_via` from `at_`: `routedFrom` of the kept
octets. -/
theorem routed_via_walk {Draft : Type} {draft : Draft → List U8} {inst : buffer.Buffer B Draft}
    (laws : BufferLaws bytes inst draft) (p : engine.Sent B) (pin : SentIn bytes p)
    (address : U32) (ihl : Usize) (hihl : ihl.val ≤ 60) :
    ∀ n (at_ : Usize) (found : Bool), ihl.val - at_.val = n → at_.val ≤ 316 →
      pmtu.routed_via_loop0 inst.coreconvertAsRefSelfSliceU8Inst p address ihl at_ found =
        ok (found || routedFrom (sentBytes bytes p) ihl.val address.val at_.val)
  | n, at_, found, hn, hat => by
    rw [pmtu.routed_via_loop0]
    by_cases lt : at_ < ihl
    · have lt' : at_.val < ihl.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨kind, hkind, kv⟩ := sent_at_spec bytes laws p pin at_
      have kb := kind.hBounds
      simp at kb
      rw [routedFrom]; simp only [lt', ↓reduceDIte]
      simp only [lt, ↓reduceIte, hkind, bind_ok]
      by_cases k0 : kind = 0#u8
      · have k0' : FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val = 0 := by
          rw [← kv, k0]; rfl
        have rest := routed_via_walk laws p pin address ihl hihl 0 ihl found (by simp)
          (by omega)
        simp only [k0, ↓reduceIte, rest]
        have e : endNat (sentBytes bytes p) ihl.val at_.val = ihl.val := by
          simp [endNat, k0']
        rw [e, routedFrom]; simp only [lt_irrefl, ↓reduceDIte]
        simp [k0']
      have k0' : FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val ≠ 0 := by
        intro h; apply k0; apply UScalar.eq_of_val_eq; rw [kv, h]; rfl
      by_cases k1 : kind = 1#u8
      · have k1' : FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val = 1 := by
          rw [← kv, k1]; rfl
        obtain ⟨a1, ha1, a1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
          (by scalar_tac))
        simp at a1v
        have rest := routed_via_walk laws p pin address ihl hihl (n - 1) a1 found (by omega)
          (by omega)
        simp only [k1, ↓reduceIte, ha1, bind_ok, rest]
        have e : endNat (sentBytes bytes p) ihl.val at_.val = at_.val + 1 := by
          simp [endNat, k1']
        rw [e, ← a1v]
        simp [k1']
      have k1' : FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val ≠ 1 := by
        intro h; apply k1; apply UScalar.eq_of_val_eq; rw [kv, h]; rfl
      obtain ⟨a1, ha1, a1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
        (by scalar_tac))
      simp at a1v
      obtain ⟨l8, hl8, l8v⟩ := sent_at_spec bytes laws p pin a1
      have lb := l8.hBounds
      simp at lb
      have lenv : (UScalar.cast .Usize l8).val = l8.val := by simp
      simp only [k0, k1, ↓reduceIte, ha1, bind_ok, hl8, lift]
      have lenSpec : FictionetSpec.Ip.byteAt (sentBytes bytes p) (at_.val + 1) = l8.val := by
        rw [l8v, a1v]
      -- where the walk goes next
      have next : ∀ found' : Bool,
          (if UScalar.cast .Usize l8 < 2#usize then
            pmtu.routed_via_loop0 inst.coreconvertAsRefSelfSliceU8Inst p address ihl ihl found'
          else do
            let ihl1 ← at_ + UScalar.cast .Usize l8
            pmtu.routed_via_loop0 inst.coreconvertAsRefSelfSliceU8Inst p address ihl ihl1
              found') =
            ok (found' || routedFrom (sentBytes bytes p) ihl.val address.val
              (endNat (sentBytes bytes p) ihl.val at_.val)) := by
        intro found'
        by_cases short : UScalar.cast .Usize l8 < 2#usize
        · have short' : l8.val < 2 := by
            have := (UScalar.lt_equiv _ _).mp short; simp at this; omega
          have e : endNat (sentBytes bytes p) ihl.val at_.val = ihl.val := by
            simp [endNat, k0', k1', lenSpec, short']
          rw [e]
          simp only [short, ↓reduceIte]
          exact routed_via_walk laws p pin address ihl hihl 0 ihl found' (by simp) (by omega)
        · have long' : 2 ≤ l8.val := by
            have := (UScalar.lt_equiv _ _).not.mp short; simp at this; omega
          obtain ⟨j, hj, jv⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := UScalar.cast .Usize l8)
            (by scalar_tac))
          simp at jv
          have e : endNat (sentBytes bytes p) ihl.val at_.val = j.val := by
            have : ¬ l8.val < 2 := by omega
            simp [endNat, k0', k1', lenSpec, this, jv]
          rw [e]
          simp only [short, ↓reduceIte, hj, bind_ok]
          exact routed_via_walk laws p pin address ihl hihl (ihl.val - j.val) j found' rfl
            (by omega)
      by_cases route : (kind = 131#u8 || kind = 137#u8) = true
      · have isRoute : (FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val == 131 ||
            FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val == 137) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at route
          rcases route with r | r <;> simp [← kv, r]
        obtain ⟨cnt, hcnt, cntv⟩ : ∃ c : Usize,
            (if UScalar.cast .Usize l8 ≥ 3#usize then do
                let i2 ← UScalar.cast .Usize l8 - 3#usize
                i2 / 4#usize
              else ok 0#usize) = ok c ∧ c.val = (l8.val - 3) / 4 := by
          by_cases three : UScalar.cast .Usize l8 ≥ 3#usize
          · have three' : 3 ≤ l8.val := by
              have := (UScalar.le_equiv _ _).mp three; simp at this; omega
            obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := UScalar.cast .Usize l8)
              (y := 3#usize) (by simp; omega))
            obtain ⟨q4, hq4, q4v⟩ := ok_of_spec (Usize.div_spec (x := d) (y := 4#usize)
              (by simp))
            refine ⟨q4, by simp [three, hd, hq4], ?_⟩
            simp at dv q4v
            rw [q4v, dv.1]
          · have three' : l8.val < 3 := by
              have := (UScalar.le_equiv _ _).not.mp three; simp at this; omega
            exact ⟨0#usize, by simp [three], by simp; omega⟩
        have inner := routed_via_inner bytes laws p pin address at_ cnt (by rw [cntv]; omega)
          (cnt.val) 0#usize found (by simp) (by simp)
        simp only [route, ↓reduceIte, hcnt, bind_ok, inner, next]
        congr 1
        simp only [isRoute, Bool.true_and, routeHit, lenSpec, ← cntv]
        simp [Bool.or_assoc]
      · have notRoute : (FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val == 131 ||
            FictionetSpec.Ip.byteAt (sentBytes bytes p) at_.val == 137) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at route
          have a : kind.val ≠ 131 := fun e => route.1 (UScalar.eq_of_val_eq e)
          have b : kind.val ≠ 137 := fun e => route.2 (UScalar.eq_of_val_eq e)
          simp [← kv, a, b]
        simp only [route, Bool.false_eq_true, ↓reduceIte, next, notRoute, Bool.false_and,
          Bool.false_or]
    · have ge : ihl.val ≤ at_.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; omega
      simp only [lt, ↓reduceIte]
      rw [routedFrom]; simp only [show ¬ at_.val < ihl.val by omega, ↓reduceDIte]
      simp
  termination_by n => n
  decreasing_by all_goals omega

end Sent

/-- Four octets at `off` are the address `a` exactly when, read most
significant first, they are `a`. -/
theorem slice_natBytes_iff (b : List UInt8) (off a : Nat) (h : off + 4 ≤ b.length)
    (ha : a < 2 ^ 32) :
    FictionetSpec.Ip.slice b off 4 = FictionetSpec.Ip.natBytes 4 a ↔
      FictionetSpec.Ip.be32 b off = a := by
  obtain ⟨x0, x1, x2, x3, rest, hd⟩ :
      ∃ x0 x1 x2 x3 rest, b.drop off = x0 :: x1 :: x2 :: x3 :: rest := by
    match hb : b.drop off with
    | x0 :: x1 :: x2 :: x3 :: rest => exact ⟨_, _, _, _, _, rfl⟩
    | [] => have := congrArg List.length hb; simp at this; omega
    | [_] => have := congrArg List.length hb; simp at this; omega
    | [_, _] => have := congrArg List.length hb; simp at this; omega
    | [_, _, _] => have := congrArg List.length hb; simp at this; omega
  have hs : FictionetSpec.Ip.slice b off 4 = [x0, x1, x2, x3] := by
    simp [FictionetSpec.Ip.slice, hd]
  have at_ : ∀ k, FictionetSpec.Ip.byteAt b (off + k) =
      FictionetSpec.Ip.byteAt (b.drop off) k := by
    intro k; simp [FictionetSpec.Ip.byteAt, List.getElem?_drop]
  have hb : FictionetSpec.Ip.be32 b off =
      x0.toNat * 16777216 + x1.toNat * 65536 + x2.toNat * 256 + x3.toNat := by
    have e0 := at_ 0
    have e1 := at_ 1
    have e2 := at_ 2
    have e3 := at_ 3
    rw [hd] at e0 e1 e2 e3
    simp only [Nat.add_zero] at e0
    rw [IpSpec.Interface.be32_eq, e0, e1, e2, e3]
    simp [FictionetSpec.Ip.byteAt]; ring
  rw [hs, bytes_natBytes _ _ _ _ a ha, hb]

end IpRust

namespace IpRust

/-- The two walks agree on a header whose walk frames: from the option at
offset `20 + i`, `routedFrom` finds the address `a` exactly when a source
route `optionList` lists in what is left of the options has `a` among its
route addresses (`quoteMatches`' clause), with any fuel at least that length. -/
theorem routedFrom_optionList (P : List UInt8) (L a : Nat) (ha : a < 2 ^ 32) (hL20 : 20 ≤ L)
    (hLP : L ≤ P.length) :
    ∀ n i f, L - (20 + i) = n → (((P.take L).drop 20).drop i).length ≤ f →
      framedFrom P L (20 + i) →
      routedFrom P L a (20 + i) =
        ((IpSpec.optionList f (((P.take L).drop 20).drop i)).filter IpSpec.sourceRoute).any
          (fun o => (IpSpec.routeAddresses o).contains (FictionetSpec.Ip.natBytes 4 a)) := by
  have alen : ((P.take L).drop 20).length = L - 20 := by simp; omega
  have asked : ∀ j < ((P.take L).drop 20).length,
      FictionetSpec.Ip.byteAt P (20 + j) = FictionetSpec.Ip.byteAt ((P.take L).drop 20) j := by
    intro j hj
    rw [alen] at hj
    simp [FictionetSpec.Ip.byteAt, List.getElem?_drop,
      show 20 + j < L by omega]
  generalize (P.take L).drop 20 = A at alen asked ⊢
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i f hn fuel framed
  rw [routedFrom]
  rw [framedFrom] at framed
  by_cases lt : 20 + i < L
  · simp only [lt, ↓reduceDIte] at framed ⊢
    obtain ⟨f0, framed⟩ := framed
    have inA : i < A.length := by omega
    obtain ⟨x, hxa⟩ : ∃ x, A[i] = x := ⟨_, rfl⟩
    have hd : A.drop i = x :: A.drop (i + 1) := by
      rw [← hxa]; exact List.drop_eq_getElem_cons inA
    have hx : FictionetSpec.Ip.byteAt P (20 + i) = x.toNat := by
      rw [asked i inA]
      simp [FictionetSpec.Ip.byteAt, List.getElem?_eq_getElem inA, hxa]
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by rw [hd] at fuel; simp at fuel; omega⟩
    have fuel' : (A.drop (i + 1)).length ≤ f' := by
      rw [hd] at fuel; simpa using fuel
    rw [hd]
    simp only [IpSpec.optionList]
    by_cases x0 : x.toNat = 0
    · have e : endNat P L (20 + i) = L := by simp [endNat, hx, x0]
      rw [e, routedFrom]
      simp [hx, x0]
    by_cases x1 : x.toNat = 1
    · have e : endNat P L (20 + i) = 20 + (i + 1) := by simp [endNat, hx, x1]; omega
      rw [e] at framed ⊢
      simp only [hx, x1, Nat.one_ne_zero, ↓reduceIte]
      rw [ih _ (by omega) (i + 1) f' rfl fuel' framed]
      simp
    · simp only [x0, x1, ↓reduceIte]
      simp only [faultNat, hx, x0, x1, or_self, ↓reduceIte] at f0
      have c1 : ¬ L ≤ 20 + i + 1 := by intro c; simp only [c, ↓reduceIte] at f0; omega
      have inA1 : i + 1 < A.length := by omega
      have len_at : FictionetSpec.Ip.byteAt P (20 + i + 1) =
          FictionetSpec.Ip.byteAt A (i + 1) := by
        rw [show 20 + i + 1 = 20 + (i + 1) by omega]; exact asked _ inA1
      rw [len_at] at f0
      have c2 : ¬ FictionetSpec.Ip.byteAt A (i + 1) < 2 := by
        intro c; simp only [c, c1, ↓reduceIte] at f0; omega
      have c3 : ¬ L - (20 + i) < FictionetSpec.Ip.byteAt A (i + 1) := by
        intro c; simp only [c, c1, c2, ↓reduceIte] at f0; omega
      cases hr : A.drop (i + 1) with
      | nil =>
        exfalso
        have : A.length ≤ i + 1 := List.drop_eq_nil_iff.mp hr
        omega
      | cons len data =>
        have g : A[i + 1]? = some len := by
          have := congrArg (fun l => l[0]?) hr
          simpa [List.getElem?_drop] using this
        have hlen : FictionetSpec.Ip.byteAt A (i + 1) = len.toNat := by
          simp [FictionetSpec.Ip.byteAt, g]
        rw [hlen] at c2 c3
        have e : endNat P L (20 + i) = 20 + (i + len.toNat) := by
          simp only [endNat, hx, x0, x1, ↓reduceIte, len_at, hlen]
          split_ifs; omega
        rw [e] at framed ⊢
        have d1 : ∀ m, data[m]? = A[i + 1 + 1 + m]? := by
          intro m
          have := congrArg (fun l => l[m + 1]?) hr
          simp only [List.getElem?_drop, List.getElem?_cons_succ] at this
          rw [← this]; congr 1; omega
        have hdata : data.drop (len.toNat - 2) = A.drop (i + len.toNat) := by
          apply List.ext_getElem?
          intro j
          rw [List.getElem?_drop, List.getElem?_drop, d1]
          congr 1; omega
        have dlen : len.toNat - 2 ≤ data.length := by
          have := congrArg List.length hr
          simp only [List.length_drop, List.length_cons] at this
          omega
        rw [hx]
        dsimp only
        rw [hdata]
        have rest := ih _ (by omega) (i + len.toNat) f'
          rfl (by have := fuel'; simp only [List.length_drop] at this ⊢; omega) framed
        rw [rest]
        -- the option itself
        set o : List UInt8 := x :: len :: data.take (len.toNat - 2) with ho
        have olen : o.length = len.toNat := by
          simp only [ho, List.length_cons, List.length_take]; omega
        have obyte : ∀ k, k < o.length →
            FictionetSpec.Ip.byteAt o k = FictionetSpec.Ip.byteAt P (20 + i + k) := by
          intro k hk
          rcases k with _ | _ | k
          · simp [ho, FictionetSpec.Ip.byteAt, ← hx]
          · have o1 : FictionetSpec.Ip.byteAt o 1 = len.toNat := by
              simp [ho, FictionetSpec.Ip.byteAt]
            show FictionetSpec.Ip.byteAt o 1 = FictionetSpec.Ip.byteAt P (20 + i + 1)
            rw [o1, len_at, hlen]
          · have hk' : k < len.toNat - 2 := by rw [olen] at hk; omega
            have e1 : FictionetSpec.Ip.byteAt o (k + 2) =
                FictionetSpec.Ip.byteAt data k := by
              simp [ho, FictionetSpec.Ip.byteAt, hk']
            rw [e1, show 20 + i + (k + 2) = 20 + (i + 1 + 1 + k) by omega,
              asked _ (by omega)]
            simp [FictionetSpec.Ip.byteAt, d1]
        have hit : routeHit P a (20 + i) =
            (IpSpec.routeAddresses o).contains (FictionetSpec.Ip.natBytes 4 a) := by
          unfold routeHit IpSpec.routeAddresses
          rw [olen, show FictionetSpec.Ip.byteAt P (20 + i + 1) = len.toNat by
            rw [len_at, hlen]]
          have key : ∀ j, j < (len.toNat - 3) / 4 →
              (FictionetSpec.Ip.slice o (3 + 4 * j) 4 = FictionetSpec.Ip.natBytes 4 a ↔
                FictionetSpec.Ip.be32 P (20 + i + 3 + 4 * j) = a) := by
            intro j hj
            rw [slice_natBytes_iff o (3 + 4 * j) a (by rw [olen]; omega) ha]
            rw [IpSpec.Interface.be32_eq, IpSpec.Interface.be32_eq,
              obyte _ (by rw [olen]; omega), obyte _ (by rw [olen]; omega),
              obyte _ (by rw [olen]; omega), obyte _ (by rw [olen]; omega)]
            have q0 : 20 + i + (3 + 4 * j) = 20 + i + 3 + 4 * j := by omega
            have q1 : 20 + i + (3 + 4 * j + 1) = 20 + i + 3 + 4 * j + 1 := by omega
            have q2 : 20 + i + (3 + 4 * j + 2) = 20 + i + 3 + 4 * j + 2 := by omega
            have q3 : 20 + i + (3 + 4 * j + 3) = 20 + i + 3 + 4 * j + 3 := by omega
            rw [q0, q1, q2, q3]
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range, beq_iff_eq, List.contains_iff_mem,
            List.mem_map]
          constructor
          · rintro ⟨j, hj, e⟩
            exact ⟨j, hj, (key j hj).mpr e⟩
          · rintro ⟨j, hj, e⟩
            exact ⟨j, hj, (key j hj).mp e⟩
        by_cases sr : IpSpec.sourceRoute o = true
        · simp only [List.filter_cons, sr, ↓reduceIte, List.any_cons, hit]
          have : (x.toNat == 131 || x.toNat == 137) = true := by
            simpa [IpSpec.sourceRoute, ho, FictionetSpec.Ip.byteAt] using sr
          simp [this]
        · simp only [List.filter_cons, sr, Bool.false_eq_true, ↓reduceIte]
          have : (x.toNat == 131 || x.toNat == 137) = false := by
            simpa [IpSpec.sourceRoute, ho, FictionetSpec.Ip.byteAt] using sr
          simp [this]
  · simp only [lt, ↓reduceDIte]
    have : A.length ≤ i := by omega
    simp [List.drop_eq_nil_of_le this, IpSpec.optionList]

section Quote

variable {B : Type} (bytes : B → List U8)

/-- The data comparison of `quote_matches4` from octet `k`: every quoted data
octet from `k` on equals the kept packet's at the same place. -/
theorem quote_matches4_loop0_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (q : Slice U8) (ihl sihl quoted : Usize)
    (inQ : ihl.val + quoted.val ≤ q.val.length) (small : sihl.val + quoted.val < 2 ^ 32) :
    ∀ n (k : Usize) (same : Bool), quoted.val - k.val = n → k.val ≤ quoted.val →
      pmtu.quote_matches4_loop0 inst.coreconvertAsRefSelfSliceU8Inst p.ipv6 p.head p.head_len
          p.body p.at q ihl sihl quoted k same =
        ok (same && (List.range' k.val (quoted.val - k.val)).all (fun j =>
          FictionetSpec.Ip.byteAt (octets q.val) (ihl.val + j) ==
            FictionetSpec.Ip.byteAt (sentBytes bytes p) (sihl.val + j)))
  | n, k, same, hn, hk => by
    rw [pmtu.quote_matches4_loop0]
    by_cases lt : k < quoted
    · have lt' : k.val < quoted.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (Usize.add_spec (x := ihl) (y := k) (by scalar_tac))
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec q i2 (by
        simp [Slice.length]; omega))
      obtain ⟨i4, hi4, i4v⟩ := ok_of_spec (Usize.add_spec (x := sihl) (y := k) (by scalar_tac))
      obtain ⟨y, hy, yv⟩ := sent_at_spec bytes laws p pin i4
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := quote_matches4_loop0_spec laws p pin q ihl sihl quoted inQ small (n - 1) k1
        (same && decide (x = y)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hi2, hx, hi4, bind_ok, hk1]
      have eta : (⟨p.ipv6, p.head, p.head_len, p.body, p.at⟩ : engine.Sent B) = p := rfl
      rw [eta, hy, bind_ok, rest]
      congr 1
      have r : List.range' k.val (quoted.val - k.val) =
          k.val :: List.range' k1.val (quoted.val - k1.val) := by
        rw [k1v, show quoted.val - k.val = (quoted.val - (k.val + 1)) + 1 by omega,
          List.range'_succ]
      rw [r, List.all_cons, ← Bool.and_assoc]
      congr 2
      have xval : x.val = FictionetSpec.Ip.byteAt (octets q.val) (ihl.val + k.val) := by
        rw [xv, ← i2v]; exact val_of_octets _ _ (by simp at *; omega)
      rw [← xval, ← i4v, ← yv]
      by_cases e : x = y
      · simp [e]
      · have : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e, this]
    · have ge : quoted.val ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; omega
      simp only [lt, ↓reduceIte]
      simp [show quoted.val - k.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

/-- `quote_matches4_loop0_spec` for the second copy of the loop, the one the
translation makes for a quote whose destination is the packet's own. -/
theorem quote_matches4_loop1_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (q : Slice U8) (ihl sihl quoted : Usize)
    (inQ : ihl.val + quoted.val ≤ q.val.length) (small : sihl.val + quoted.val < 2 ^ 32) :
    ∀ n (k : Usize) (same : Bool), quoted.val - k.val = n → k.val ≤ quoted.val →
      pmtu.quote_matches4_loop1 inst.coreconvertAsRefSelfSliceU8Inst p.ipv6 p.head p.head_len
          p.body p.at q ihl sihl quoted k same =
        ok (same && (List.range' k.val (quoted.val - k.val)).all (fun j =>
          FictionetSpec.Ip.byteAt (octets q.val) (ihl.val + j) ==
            FictionetSpec.Ip.byteAt (sentBytes bytes p) (sihl.val + j)))
  | n, k, same, hn, hk => by
    rw [pmtu.quote_matches4_loop1]
    by_cases lt : k < quoted
    · have lt' : k.val < quoted.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (Usize.add_spec (x := ihl) (y := k) (by scalar_tac))
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec q i2 (by
        simp [Slice.length]; omega))
      obtain ⟨i4, hi4, i4v⟩ := ok_of_spec (Usize.add_spec (x := sihl) (y := k) (by scalar_tac))
      obtain ⟨y, hy, yv⟩ := sent_at_spec bytes laws p pin i4
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := quote_matches4_loop1_spec laws p pin q ihl sihl quoted inQ small (n - 1) k1
        (same && decide (x = y)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hi2, hx, hi4, bind_ok, hk1]
      have eta : (⟨p.ipv6, p.head, p.head_len, p.body, p.at⟩ : engine.Sent B) = p := rfl
      rw [eta, hy, bind_ok, rest]
      congr 1
      have r : List.range' k.val (quoted.val - k.val) =
          k.val :: List.range' k1.val (quoted.val - k1.val) := by
        rw [k1v, show quoted.val - k.val = (quoted.val - (k.val + 1)) + 1 by omega,
          List.range'_succ]
      rw [r, List.all_cons, ← Bool.and_assoc]
      congr 2
      have xval : x.val = FictionetSpec.Ip.byteAt (octets q.val) (ihl.val + k.val) := by
        rw [xv, ← i2v]; exact val_of_octets _ _ (by simp at *; omega)
      rw [← xval, ← i4v, ← yv]
      by_cases e : x = y
      · simp [e]
      · have : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e, this]
    · have ge : quoted.val ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; omega
      simp only [lt, ↓reduceIte]
      simp [show quoted.val - k.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

theorem byteAt_lt256 (b : List UInt8) (i : Nat) : FictionetSpec.Ip.byteAt b i < 256 := by
  simp only [FictionetSpec.Ip.byteAt]
  cases b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem be32_lt (b : List UInt8) (off : Nat) : FictionetSpec.Ip.be32 b off < 2 ^ 32 := by
  rw [IpSpec.Interface.be32_eq]
  have := byteAt_lt256 b off; have := byteAt_lt256 b (off + 1)
  have := byteAt_lt256 b (off + 2); have := byteAt_lt256 b (off + 3)
  omega

/-- Four octets at `off` of two lists agree exactly when they read alike. -/
theorem slice_eq_iff_be32 (x y : List UInt8) (off : Nat) (hx : off + 4 ≤ x.length)
    (hy : off + 4 ≤ y.length) :
    FictionetSpec.Ip.slice x off 4 = FictionetSpec.Ip.slice y off 4 ↔
      FictionetSpec.Ip.be32 x off = FictionetSpec.Ip.be32 y off := by
  have sx := (slice_natBytes_iff x off _ hx (be32_lt x off)).mpr rfl
  rw [sx, eq_comm, slice_natBytes_iff y off _ hy (be32_lt x off), eq_comm]

/-- The octets a kept sent packet holds, as `sent_len` counts them. -/
theorem sent_len_spec {Draft : Type} {inst : buffer.Buffer B Draft}
    (p : engine.Sent B) (pin : SentIn bytes p)
    (short : (sentBytes bytes p).length < 2 ^ 32) :
    ∃ n, pmtu.sent_len inst.coreconvertAsRefSelfSliceU8Inst p = ok n ∧
      n.val = (sentBytes bytes p).length := by
  have head72 : p.head.val.length = 72 := by simp
  have tl : (octets (p.head.val.take p.head_len.val)).length = p.head_len.val := by
    rw [octets_length, List.length_take, head72]; have := pin.1; omega
  have total : (sentBytes bytes p).length = p.head_len.val + (held bytes p.body).length := by
    simp only [sentBytes, List.length_append, tl]
  obtain ⟨b, hb, bv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst p.body pin.2
  have hl : (UScalar.cast .Usize p.head_len).val = p.head_len.val := by simp
  have bl : (UScalar.cast .Usize b).val = b.val := by
    rw [UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
    have e := p.body.span.end.hBounds
    rw [bv, held_length bytes p.body pin.2]
    simp only [UScalarTy.numBits] at e ⊢
    omega
  obtain ⟨n, hn, nv⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize p.head_len)
    (y := UScalar.cast .Usize b) (by rw [hl, bl, bv]; scalar_tac))
  refine ⟨n, by simp [pmtu.sent_len, lift, hb, hn], ?_⟩
  rw [nv, hl, bl, bv, total]

/-- The data clause of `quoteMatches false`: the quoted data `Q.drop a`
equals the sent packet's data from `c` to `t` octets on as far as the quote
goes, exactly when the quote is no longer than what the packet holds there
and every quoted octet is the packet's. -/
theorem payload_clause (Q P : List UInt8) (a c t : Nat) (ha : a ≤ Q.length) :
    (Q.drop a == ((P.drop c).take t).take (Q.length - a)) =
      (decide (Q.length - a ≤ min (c + t) P.length - c) &&
        (List.range' 0 (Q.length - a)).all (fun j =>
          FictionetSpec.Ip.byteAt Q (a + j) == FictionetSpec.Ip.byteAt P (c + j))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Nat.zero_add]
  constructor
  · intro e
    have len := congrArg List.length e
    simp only [List.length_drop, List.length_take] at len
    refine ⟨by omega, fun j ⟨_, hj⟩ => ?_⟩
    have := congrArg (fun l => l[j]?) e
    simp only [List.getElem?_drop, List.getElem?_take, show j < Q.length - a by omega,
      ↓reduceIte] at this
    have hj2 : j < t := by omega
    simp only [hj2, ↓reduceIte] at this
    simp [FictionetSpec.Ip.byteAt, this]
  · rintro ⟨room, same⟩
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_drop, List.getElem?_take]
    by_cases hj : j < Q.length - a
    · have hj2 : j < t := by omega
      simp only [hj, hj2, ↓reduceIte]
      have s := same j ⟨by omega, by omega⟩
      have i1 : a + j < Q.length := by omega
      have i2 : c + j < P.length := by omega
      simp only [FictionetSpec.Ip.byteAt, List.getElem?_eq_getElem i1, List.getElem?_eq_getElem i2,
        Option.map_some, Option.getD_some] at s
      rw [List.getElem?_eq_getElem i1, List.getElem?_eq_getElem i2]
      congr 1
      exact UInt8.toNat_inj.mp s
    · simp only [hj, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)

/-- `routed_via` walks the kept packet's options from octet 20 to its IHL. -/
theorem routed_via_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (address : U32) :
    pmtu.routed_via inst.coreconvertAsRefSelfSliceU8Inst p address =
      ok (routedFrom (sentBytes bytes p) (FictionetSpec.Ip.v4Ihl (sentBytes bytes p) * 4)
        address.val 20) := by
  obtain ⟨b0, hb0, b0v⟩ := sent_at_spec bytes laws p pin 0#usize
  have c15 : (UScalar.cast .Usize (b0 &&& 15#u8)).val = b0.val % 16 := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨ihl, hihl, ihlv⟩ := ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have ihl' : ihl.val = FictionetSpec.Ip.v4Ihl (sentBytes bytes p) * 4 := by
    rw [ihlv, c15, b0v]; rfl
  unfold pmtu.routed_via
  simp only [hb0, lift, bind_ok, hihl]
  rw [routed_via_walk bytes laws p pin address ihl
    (by rw [ihl']; unfold FictionetSpec.Ip.v4Ihl; omega) _ 20#usize false rfl (by simp)]
  simp [ihl']

/-- RFC 1191 6.3 and RFC 8201 4 (`IpSpec.quoteMatches false`):
`quote_matches4` names a kept sent packet exactly as the spec does, for a
packet of at most `quoteRoom false` octets whose header walk frames. -/
theorem quote_matches4_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (quote : Slice U8) (life : Nat)
    (short : p.ipv6 = false → (sentBytes bytes p).length ≤ 548)
    (framed : p.ipv6 = false →
      20 ≤ FictionetSpec.Ip.v4Ihl (sentBytes bytes p) * 4 ∧
      FictionetSpec.Ip.v4Ihl (sentBytes bytes p) * 4 ≤ (sentBytes bytes p).length ∧
      framedFrom (sentBytes bytes p) (FictionetSpec.Ip.v4Ihl (sentBytes bytes p) * 4) 20) :
    pmtu.quote_matches4 inst.coreconvertAsRefSelfSliceU8Inst quote p =
      ok (IpSpec.quoteMatches false (octets quote.val) (sentRow bytes life p)) := by
  unfold pmtu.quote_matches4
  by_cases v6 : p.ipv6 = true
  · simp [v6, IpSpec.quoteMatches, sentRow]
  have v4 : p.ipv6 = false := by simpa using v6
  obtain ⟨ih20, ihLen, fr⟩ := framed v4
  have short := short v4
  simp only [v4, Bool.false_eq_true, ↓reduceIte]
  -- The quote, cut to the room the history keeps.
  obtain ⟨q, hq, qv⟩ : ∃ q, (if Slice.len quote > pmtu.QUOTE_ROOM4 then
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) quote
        { «end» := pmtu.QUOTE_ROOM4 }
    else ok quote) = ok q ∧ q.val = quote.val.take 548 := by
    have room : pmtu.QUOTE_ROOM4.val = 548 := by unfold pmtu.QUOTE_ROOM4; rfl
    by_cases big : Slice.len quote > pmtu.QUOTE_ROOM4
    · have big' : 548 < quote.val.length := by
        have := (UScalar.lt_equiv _ _).mp big; simpa [room] using this
      obtain ⟨r, hr, rv⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := pmtu.QUOTE_ROOM4 } quote (by simp [Slice.length, room]; omega))
      refine ⟨r, by simp [big, hr], ?_⟩
      rw [rv.1, room]; simp [List.slice]
    · have small : quote.val.length ≤ 548 := by
        have := (UScalar.lt_equiv _ _).not.mp big; simp [room] at this; omega
      exact ⟨quote, by simp [big], (List.take_of_length_le small).symm⟩
  simp only [hq, bind_ok]
  have Qv : octets q.val = (octets quote.val).take 548 := by
    rw [qv]; simp [octets, List.map_take]
  -- The spec, on the quote as cut.
  have spec : IpSpec.quoteMatches false (octets quote.val) (sentRow bytes life p) =
      (decide (20 ≤ (octets q.val).length) && decide (5 ≤ FictionetSpec.Ip.v4Ihl (octets q.val)) &&
        decide (FictionetSpec.Ip.v4Ihl (octets q.val) * 4 ≤ (octets q.val).length) &&
        (FictionetSpec.Ip.byteAt (octets q.val) 0 / 16 == 4) &&
        (IpSpec.source4 (octets q.val) == IpSpec.source4 (sentBytes bytes p)) &&
        (IpSpec.destination4 (octets q.val) == IpSpec.destination4 (sentBytes bytes p) ||
          ((IpSpec.options4 (sentBytes bytes p)).filter IpSpec.sourceRoute).any (fun o =>
            (IpSpec.routeAddresses o).contains (IpSpec.destination4 (octets q.val)))) &&
        (FictionetSpec.Ip.v4Protocol (octets q.val) ==
          FictionetSpec.Ip.v4Protocol (sentBytes bytes p)) &&
        (FictionetSpec.Ip.v4DF (sentBytes bytes p) ||
          FictionetSpec.Ip.v4Identification (octets q.val) ==
            FictionetSpec.Ip.v4Identification (sentBytes bytes p)) &&
        ((octets q.val).drop (FictionetSpec.Ip.v4Ihl (octets q.val) * 4) ==
          (IpSpec.payload4 (sentBytes bytes p)).take
            ((octets q.val).length - FictionetSpec.Ip.v4Ihl (octets q.val) * 4))) := by
    rw [Qv]
    simp only [IpSpec.quoteMatches, sentRow, v4, IpSpec.quoteRoom, Bool.false_eq_true,
      ↓reduceIte, beq_self_eq_true, Bool.true_and]
  rw [spec]
  -- The values the run reads.
  set Q := octets q.val with hQ
  set P := sentBytes bytes p with hP
  have qlen : (Slice.len q).val = Q.length := by simp [hQ, Slice.len, octets_length]
  obtain ⟨k0, hk0, k0v⟩ := byte_at_spec q 0#usize
  have k0v' : k0.val = FictionetSpec.Ip.byteAt Q 0 := by simpa using k0v
  have c15 : (UScalar.cast .Usize (k0 &&& 15#u8)).val = k0.val % 16 := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨ihl, hihl, ihlv⟩ := ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (k0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have ihl' : ihl.val = FictionetSpec.Ip.v4Ihl Q * 4 := by
    rw [ihlv, c15, k0v']; rfl
  obtain ⟨ver, hver, verv, -⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec k0 4#i32
    (by simp) (by simp))
  have ver' : ver.val = FictionetSpec.Ip.byteAt Q 0 / 16 := by
    rw [verv, Nat.shiftRight_eq_div_pow, k0v']; rfl
  simp only [hk0, lift, bind_ok, hihl, hver]
  -- the header checks
  have c1eq : (decide (Slice.len q < 20#usize) || decide (ihl < 20#usize) ||
      decide (ihl > Slice.len q)) = !(decide (20 ≤ Q.length ∧ 5 ≤ FictionetSpec.Ip.v4Ihl Q ∧
        FictionetSpec.Ip.v4Ihl Q * 4 ≤ Q.length)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      UScalar.lt_equiv, gt_iff_lt, qlen, ihl']
    simp only [UScalar.ofNatCore_val_eq]
    omega
  rw [c1eq]
  by_cases h1 : 20 ≤ Q.length ∧ 5 ≤ FictionetSpec.Ip.v4Ihl Q ∧
      FictionetSpec.Ip.v4Ihl Q * 4 ≤ Q.length
  swap
  · simp only [h1, decide_false, Bool.not_false, ↓reduceIte]
    have : (decide (20 ≤ Q.length) && decide (5 ≤ FictionetSpec.Ip.v4Ihl Q) &&
        decide (FictionetSpec.Ip.v4Ihl Q * 4 ≤ Q.length)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp [this]
  simp only [h1, decide_true]
  by_cases c2 : (ver != 4#u8) = true
  · simp only [c2, ↓reduceIte]
    have : FictionetSpec.Ip.byteAt Q 0 / 16 ≠ 4 := by
      intro e; simp only [bne_iff_ne, ne_eq] at c2
      exact c2 (UScalar.eq_of_val_eq (by rw [ver', e]; rfl))
    simp [this]
  have h2 : FictionetSpec.Ip.byteAt Q 0 / 16 = 4 := by
    simp only [bne_iff_ne, ne_eq, not_not] at c2
    rw [← ver', c2]; rfl
  simp only [c2, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true, Bool.true_and]
  -- Every other value the run reads.
  have P20 : 20 ≤ P.length := by omega
  have toBe32 : ∀ (l : List UInt8) (i : Nat), FictionetSpec.Ip.byteAt l i * 16777216 +
      FictionetSpec.Ip.byteAt l (i + 1) * 65536 + FictionetSpec.Ip.byteAt l (i + 2) * 256 +
      FictionetSpec.Ip.byteAt l (i + 3) = FictionetSpec.Ip.be32 l i := by
    intro l i; rw [IpSpec.Interface.be32_eq]; ring
  obtain ⟨i7, hi7, i7v⟩ := ok_of_spec (be32_val q 12#usize (by simp))
  obtain ⟨i8, hi8, i8v⟩ := sent_be32_spec bytes laws p pin 12#usize (by simp)
  obtain ⟨dst, hdst, dstv⟩ := ok_of_spec (be32_val q 16#usize (by simp))
  obtain ⟨i9, hi9, i9v⟩ := sent_be32_spec bytes laws p pin 16#usize (by simp)
  replace i7v : i7.val = FictionetSpec.Ip.be32 Q 12 := by rw [i7v, ← toBe32]; simp [hQ]
  replace i8v : i8.val = FictionetSpec.Ip.be32 P 12 := by rw [i8v, ← toBe32]; simp [hP]
  replace dstv : dst.val = FictionetSpec.Ip.be32 Q 16 := by rw [dstv, ← toBe32]; simp [hQ]
  replace i9v : i9.val = FictionetSpec.Ip.be32 P 16 := by rw [i9v, ← toBe32]; simp [hP]
  have eSrc : (IpSpec.source4 Q == IpSpec.source4 P) = decide (i7 = i8) := by
    have := slice_eq_iff_be32 Q P 12 (by omega) (by omega)
    by_cases e : i7 = i8
    · have : IpSpec.source4 Q = IpSpec.source4 P := this.mpr (by
        simpa [i7v, i8v] using congrArg UScalar.val e)
      simp [e, this]
    · have : IpSpec.source4 Q ≠ IpSpec.source4 P := fun h =>
        e (UScalar.eq_of_val_eq (by have := this.mp h; simpa [i7v, i8v] using this))
      simp [e, this]
  have eDst : (IpSpec.destination4 Q == IpSpec.destination4 P) = decide (dst = i9) := by
    have := slice_eq_iff_be32 Q P 16 (by omega) (by omega)
    by_cases e : dst = i9
    · have : IpSpec.destination4 Q = IpSpec.destination4 P := this.mpr (by
        simpa [dstv, i9v] using congrArg UScalar.val e)
      simp [e, this]
    · have : IpSpec.destination4 Q ≠ IpSpec.destination4 P := fun h =>
        e (UScalar.eq_of_val_eq (by have := this.mp h; simpa [dstv, i9v] using this))
      simp [e, this]
  have eR : ((IpSpec.options4 P).filter IpSpec.sourceRoute).any (fun o =>
      (IpSpec.routeAddresses o).contains (IpSpec.destination4 Q)) =
      routedFrom P (FictionetSpec.Ip.v4Ihl P * 4) dst.val 20 := by
    have da : IpSpec.destination4 Q = FictionetSpec.Ip.natBytes 4 dst.val :=
      slice_a4 Q 16 dst (by omega) (by omega) (by rw [dstv, ← toBe32])
    have := routedFrom_optionList P (FictionetSpec.Ip.v4Ihl P * 4) dst.val
      (by have := dst.hBounds; simpa using this) ih20 ihLen
      _ 0 (FictionetSpec.Ip.v4Ihl P * 4) rfl
      (by simp) (by simpa using fr)
    rw [this, da]
    simp [IpSpec.options4, IpSpec.header4]
  obtain ⟨b9q, hb9q, b9qv⟩ := byte_at_spec q 9#usize
  obtain ⟨b9p, hb9p, b9pv⟩ := sent_at_spec bytes laws p pin 9#usize
  replace b9qv : b9q.val = FictionetSpec.Ip.byteAt Q 9 := by simpa [hQ] using b9qv
  replace b9pv : b9p.val = FictionetSpec.Ip.byteAt P 9 := by simpa [hP] using b9pv
  have eProto : (FictionetSpec.Ip.v4Protocol Q == FictionetSpec.Ip.v4Protocol P) =
      decide (b9q = b9p) := by
    unfold FictionetSpec.Ip.v4Protocol
    rw [← b9qv, ← b9pv]
    by_cases e : b9q = b9p
    · simp [e]
    · have : b9q.val ≠ b9p.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [e, this]
  obtain ⟨b6, hb6, b6v⟩ := sent_at_spec bytes laws p pin 6#usize
  obtain ⟨b4q, hb4q, b4qv⟩ := byte_at_spec q 4#usize
  obtain ⟨b4p, hb4p, b4pv⟩ := sent_at_spec bytes laws p pin 4#usize
  obtain ⟨b5q, hb5q, b5qv⟩ := byte_at_spec q 5#usize
  obtain ⟨b5p, hb5p, b5pv⟩ := sent_at_spec bytes laws p pin 5#usize
  replace b6v : b6.val = FictionetSpec.Ip.byteAt P 6 := by simpa [hP] using b6v
  replace b4qv : b4q.val = FictionetSpec.Ip.byteAt Q 4 := by simpa [hQ] using b4qv
  replace b4pv : b4p.val = FictionetSpec.Ip.byteAt P 4 := by simpa [hP] using b4pv
  replace b5qv : b5q.val = FictionetSpec.Ip.byteAt Q 5 := by simpa [hQ] using b5qv
  replace b5pv : b5p.val = FictionetSpec.Ip.byteAt P 5 := by simpa [hP] using b5pv
  have bit : ∀ x : Nat, x < 256 → ((x &&& 64 ≠ 0) ↔ (x / 64) % 2 = 1) := by
    intro x _
    rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x / 2 ^ 6 % 2 = 1 <;> simp
  have eDF : (FictionetSpec.Ip.v4DF P || FictionetSpec.Ip.v4Identification Q ==
      FictionetSpec.Ip.v4Identification P) =
      !(decide ¬((b6 &&& 64#u8) != 0#u8) = true && (b4q != b4p || b5q != b5p)) := by
    have b6b := b6.hBounds; simp at b6b
    have df : FictionetSpec.Ip.v4DF P = ((b6 &&& 64#u8) != 0#u8) := by
      have hv : (b6 &&& 64#u8).val = b6.val &&& 64 := by rw [UScalar.val_and]; rfl
      unfold FictionetSpec.Ip.v4DF
      rw [← b6v]
      by_cases z : (b6 &&& 64#u8) = 0#u8
      · have : ¬ (b6.val / 64) % 2 = 1 := by
          rw [← (bit b6.val b6b)]; intro h; apply h; rw [← hv, z]; rfl
        simp [z, this]
      · have : (b6.val / 64) % 2 = 1 := by
          rw [← (bit b6.val b6b)]; intro h; apply z; apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
        simp [z, this]
    have id : (FictionetSpec.Ip.v4Identification Q == FictionetSpec.Ip.v4Identification P) =
        !(b4q != b4p || b5q != b5p) := by
      have l4 := byteAt_lt256 Q 4; have l5 := byteAt_lt256 Q 5
      have m4 := byteAt_lt256 P 4; have m5 := byteAt_lt256 P 5
      simp only [FictionetSpec.Ip.v4Identification, IpSpec.Interface.be16_eq, Nat.reduceAdd]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff, bne_eq_false_iff_eq]
      constructor
      · intro h
        exact ⟨UScalar.eq_of_val_eq (by rw [b4qv, b4pv]; omega),
          UScalar.eq_of_val_eq (by rw [b5qv, b5pv]; omega)⟩
      · rintro ⟨e4, e5⟩
        have v4' := congrArg UScalar.val e4; have v5' := congrArg UScalar.val e5
        rw [b4qv, b4pv] at v4'; rw [b5qv, b5pv] at v5'
        omega
    rw [df, id]
    cases ((b6 &&& 64#u8) != 0#u8) <;> simp
  -- The data.
  obtain ⟨s0, hs0, s0v⟩ := sent_at_spec bytes laws p pin 0#usize
  replace s0v : s0.val = FictionetSpec.Ip.byteAt P 0 := by simpa [hP] using s0v
  have s15 : (UScalar.cast .Usize (s0 &&& 15#u8)).val = s0.val % 16 := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨sihl, hsihl, sihlv⟩ := ok_of_spec (Usize.mul_spec
    (x := UScalar.cast .Usize (s0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have sihl' : sihl.val = FictionetSpec.Ip.v4Ihl P * 4 := by
    rw [sihlv, s15, s0v]; rfl
  obtain ⟨s2, hs2, s2v⟩ := sent_at_spec bytes laws p pin 2#usize
  obtain ⟨s3, hs3, s3v⟩ := sent_at_spec bytes laws p pin 3#usize
  replace s2v : s2.val = FictionetSpec.Ip.byteAt P 2 := by simpa [hP] using s2v
  replace s3v : s3.val = FictionetSpec.Ip.byteAt P 3 := by simpa [hP] using s3v
  have s2b := s2.hBounds; have s3b := s3.hBounds
  simp at s2b s3b
  have usz : 2 ^ 32 ≤ Usize.size := by
    simp only [Usize.size, Usize.numBits]
    rcases System.Platform.numBits_eq with e | e <;> simp [e]
  obtain ⟨sh, hsh, shv, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (UScalar.cast .Usize s2) (8#i32) Usize.size (by decide)
    (by simp; rcases System.Platform.numBits_eq with e | e <;> simp [e])
    (by simp [Usize.size]))
  have shv' : sh.val = s2.val * 256 := by
    rw [shv, show (8#i32).toNat = 8 from rfl, U8.cast_Usize_val_eq, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    omega
  have totalV : (sh ||| UScalar.cast .Usize s3).val = FictionetSpec.Ip.v4TotalLength P := by
    rw [UScalar.val_or, shv', U8.cast_Usize_val_eq,
      show s2.val * 256 = s2.val <<< 8 by rw [Nat.shiftLeft_eq],
      shift_or _ _ _ (by omega : s3.val < 2 ^ 8), FictionetSpec.Ip.v4TotalLength,
      IpSpec.Interface.be16_eq, s2v, s3v]
    norm_num
  obtain ⟨held, hheld, heldv⟩ := sent_len_spec bytes (inst := inst) p pin (by rw [← hP]; omega)
  obtain ⟨en, hen, env⟩ : ∃ en : Usize, (if (sh ||| UScalar.cast .Usize s3) < held then
      ok (sh ||| UScalar.cast .Usize s3) else ok held : Result Usize) = ok en ∧
      en.val = min (FictionetSpec.Ip.v4TotalLength P) P.length := by
    by_cases lt : (sh ||| UScalar.cast .Usize s3) < held
    · have := (UScalar.lt_equiv _ _).mp lt
      rw [totalV, heldv] at this
      exact ⟨sh ||| UScalar.cast .Usize s3, by simp [lt], by rw [totalV]; rw [← hP] at this; omega⟩
    · have := (UScalar.lt_equiv _ _).not.mp lt
      rw [totalV, heldv] at this
      exact ⟨held, by simp [lt], by rw [heldv, ← hP]; rw [← hP] at this; omega⟩
  obtain ⟨av, hav, avv⟩ : ∃ av : Usize, (if en > sihl then en - sihl else ok 0#usize) = ok av ∧
      av.val = min (FictionetSpec.Ip.v4TotalLength P) P.length -
        FictionetSpec.Ip.v4Ihl P * 4 := by
    by_cases gt : en > sihl
    · have g := (UScalar.lt_equiv _ _).mp gt
      obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := en) (y := sihl) (by omega))
      exact ⟨d, by simp [gt, hd], by rw [dv.1, env, sihl']⟩
    · have g := (UScalar.lt_equiv _ _).not.mp gt
      rw [env, sihl'] at g
      exact ⟨0#usize, by simp [gt], by simp; omega⟩
  obtain ⟨quoted, hquoted, quotedv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len q) (y := ihl)
    (by rw [qlen, ihl']; omega))
  have quoted' : quoted.val = Q.length - FictionetSpec.Ip.v4Ihl Q * 4 := by
    rw [quotedv.1, qlen, ihl']
  have qlen' : q.val.length = Q.length := by simp [hQ, octets_length]
  have qle : Q.length ≤ 548 := by rw [← qlen', qv]; simp
  have l0 := quote_matches4_loop0_spec bytes laws p pin q ihl sihl quoted
    (by rw [ihl', quoted', qlen']; omega) (by rw [sihl', quoted']; have := short; omega)
    _ 0#usize true rfl
    (by simp)
  have l1 := quote_matches4_loop1_spec bytes laws p pin q ihl sihl quoted
    (by rw [ihl', quoted', qlen']; omega) (by rw [sihl', quoted']; have := short; omega)
    _ 0#usize true rfl
    (by simp)
  rw [v4] at l0 l1
  have ePay : ((Q.drop (FictionetSpec.Ip.v4Ihl Q * 4)) ==
      (IpSpec.payload4 P).take (Q.length - FictionetSpec.Ip.v4Ihl Q * 4)) =
      (decide ¬(quoted > av) && (List.range' (0#usize).val (quoted.val - (0#usize).val)).all
        (fun j => FictionetSpec.Ip.byteAt (octets q.val) (ihl.val + j) ==
          FictionetSpec.Ip.byteAt (sentBytes bytes p) (sihl.val + j))) := by
    unfold IpSpec.payload4 FictionetSpec.Ip.slice
    rw [payload_clause Q P _ _ _ (by omega)]
    congr 1
    · apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, UScalar.lt_equiv, not_lt, quoted', avv]
      omega
    · simp [← hQ, ← hP, ihl', sihl', quoted']
  simp only [hi7, hi8, bind_ok, hdst, hi9, routed_via_spec bytes laws p pin, hb9q, hb9p, hb6,
    hb4q, hb4p, hb5q, hb5p, hs0, hsihl, hs2, hs3, hsh, hheld, hen, hav, hquoted, l0, l1,
    Bool.true_and]
  rw [eSrc, eDst, eR, eProto, eDF, ePay]
  simp only [decide_true, and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hP]
  generalize routedFrom P (FictionetSpec.Ip.v4Ihl P * 4) dst.val 20 = R
  generalize (decide ¬((b6 &&& 64#u8) != 0#u8) = true && (b4q != b4p || b5q != b5p)) = X
  cases R <;> cases X <;>
  by_cases a : i7 = i8 <;> by_cases b : dst = i9 <;> by_cases c : b9q = b9p <;>
  by_cases d : quoted > av <;> simp [a, b, c, d]

/-- The statement of `Kept.sentOptions4` as I0 approved it (ledger 03:03):
every kept IPv4 sent packet holds its header, and its option area frames
under the sender rules. -/
def SentOptions4 (m : IpSpec.Machine) : Prop :=
  ∀ p ∈ m.sent, p.ipv6 = false →
    20 ≤ FictionetSpec.Ip.v4Ihl p.bytes * 4 ∧ FictionetSpec.Ip.v4Ihl p.bytes * 4 ≤ p.bytes.length ∧
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError ((IpSpec.header4 p.bytes).drop 20) e true) ∧
    IpSpec.SecurityOk ((IpSpec.header4 p.bytes).drop 20)

/-- RFC 1191 6.3 (`receivedPmtu`'s `s.sent.find? (quoteMatches false q)`):
`sent_named4` finds the oldest kept packet the quote names, at a row below
`H`, or `H` when the spec finds none. -/
theorem sent_named4_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (q : Slice U8)
    (sentLength : ∀ p ∈ m.sent, p.bytes.length ≤ IpSpec.quoteRoom p.ipv6)
    (sentOptions : SentOptions4 m) :
    ∃ named, pmtu.Ip.sent_named4 inst s q = ok named ∧
      ((∃ p, named < H ∧ fictionet_core.deque.Deque.get s.sent named = ok (some p) ∧
          SentIn bytes p ∧ m.sent.find? (IpSpec.quoteMatches false (octets q.val)) =
            some (sentRow bytes (2 * (conf s.config Q S F H).mdl) p)) ∨
        (named = H ∧ m.sent.find? (IpSpec.quoteMatches false (octets q.val)) = none)) := by
  obtain ⟨xs, h, hm, -, sin, -⟩ := rel.sent
  have qm : ∀ p ∈ xs, pmtu.quote_matches4 inst.coreconvertAsRefSelfSliceU8Inst q p =
      ok (IpSpec.quoteMatches false (octets q.val)
        (sentRow bytes (2 * (conf s.config Q S F H).mdl) p)) := by
    intro p hp
    have mem : sentRow bytes (2 * (conf s.config Q S F H).mdl) p ∈ m.sent := by
      rw [hm]; exact List.mem_map_of_mem hp
    refine quote_matches4_spec bytes laws p (sin p hp) q _ (fun v4 => ?_) (fun v4 => ?_)
    · have := sentLength _ mem
      simpa [sentRow, v4, IpSpec.quoteRoom] using this
    · obtain ⟨a, b, c, d⟩ := sentOptions _ mem (by simpa [sentRow] using v4)
      simp only [sentRow] at a b c d
      refine ⟨a, b, (walk_top _ _ b).2 ⟨?_, ?_⟩⟩
      · simpa [area, IpSpec.header4] using c
      · simpa [area, IpSpec.header4] using d
  obtain ⟨named, run, out⟩ := sent_named4_loop_spec inst s h q _ qm _ 0#usize rfl (by simp)
  refine ⟨named, by simp [pmtu.Ip.sent_named4, run], ?_⟩
  rcases out with ⟨-, lt, hit, before⟩ | ⟨eq, none⟩
  · refine .inl ⟨xs[named.val], (UScalar.lt_equiv _ _).mpr (by have := h.2.1; omega), ?_,
      sin _ (List.getElem_mem lt), ?_⟩
    · rw [DequeProofs.get_spec s.sent xs h named, List.getElem?_eq_getElem lt]
    · rw [hm, List.find?_eq_some_iff_getElem]
      refine ⟨hit, named.val, by simpa using lt, by simp, fun j hj => ?_⟩
      simpa using before j (by omega) (by simp)
  · refine .inr ⟨eq, ?_⟩
    rw [hm, List.find?_eq_none]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simpa using none k hk (by simp)
end Quote

/-! ## Fragmentation Needed: the spec's drain -/

/-- A received Destination Unreachable control, the only ICMP work left,
drains through `IcmpAction.error4` alone: the machine `reportReceived` gives. -/
theorem drain_dest4 {cfg : IpSpec.Config} {m after : IpSpec.Machine} {c : IpSpec.Control}
    (errors : m.errors = []) (family : c.ipv6 = false)
    (k3 : FictionetSpec.Ip.byteAt c.bytes 0 = 3) :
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
      have effectEq : effect = IpSpec.reportReceived cfg { m with controls := [c] } c := by
        cases action <;> simp_all [IpSpec.icmp4Message]
      subst effectEq
      exact drain_idle idle.1 idle.2 tail
  · rintro rfl
    exact .control _ _ c [] _ rfl (.error4 family (.inl k3)) (.done _ idle.1 idle.2)

/-- RFC 1191 3: a Fragmentation Needed whose quote names no kept packet
changes no estimate; the transport error (if any) goes up. -/
theorem tooBig4_apply_unnamed {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = false)
    (none : m.sent.find? (IpSpec.quoteMatches false (IpSpec.errorQuote c)) = none)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } =
      { m with received := m.received ++ errorOutput4 c } := by
  have pm : IpSpec.receivedPmtu cfg { m with controls := [c] } c = m.pathMtu :=
    receivedPmtu_unnamed4 family none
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

/-- The lowered estimate is noticed exactly when it is below the one the
table held for its path (or the first-hop MTU of a new path); no other row
changes, so no other notice goes up. -/
theorem notices_putPath {cfg : IpSpec.Config} {m : IpSpec.Machine} (src dst : List UInt8)
    (tos : Nat) (b : List UInt8)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (m.putPath (lowered4 cfg m src dst tos b)).filter (fun e => decide (e.mtu <
        (m.knownMtu e.ipv6 e.source e.destination e.tos).getD
          (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4))) =
      if (lowered4 cfg m src dst tos b).mtu < (m.pathEntry false src dst tos cfg.mtu4).mtu then
        [lowered4 cfg m src dst tos b] else [] := by
  have key := pathEntry_key m false src dst tos cfg.mtu4
  simp only [Prod.mk.injEq] at key
  obtain ⟨k1, k2, k3, k4⟩ := key
  have lk : (lowered4 cfg m src dst tos b).ipv6 = false ∧
      (lowered4 cfg m src dst tos b).source = src ∧
      (lowered4 cfg m src dst tos b).destination = dst ∧
      (lowered4 cfg m src dst tos b).tos = tos := by
    simp only [lowered4]; exact ⟨k1, k2, k3, by rw [k4]; rfl⟩
  unfold IpSpec.Machine.putPath
  rw [List.filter_append]
  have others : (m.pathMtu.filter (fun p => !p.on (lowered4 cfg m src dst tos b).ipv6
      (lowered4 cfg m src dst tos b).source (lowered4 cfg m src dst tos b).destination
      (lowered4 cfg m src dst tos b).tos)).filter (fun e => decide (e.mtu <
        (m.knownMtu e.ipv6 e.source e.destination e.tos).getD
          (if e.ipv6 = true then cfg.mtu6 else cfg.mtu4))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    rw [knownMtu_self one normal (List.mem_filter.mp he).1]
    simp
  rw [others, List.nil_append]
  have entry : (m.pathEntry false src dst tos cfg.mtu4).mtu =
      ((m.knownMtu false src dst tos).getD cfg.mtu4) := by
    unfold IpSpec.Machine.pathEntry IpSpec.Machine.knownMtu
    cases m.pathMtu.find? (·.on false src dst tos) <;> rfl
  simp only [List.filter_cons, List.filter_nil, lk.1, lk.2.1, lk.2.2.1, lk.2.2.2, ← entry,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h : (lowered4 cfg m src dst tos b).mtu < (m.knownMtu false src dst tos).getD cfg.mtu4
  · simp
  · simp

/-- RFC 1191 3, 5, 6.2 to 6.4: a Fragmentation Needed with discovery on whose
quote names the kept packet `pb` leaves `loweredState4` for `pb`'s path. -/
theorem tooBig4_apply_named {cfg : IpSpec.Config} {m : IpSpec.Machine} {c : IpSpec.Control}
    (controls : m.controls = []) (family : c.ipv6 = false)
    (k3 : FictionetSpec.Ip.byteAt c.bytes 0 = 3) (k4 : FictionetSpec.Ip.byteAt c.bytes 1 = 4)
    (on : cfg.discover4 = true) {pb : IpSpec.SentPacket}
    (named : m.sent.find? (IpSpec.quoteMatches false (IpSpec.errorQuote c)) = some pb)
    (one : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (normal : ∀ e ∈ m.pathMtu, IpSpec.routeTos e.ipv6 e.tos = e.tos) :
    (IpSpec.reportReceived cfg { m with controls := [c] } c).apply
        { ({ m with controls := [c] } : IpSpec.Machine) with controls := [] } =
      loweredState4 cfg m (IpSpec.source4 (IpSpec.errorQuote c)) (IpSpec.destination4 pb.bytes)
        (FictionetSpec.Ip.byteAt pb.bytes 1) c.bytes (errorOutput4 c) := by
  have pm : IpSpec.receivedPmtu cfg { m with controls := [c] } c =
      m.putPath (lowered4 cfg m (IpSpec.source4 (IpSpec.errorQuote c))
        (IpSpec.destination4 pb.bytes) (FictionetSpec.Ip.byteAt pb.bytes 1) c.bytes) := by
    rw [receivedPmtu_named4 (m := { m with controls := [c] }) family k3 k4 on named]
    rfl
  have nt := notices_putPath (cfg := cfg) (IpSpec.source4 (IpSpec.errorQuote c))
    (IpSpec.destination4 pb.bytes) (FictionetSpec.Ip.byteAt pb.bytes 1) c.bytes one normal
  unfold IpSpec.reportReceived IpSpec.IcmpEffect.apply loweredState4
  simp only [family, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pm]
  have kn : ∀ v s d t, ({ m with controls := [c] } : IpSpec.Machine).knownMtu v s d t =
      m.knownMtu v s d t := fun _ _ _ _ => rfl
  simp only [kn, nt]
  have key := pathEntry_key m false (IpSpec.source4 (IpSpec.errorQuote c))
    (IpSpec.destination4 pb.bytes) (FictionetSpec.Ip.byteAt pb.bytes 1) cfg.mtu4
  simp only [Prod.mk.injEq] at key
  cases m
  simp only at controls
  subst controls
  simp only [Option.getD_some, Option.getD_none, errorOutput4]
  split <;> simp [lowered4, key, IpSpec.routeTos] <;> split <;> simp_all

/-- Two states that differ only in outputs of the same sizes fit alike. -/
theorem fits_received_iff {cfg : IpSpec.Config} (m : IpSpec.Machine) (P : List IpSpec.PathMtu)
    (R R' : List IpSpec.Output)
    (same : R.map IpSpec.Output.storage = R'.map IpSpec.Output.storage) :
    ({ m with pathMtu := P, received := m.received ++ R } : IpSpec.Machine).Fits cfg ↔
      ({ m with pathMtu := P, received := m.received ++ R' } : IpSpec.Machine).Fits cfg := by
  have len : R.length = R'.length := by
    have := congrArg List.length same; simpa using this
  have st : (R.map (fun x => 1 + x.storage)).sum = (R'.map (fun x => 1 + x.storage)).sum := by
    have h := congrArg (List.map (fun n => 1 + n)) same
    simp only [List.map_map, Function.comp_def] at h
    rw [h]
  unfold IpSpec.Machine.Fits IpSpec.Machine.storage
  simp only [IpSpec.storageList, Admission.charge, List.map_append, List.sum_append,
    List.length_append, len, st]

/-- `errorOutput4` reads the control only through its storage and octets:
two controls of one storage and one octet string hand up outputs of the
same sizes. -/
theorem errorOutput4_storage {c c' : IpSpec.Control} (b : c.bytes = c'.bytes)
    (st : c.storage = c'.storage) :
    (errorOutput4 c).map IpSpec.Output.storage = (errorOutput4 c').map IpSpec.Output.storage := by
  unfold errorOutput4 IpSpec.errorQuote
  rw [b]
  split <;> simp [IpSpec.Output.storage, st]

section TooBig

variable {B : Type} (bytes : B → List U8)

/-- RFC 1191 3, 5 and 6.2 to 6.4, `IcmpAction.error4` with `reportReceived`
and `receivedPmtu`: a valid Destination Unreachable, Fragmentation Needed and
DF Set (type 3, code 4) with IPv4 discovery on, dispatched with no held row.
When its quote names a kept sent packet, that packet's path estimate is
lowered (never raised), a lower estimate is noticed, and the transport error
goes up; otherwise only the transport error goes up. The engine takes it
exactly when the spec's drain of it fits, and is otherwise unchanged.
`sentOptions` is the statement of `Kept.sentOptions4` (I0, ledger 03:03),
taken until that field is on the lane tip. -/
theorem dispatch4_too_big4 {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 3 ∧
      FictionetSpec.Ip.byteAt (held bytes payload) 1 = 4 ∧
      (conf s.config Q S F H).discover4 = true)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m.now spec (held bytes header)) (held bytes payload) fragmented spec))
    (kept : IpSpec.Kept (conf s.config Q S F H) m) (sentOptions : SentOptions4 m) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        types.END = ok (r, s') ∧
      Dispatched bytes s m (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨k3, k4, disc⟩ := kind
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
  have k3' : k = 3#u8 := UScalar.eq_of_val_eq (kv.trans k3)
  have k4' : k1 = 4#u8 := UScalar.eq_of_val_eq (k1v.trans k4)
  subst k3' k4'
  have noecho : (3#u8 = 8#u8) = False := by decide
  have disc' : s.config.discover4 = true := disc
  have toTB : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
      types.END = pmtu.Ip.too_big4 inst s c types.END := by
    unfold receive.Ip.dispatch4
    simp only [hspec, hh', bind_ok, pe, show (1#u8 = 50#u8) = False by decide,
      show (1#u8 = 51#u8) = False by decide, decide_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, broadcast_to4_spec s.config Q S F H dst,
      multicast4_spec, hsl, hk, noecho, Bool.and_false, hhdr, httl, checked, accepted]
    unfold receive.Ip.icmp4
    simp only [hsl, hk, bind_ok, hk1, disc', decide_true, Bool.and_self, ↓reduceIte]
    rfl
  have cin : ControlIn bytes c := ⟨hin', inp.payloadIn⟩
  have long8 : 8 ≤ (held bytes payload).length := by
    have := (valid (optAddr spec)).2.1
    rw [← c4b]
    exact this
  obtain ⟨o, hte, oSpec⟩ := transport_error_of4_spec bytes laws s c cin rfl long8
  -- what goes up besides an estimate: the transport error, as the spec has it
  have eo : o.toList.map (output bytes) = errorOutput4 c4 := by
    unfold errorOutput4
    rw [IpSpec.errorQuote, c4b]
    cases hq : IpSpec.quotedProtocol4 ((held bytes payload).drop 8) with
    | none =>
      have hn : o = none := by have := oSpec; simp only [c, hq] at this; exact this
      simp [hn]
    | some found =>
      obtain ⟨pp, pos⟩ := found
      have he : ∃ e, o = some (.TransportError e) ∧
          output bytes (.TransportError e) =
            .transportError ⟨control bytes c, pp, ((held bytes payload).drop 8).take pos,
              ((held bytes payload).drop 8).drop pos,
              .v4 (IpSpec.icmp4Message (held bytes payload))⟩ := by
        have := oSpec; simp only [c, hq] at this
        obtain ⟨e, h1, -, h3⟩ := this
        exact ⟨e, h1, h3⟩
      obtain ⟨e, rfl, eout⟩ := he
      simp [eout, view]
  have oIn : ∀ x, o = some x → OutputIn bytes x := by
    intro x hx
    cases hq : IpSpec.quotedProtocol4 ((held bytes payload).drop 8) with
    | none =>
      have := oSpec; simp only [c, hq] at this; rw [this] at hx; cases hx
    | some found =>
      obtain ⟨pp, pos⟩ := found
      have := oSpec; simp only [c, hq] at this
      obtain ⟨e, h1, h2, -⟩ := this
      rw [h1] at hx; cases hx; exact h2
  have oFresh : ∀ x, o = some x → HandleFresh bytes s x := by
    intro x hx
    cases hq : IpSpec.quotedProtocol4 ((held bytes payload).drop 8) with
    | none =>
      have := oSpec; simp only [c, hq] at this; rw [this] at hx; cases hx
    | some found =>
      obtain ⟨pp, pos⟩ := found
      have := oSpec; simp only [c, hq] at this
      obtain ⟨e, h1, -, -⟩ := this
      rw [h1] at hx; cases hx; trivial
  have oSmall : ∀ x, o = some x → (output bytes x).storage < 2 ^ 60 := by
    intro x hx
    have db := (delivery_bound4 bytes inp spec v4 rep hin' hl').2
    have cb : (control bytes c).storage ≤
        (delivery bytes (built4 src dst proto spec rep h' payload invoking)).storage := by
      simp only [control_storage_eq, delivery_storage_eq, c, built4]
      omega
    have mb : (message false (held bytes payload)).storage ≤ (held bytes payload).length := by
      rw [message_storage]
      split_ifs <;> omega
    have small := inp.small
    have one : (o.toList.map (output bytes)).map IpSpec.Output.storage =
        [(output bytes x).storage] := by simp [hx]
    rw [eo] at one
    unfold errorOutput4 at one
    split at one
    · simp at one
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at one
      rw [← one]
      rw [view] at cb
      show c4.storage + ((IpSpec.errorQuote c4).take _).length +
        ((IpSpec.errorQuote c4).drop _).length + (message false (held bytes payload)).storage <
          2 ^ 60
      simp only [IpSpec.errorQuote, c4b, List.length_take, List.length_drop]
      omega
  -- the quote and the packet it names
  obtain ⟨q, hq, qv⟩ := quote_after8 sl
  have qo : octets q.val = IpSpec.errorQuote c4 := by
    rw [qv, IpSpec.errorQuote, c4b, ← slv]; simp [octets, List.map_drop]
  obtain ⟨named, hnamed, which⟩ := sent_named4_spec bytes laws s m rel q kept.sentLength
    sentOptions
  rw [qo] at which
  have dr := fun after => drain_dest4 (cfg := conf s.config Q S F H) (m := m) (after := after)
    (c := c4) rel.errors rfl (by rw [c4b]; exact k3)
  have mine : IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header) (held bytes payload)
      fragmented rep (held bytes invoking) m { m with controls := [c4] } := by
    simpa [rel.controls] using IpSpec.Dispatch4.icmp (cfg := conf s.config Q S F H)
      (h := held bytes header) (payload := held bytes payload) (fragmented := fragmented)
      (reportable := rep) (invoking := held bytes invoking) m (optAddr spec)
      (by rw [inp.protocol]; exact icmp) specific (valid (optAddr spec))
  -- every dispatch of this datagram ends where ours does, up to sizes
  have others : ∀ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header)
      (held bytes payload) fragmented rep (held bytes invoking) m mid →
      IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
      ∃ c' : IpSpec.Control, c'.ipv6 = false ∧ c'.bytes = held bytes payload ∧
        c'.storage = c4.storage ∧
        after = (IpSpec.reportReceived (conf s.config Q S F H) { m with controls := [c'] } c').apply
          { ({ m with controls := [c'] } : IpSpec.Machine) with controls := [] } := by
    intro mid after step drain
    have protocol : FictionetSpec.Ip.v4Protocol (held bytes header) = 1 := by
      rw [inp.protocol]; exact icmp
    cases step with
    | ipsec _ security => omega
    | upper _ protocol' => omega
    | unknown protocol' => omega
    | echoBroadcast _ echo => rw [k3] at echo; simp at echo
    | icmpBad spec' _ _ bad => exact absurd (valid spec') bad
    | icmp spec' _ specific' _ =>
      set c4' := IpSpec.control4 (IpSpec.stampHeader4 m.now spec' (held bytes header))
        (held bytes payload) fragmented spec' with hc4'
      have c4b' : c4'.bytes = held bytes payload := by rw [hc4']; rfl
      refine ⟨c4', rfl, c4b', ?_, ?_⟩
      · exact (control4_choice rel.valid inp.long inp.exact inp.clean specific specific').symm
      · exact (drain_dest4 (cfg := conf s.config Q S F H) (m := m) (c := c4')
          rel.errors rfl (by rw [c4b']; exact k3)).mp
          (by simpa [rel.controls] using drain)
  rcases which with ⟨p, below, hget, pin, hfind⟩ | ⟨heqH, hnone⟩
  · -- the quote names a kept packet
    have hit := List.find?_some hfind
    have pmem := List.mem_of_find?_eq_some hfind
    have pv4 : p.ipv6 = false := by
      unfold IpSpec.quoteMatches at hit
      simp only [sentRow, Bool.and_eq_true, beq_iff_eq] at hit
      exact hit.1
    obtain ⟨o20, oLen, -, -⟩ := sentOptions _ pmem (by simpa [sentRow] using pv4)
    simp only [sentRow] at o20 oLen
    have qlong : 20 ≤ (IpSpec.errorQuote c4).length := by
      unfold IpSpec.quoteMatches at hit
      simp only [IpSpec.quoteRoom, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq] at hit
      have := hit.2.1.1.1.1.1.1.1.1
      simp at this; omega
    obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (be32_val q 12#usize (by simp))
    obtain ⟨i2, hi2, i2v⟩ := sent_be32_spec bytes laws p pin 16#usize (by simp)
    obtain ⟨tos, htos, tosv⟩ := sent_at_spec bytes laws p pin 1#usize
    have a1 : a4 i1 = IpSpec.source4 (IpSpec.errorQuote c4) := by
      rw [← qo]
      exact (slice_a4 _ 12 i1 (by omega) (by rw [qo]; omega) (by simpa using i1v)).symm
    have a2 : a4 i2 = IpSpec.destination4 (sentBytes bytes p) := by
      have := o20; unfold FictionetSpec.Ip.v4Ihl at this
      exact (slice_a4 _ 16 i2 (by omega) (by omega) (by simpa using i2v)).symm
    have tv' : tos.val = FictionetSpec.Ip.byteAt (sentBytes bytes p) 1 := by simpa using tosv
    obtain ⟨r, s', run, cfg', hs, out⟩ := too_big4_named bytes laws s m rel c sl hsl
      (by simpa [c] using slv) q hq qv named hnamed below p hget i1 i2 tos hi1 hi2 htos o hte
      oIn oFresh oSmall
    have spec4 : loweredState4 (conf s.config Q S F H) m (a4 i1) (a4 i2) tos.val
        (held bytes c.bytes) (o.toList.map (output bytes)) =
        (IpSpec.reportReceived (conf s.config Q S F H) { m with controls := [c4] } c4).apply
          { ({ m with controls := [c4] } : IpSpec.Machine) with controls := [] } := by
      rw [tooBig4_apply_named rel.controls rfl (by rw [c4b]; exact k3) (by rw [c4b]; exact k4)
        disc hfind rel.onePath kept.pathNormal, a1, a2, tv', eo, c4b]
      rfl
    refine ⟨r, s', by rw [toTB]; exact run, cfg', hs, ?_⟩
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      rw [spec4] at out
      exact ⟨_, _, mine, (dr _).mpr rfl, out.1, out.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      obtain ⟨same, nofit⟩ := out
      rw [spec4] at nofit
      refine ⟨same, ⟨_, _, mine, (dr _).mpr rfl⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      obtain ⟨c', fam', b', st', rfl⟩ := others mid after step drain
      have q' : IpSpec.errorQuote c' = IpSpec.errorQuote c4 := by
        simp [IpSpec.errorQuote, b', c4b]
      rw [tooBig4_apply_named rel.controls fam' (by rw [b']; exact k3) (by rw [b']; exact k4)
        disc (by rw [q']; exact hfind) rel.onePath kept.pathNormal] at fit
      rw [tooBig4_apply_named rel.controls rfl (by rw [c4b]; exact k3) (by rw [c4b]; exact k4)
        disc hfind rel.onePath kept.pathNormal] at nofit
      apply nofit
      rw [q', b', ← c4b] at fit
      unfold loweredState4 at fit ⊢
      exact (fits_received_iff _ _ _ _ (by
        simp only [List.map_append, errorOutput4_storage (by rw [b', c4b]) st'])).mp fit
  · -- the quote names nothing kept: only the transport error
    have toTE : pmtu.Ip.too_big4 inst s c types.END = receive.Ip.transport_error inst s c false
        types.END := by
      unfold pmtu.Ip.too_big4
      have ge : named ≥ H := (UScalar.le_equiv _ _).mpr (by rw [heqH])
      have hslc : types.Held.bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes = ok sl := hsl
      simp only [hslc, bind_ok, hq, hnamed, ge, ↓reduceIte]
    have st0 : (IpSpec.reportReceived (conf s.config Q S F H) { m with controls := [c4] } c4).apply
        { ({ m with controls := [c4] } : IpSpec.Machine) with controls := [] } =
        { m with received := m.received ++ errorOutput4 c4 } :=
      tooBig4_apply_unnamed rel.controls rfl hnone rel.onePath kept.pathNormal
    have otherFit : ∀ mid after, IpSpec.Dispatch4 (conf s.config Q S F H) (held bytes header)
        (held bytes payload) fragmented rep (held bytes invoking) m mid →
        IpSpec.IcmpDrain (conf s.config Q S F H) mid after →
        after.Fits (conf s.config Q S F H) →
        ({ m with received := m.received ++ errorOutput4 c4 } : IpSpec.Machine).Fits
          (conf s.config Q S F H) := by
      intro mid after step drain fit
      obtain ⟨c', fam', b', st', rfl⟩ := others mid after step drain
      have q' : IpSpec.errorQuote c' = IpSpec.errorQuote c4 := by
        simp [IpSpec.errorQuote, b', c4b]
      rw [tooBig4_apply_unnamed rel.controls fam' (by rw [q']; exact hnone) rel.onePath
        kept.pathNormal] at fit
      have e1 := fits_received_iff (cfg := conf s.config Q S F H) m m.pathMtu
        (errorOutput4 c') (errorOutput4 c4) (errorOutput4_storage (by rw [b', c4b]) st')
      exact e1.mp fit
    cases hqp : IpSpec.quotedProtocol4 ((held bytes payload).drop 8) with
    | none =>
      have hn : o = none := by have := oSpec; simp only [c, hqp] at this; exact this
      have e0 : errorOutput4 c4 = [] := by
        simp only [errorOutput4, IpSpec.errorQuote, c4b, hqp]
      refine ⟨true, s, ?_, rfl, HandlesStep.refl s, ?_⟩
      · rw [toTB, toTE]
        unfold receive.Ip.transport_error
        simp only [hte, bind_ok, hn, free_slot_end bytes inst s m rel]
      · simp only [↓reduceIte]
        refine ⟨_, m, mine, (dr m).mpr ?_, rel.fits, rel⟩
        rw [st0, e0, List.append_nil]
    | some found =>
      obtain ⟨pp, pos⟩ := found
      have he : ∃ e, o = some (.TransportError e) ∧ OutputIn bytes (.TransportError e) := by
        have := oSpec; simp only [c, hqp] at this
        obtain ⟨e, h1, h2, -⟩ := this
        exact ⟨e, h1, h2⟩
      obtain ⟨e, rfl, ein⟩ := he
      have eo1 : errorOutput4 c4 = [output bytes (.TransportError e)] := by
        rw [← eo]; rfl
      have bound := oSmall _ rfl
      obtain ⟨charge, charged, cv⟩ := output_charge bytes laws (.TransportError e) ein (by omega)
      obtain ⟨r, s', run, cfg', hs, out⟩ := emit_spec bytes inst s m rel (.TransportError e)
        charge charged cv (by omega) ein (by trivial)
      have runS : receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
          types.END = ok (r, s') := by
        rw [toTB, toTE]
        unfold receive.Ip.transport_error
        simp only [hte, bind_ok]
        exact run
      have emitEq : m.emit (output bytes (.TransportError e)) =
          { m with received := m.received ++ errorOutput4 c4 } := by
        rw [eo1]; rfl
      refine ⟨r, s', runS, cfg', hs, ?_⟩
      cases r with
      | true =>
        simp only [↓reduceIte] at out ⊢
        exact ⟨_, _, mine, (dr _).mpr (by rw [st0, ← emitEq]), out.1, out.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
        obtain ⟨same, nofit⟩ := out
        refine ⟨same, ⟨_, _, mine, (dr _).mpr (by rw [st0, ← emitEq])⟩, ?_⟩
        rintro ⟨mid, after, step, drain, fit⟩
        apply nofit
        rw [emitEq]
        exact otherFit mid after step drain fit

end TooBig
end IpRust

#print axioms IpRust.redirect4_effect
#print axioms IpRust.drain_redirect4
#print axioms IpRust.quote_after8
#print axioms IpRust.redirect4_end
#print axioms IpRust.dispatch4_redirect4
#print axioms IpRust.path_lookup4
#print axioms IpRust.legacy_mtu_loop_spec
#print axioms IpRust.legacy_mtu_spec
#print axioms IpRust.receivedPmtu_named4
#print axioms IpRust.receivedPmtu_unnamed4
#print axioms IpRust.on_iff_key
#print axioms IpRust.putPath_held
#print axioms IpRust.putPath_fresh
#print axioms IpRust.putPath_one
#print axioms IpRust.putPath_family
#print axioms IpRust.estimate_rel
#print axioms IpRust.pathEntry_key
#print axioms IpRust.legacyMtu_le
#print axioms IpRust.storage_paths_received
#print axioms IpRust.storageList_moved
#print axioms IpRust.too_big4_reduced
#print axioms IpRust.too_big4_named
#print axioms IpRust.sent_named4_loop_found
#print axioms IpRust.sent_named4_loop_spec
#print axioms IpRust.sent_at_spec
#print axioms IpRust.sent_be32_spec
#print axioms IpRust.routed_via_inner
#print axioms IpRust.routed_via_walk
#print axioms IpRust.slice_natBytes_iff
#print axioms IpRust.routedFrom_optionList
#print axioms IpRust.quote_matches4_loop0_spec
#print axioms IpRust.quote_matches4_loop1_spec
#print axioms IpRust.byteAt_lt256
#print axioms IpRust.be32_lt
#print axioms IpRust.slice_eq_iff_be32
#print axioms IpRust.sent_len_spec
#print axioms IpRust.payload_clause
#print axioms IpRust.routed_via_spec
#print axioms IpRust.quote_matches4_spec
#print axioms IpRust.sent_named4_spec
#print axioms IpRust.drain_dest4
#print axioms IpRust.tooBig4_apply_unnamed
#print axioms IpRust.notices_putPath
#print axioms IpRust.tooBig4_apply_named
#print axioms IpRust.fits_received_iff
#print axioms IpRust.errorOutput4_storage
#print axioms IpRust.dispatch4_too_big4
