import IpRustNextHop
import IpRustPutOptions
import IpLeast
import IpRustRedirectStep

/-! # The ICMP error an IPv4 report raises

An IPv4 report (`engine.Report`, `IpSpec.Report`) goes out through
`error_action`, which queues one message on the ICMP ring
(`IpSpec.ErrorAction`, RFC 792, RFC 1122 3.2.2), and through `report` on the
packet path, which first checks that the result fits (`IcmpDrain` of the
one report, `IpLeast.lean`). Under `Rel`:

* `fifo_push_spec`: pushing on a ring that holds `xs` appends the item, or
  on a full ring hands it back and leaves the ring as it was.
* `errorSource4_iff`, `error_source4_spec`: the source `error_source` picks
  is one `ErrorSource` permits, none exactly when there is none.
* `quote_length4_spec`: the quote is `quoteFor4`: `shortQuote4` with
  `Shortest`, at most 548 octets with `Longest`.
* `error_message_spec`: the message `error_action` writes is `errorMessage`
  of the report, for every kind, code and pointer (RFC 792, 1191, 4443).
* `outgoing_charge`: `outgoing_storage` is the addresses, options and data
  of a waiting message.
* `error_action4_run`: on a ring with room, `error_action` queues one
  message whose view is `ErrorAction.send`'s, and charges it; the rest of
  the state is unchanged. For callers outside `Rel` (the tick's loop).
* `errorAction_errors`, `drain_one`, `sent4_fits`: `ErrorAction` on the
  drain's machines, the one-report drain, and the fit of its result.
* `error_action_spec`: `error_action` is `ErrorAction` with the quote
  `quoteFor4` names; `error_goes` is the octets that effect charges,
  none exactly when it charges nothing; when the result fits, `Rel` holds
  after.
* `report_spec`: `report` takes a drain of the one report that fits, or,
  when no drain fits, changes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-- The spec's view of how a datagram arrived. -/
def linkCast : types.LinkCast → IpSpec.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-! ## The ring -/

/-- `push` puts the item after the newest, or, on a full ring, hands it back
and leaves the ring as it was. -/
theorem fifo_push_spec {T : Type} {N : Usize} (f : types.Fifo T N) (xs : List T)
    (h : FifoHolds f xs) (item : T) :
    ∃ r f', types.Fifo.push f item = ok (r, f') ∧
      ((xs.length < N.val ∧ r = .Ok () ∧ FifoHolds f' (xs ++ [item])) ∨
       (N.val ≤ xs.length ∧ r = .Err item ∧ f' = f)) := by
  obtain ⟨hl, hle, ⟨hhead, vacant⟩, hslots⟩ := h
  unfold types.Fifo.push
  by_cases hfull : N.val ≤ xs.length
  · have hge : f.len ≥ N := (UScalar.le_equiv _ _).mpr (by omega)
    simp only [hge, ↓reduceIte]
    exact ⟨_, _, rfl, Or.inr ⟨hfull, rfl, rfl⟩⟩
  · have hlt : xs.length < N.val := by omega
    have hng : ¬ f.len ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    have hN : 0 < N.val := by omega
    have hh := hhead hN
    have hhn : ¬ f.head ≥ N := by intro hg; have := (UScalar.le_equiv _ _).mp hg; omega
    simp only [hng, hhn, ↓reduceIte]
    -- The slot after the newest.
    have hat : ∃ slot : Usize, types.Fifo.slot f f.len = ok slot ∧
        slot.val = QueueProofs.pos N.val f.head.val xs.length := by
      unfold types.Fifo.slot
      obtain ⟨room, hroom, hroomv⟩ :=
        ok_of_spec (Usize.sub_spec (x := N) (y := f.head) (by omega))
      simp only [hroom, bind_ok]
      by_cases hr : f.len < room
      · have hrv : f.len.val < room.val := (UScalar.lt_equiv _ _).mp hr
        obtain ⟨s, hs, hsv⟩ :=
          ok_of_spec (Usize.add_spec (x := f.head) (y := f.len) (by scalar_tac))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv]; unfold QueueProofs.pos; split <;> omega
      · have hrv : ¬ f.len.val < room.val := fun h' => hr ((UScalar.lt_equiv _ _).mpr h')
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := f.len) (y := room) (by omega))
        refine ⟨s, by simp [hr, hs], ?_⟩
        rw [hsv.1]; unfold QueueProofs.pos; split <;> omega
    obtain ⟨slot, hat, hatv⟩ := hat
    have hatN : slot.val < N.val := by rw [hatv, QueueProofs.pos]; split <;> omega
    have hatN' : ¬ slot ≥ N := fun hg => by have := (UScalar.le_equiv _ _).mp hg; omega
    have hatl : slot.val < f.slots.val.length := by rw [f.slots.property]; exact hatN
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := f.len) (y := 1#usize) (by scalar_tac))
    have hidx : Array.index_usize f.slots slot = ok f.slots.val[slot.val] := by
      simp [Array.index_usize, List.getElem?_eq_getElem hatl]
    have hupd0 : ∀ a : Array (Option T) N, slot.val < a.val.length →
        Array.update a slot (some item) = ok (a.set slot (some item)) := by
      intro a ha
      simp [Array.update, List.getElem?_eq_getElem ha]
      rfl
    have hupd : Array.update (f.slots.set slot f.slots.val[slot.val]) slot (some item) =
        ok (f.slots.set slot (some item)) := by
      rw [hupd0 _ (by simpa using hatl)]
      congr 1
      simp only [Array.eq_iff, Array.set_val_eq, List.set_set]
    have hlt' : slot < N := (UScalar.lt_equiv _ _).mpr hatN
    simp only [hat, bind_ok, massert, hatN', hlt', decide_true, Bool.or_true, ↓reduceIte,
      Array.index_mut_usize, hidx, bind_tc_ok]
    refine ⟨.Ok (), { f with slots := f.slots.set slot (some item), len := i },
      by simp [hupd, hi], Or.inl ⟨hlt, rfl, ?_⟩⟩
    refine ⟨by simp [hiv, hl], by simp; omega, ⟨fun _ => hh, ?_⟩, fun k hk => ?_⟩
    · intro k lower upper
      simp only [List.length_append, List.length_singleton] at lower
      have different : slot.val ≠ QueueProofs.pos N.val f.head.val k := by
        rw [hatv]; unfold QueueProofs.pos; split <;> split <;> omega
      rw [Array.set_val_eq, List.getElem?_set_ne different, vacant k (by omega) upper]
    · simp only [List.length_append, List.length_singleton] at hk
      simp only [Array.set_val_eq]
      by_cases hkl : k = xs.length
      · subst hkl
        rw [← hatv, List.getElem?_set_self hatl]
        simp
      · have hk' : k < xs.length := by omega
        have hne : slot.val ≠ QueueProofs.pos N.val f.head.val k := by
          rw [hatv]; unfold QueueProofs.pos; split <;> split <;> omega
        rw [List.getElem?_set_ne hne, hslots k hk', List.getElem_append_left hk']

/-! ## The message -/

/-- The octets of the message `error_action` writes, read as the protocol
reads them: type, code, the second word, and the data after it. -/
theorem frame_reads (k c : U8) (rest : U32) (data : List UInt8) :
    byteAt ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data) 0 = k.val ∧
    byteAt ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data) 1 = c.val ∧
    byteAt ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data) 4 =
      rest.val / 16777216 % 256 ∧
    FictionetSpec.Ip.be32 ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data)
      4 = rest.val ∧
    FictionetSpec.Ip.be16 ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data)
      6 = rest.val % 65536 ∧
    ([octet k, octet c, 0, 0] ++ FictionetSpec.Ip.natBytes 4 rest.val ++ data).drop 8 = data := by
  have hr : rest.val < 4294967296 := by scalar_tac
  refine ⟨by simp [byteAt, octet_toNat], by simp [byteAt, octet_toNat],
    by simp [byteAt, FictionetSpec.Ip.natBytes], ?_, ?_, by simp [FictionetSpec.Ip.natBytes]⟩
  · simp only [List.cons_append, List.nil_append]
    exact be32_rest _ _ _ _ _ hr _
  · simp [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, FictionetSpec.Ip.byteAt, List.range_succ,
      FictionetSpec.Ip.natBytes]
    omega
/-- A literal pattern of a translated `match` (`v#uscalar`) has value `v`. -/
theorem mk_val {ty : UScalarTy} (b : BitVec ty.numBits) : (UScalar.mk b : UScalar ty).val = b.toNat :=
  rfl

/-- An IPv4 report of a kind other than 3 and 11 is a Parameter Problem
(`IpSpec.errorMessage`'s last case). -/
theorem errorMessage_v4_other (k c p : Nat) (inv q : List UInt8) (h3 : k ≠ 3) (h11 : k ≠ 11) :
    IpSpec.errorMessage ⟨false, k, c, p, inv⟩ q =
      .v4 (.parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 8 p) q) := by
  unfold IpSpec.errorMessage
  split <;> simp_all

/-- An IPv6 report of a kind other than 1, 2 and 3 is a Parameter Problem
(`IpSpec.errorMessage`'s last case). -/
theorem errorMessage_v6_other (k c p : Nat) (inv q : List UInt8) (h1 : k ≠ 1) (h2 : k ≠ 2)
    (h3 : k ≠ 3) :
    IpSpec.errorMessage ⟨true, k, c, p, inv⟩ q =
      .v6 (.parameterProblem (BitVec.ofNat 8 c) (BitVec.ofNat 32 p) q) := by
  unfold IpSpec.errorMessage
  split <;> simp_all

/-- RFC 792, RFC 1191 4, RFC 4443 3: `error_message` writes the spec's
`errorMessage` of the report, for every family, kind, code and pointer. Its
type is one the engine queues, and its second word keeps the octets the RFCs
reserve at zero. -/
theorem error_message_spec {B : Type} (bytes : B → List U8) (ipv6 : Bool) (kind code : U8)
    (pointer : U32) (data : types.Held B) (invoking : List UInt8) :
    ∃ out, engine.error_message ipv6 kind code pointer data = ok out ∧ out.data = data ∧
      QueuedKind ipv6 out.kind.val ∧ RestOk ipv6 out.kind.val out.code.val out.rest.val ∧
      message ipv6 ([octet out.kind, octet out.code, 0, 0] ++
        FictionetSpec.Ip.natBytes 4 out.rest.val ++ held bytes data) =
        IpSpec.errorMessage ⟨ipv6, kind.val, code.val, pointer.val, invoking⟩ (held bytes data) := by
  have pv : pointer.val < 4294967296 := by scalar_tac
  unfold engine.error_message
  cases ipv6
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rename_i c
        have cv : code.val = 4 := by rw [c]; rfl
        have av : (pointer &&& 65535#u32).val = pointer.val % 65536 := by
          rw [UScalar.val_and, show (65535#u32).val = 2 ^ 16 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod]
        refine ⟨{ kind := 3#u8, code, rest := pointer &&& 65535#u32, data }, by simp [lift], rfl,
          by simp [QueuedKind], ?_, ?_⟩
        · simp only [RestOk, Bool.false_eq_true, ↓reduceIte, cv, av]
          refine ⟨fun _ => by omega, by simp, by simp⟩
        · obtain ⟨b0, b1, -, -, b16, d8⟩ := frame_reads 3#u8 code (pointer &&& 65535#u32)
            (held bytes data)
          simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message]
          rw [b0, b1, b16, d8]
          simp [IpSpec.errorMessage, cv, av, mk_val]
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_setWidth]
      · rename_i c
        have cv : code.val ≠ 4 := fun h => c (UScalar.eq_of_val_eq (by rw [h]; rfl))
        refine ⟨{ kind := 3#u8, code, rest := 0#u32, data }, rfl, rfl, by simp [QueuedKind], ?_, ?_⟩
        · simp [RestOk, cv]
        · obtain ⟨b0, b1, -, -, -, d8⟩ := frame_reads 3#u8 code 0#u32 (held bytes data)
          simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message]
          rw [b0, b1, d8]
          simp [IpSpec.errorMessage, cv, mk_val]
    · refine ⟨{ kind := 11#u8, code, rest := 0#u32, data }, rfl, rfl, by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk]
      · obtain ⟨b0, b1, -, -, -, d8⟩ := frame_reads 11#u8 code 0#u32 (held bytes data)
        simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message]
        rw [b0, b1, d8]
        simp [IpSpec.errorMessage, mk_val]
    · rename_i k3 k11
      have h3 : kind.val ≠ 3 := fun h => k3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have h11 : kind.val ≠ 11 := fun h => k11 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have and8 : (pointer &&& 255#u32).val = pointer.val % 256 := by
        rw [UScalar.val_and, show (255#u32).val = 2 ^ 8 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod]
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (U32.ShiftLeft_IScalar_spec (x := pointer &&& 255#u32)
        (y := 24#i32) (by decide) (by decide))
      have zv : z.val = pointer.val % 256 * 16777216 := by
        rw [hzv.1, and8]
        have : (24#i32).toNat = 24 := by decide
        rw [this, Nat.shiftLeft_eq]
        have size : U32.size = 4294967296 := by simp [U32.size, U32.numBits]
        rw [size]
        apply Nat.mod_eq_of_lt
        have := Nat.mod_lt pointer.val (show 0 < 256 by omega)
        omega
      refine ⟨{ kind := 12#u8, code, rest := z, data }, by simp [lift, hz], rfl,
        by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk, zv]
      · obtain ⟨b0, b1, b4, -, -, d8⟩ := frame_reads 12#u8 code z (held bytes data)
        simp only [message, Bool.false_eq_true, ↓reduceIte, IpSpec.icmp4Message]
        rw [b0, b1, b4, d8]
        have e : z.val / 16777216 % 256 = pointer.val % 256 := by rw [zv]; omega
        rw [errorMessage_v4_other _ _ _ _ _ h3 h11]
        simp [e]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
  · simp only [↓reduceIte]
    split
    · refine ⟨{ kind := 1#u8, code, rest := 0#u32, data }, rfl, rfl, by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk]
      · obtain ⟨b0, b1, -, -, -, d8⟩ := frame_reads 1#u8 code 0#u32 (held bytes data)
        simp only [message, ↓reduceIte, IpSpec.icmp6Message]
        rw [b0, b1, d8]
        simp [IpSpec.errorMessage, mk_val]
    · refine ⟨{ kind := 3#u8, code, rest := 0#u32, data }, rfl, rfl, by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk]
      · obtain ⟨b0, b1, -, -, -, d8⟩ := frame_reads 3#u8 code 0#u32 (held bytes data)
        simp only [message, ↓reduceIte, IpSpec.icmp6Message]
        rw [b0, b1, d8]
        simp [IpSpec.errorMessage, mk_val]
    · refine ⟨{ kind := 2#u8, code := 0#u8, rest := pointer, data }, rfl, rfl,
        by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk]
      · obtain ⟨b0, -, -, b32, -, d8⟩ := frame_reads 2#u8 0#u8 pointer (held bytes data)
        simp only [message, ↓reduceIte, IpSpec.icmp6Message]
        rw [b0, b32, d8]
        simp [IpSpec.errorMessage, mk_val]
    · rename_i k1 k3 k2
      have h1 : kind.val ≠ 1 := fun h => k1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have h2 : kind.val ≠ 2 := fun h => k2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have h3 : kind.val ≠ 3 := fun h => k3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
      refine ⟨{ kind := 4#u8, code, rest := pointer, data }, rfl, rfl, by simp [QueuedKind], ?_, ?_⟩
      · simp [RestOk]
      · obtain ⟨b0, b1, -, b32, -, d8⟩ := frame_reads 4#u8 code pointer (held bytes data)
        simp only [message, ↓reduceIte, IpSpec.icmp6Message]
        rw [b0, b1, b32, d8]
        rw [errorMessage_v6_other _ _ _ _ _ h1 h2 h3]
        simp

/-- Four octets at `i` read most significant first are the address `x`. -/
theorem slice_a4 (o : List UInt8) (i : Nat) (x : U32) (hi : 4 ≤ i) (h : i + 4 ≤ o.length)
    (hx : x.val = byteAt o i * 16777216 + byteAt o (i + 1) * 65536 + byteAt o (i + 2) * 256 +
      byteAt o (i + 3)) :
    FictionetSpec.Ip.slice o i 4 = a4 x := by
  have hm : x.val < 2 ^ 32 := by scalar_tac
  have e : FictionetSpec.Ip.slice o i 4 = FictionetSpec.Ip.slice (o.drop (i - 4)) 4 4 := by
    simp only [FictionetSpec.Ip.slice, List.drop_drop]
    congr 2
    omega
  have b : ∀ j, byteAt (o.drop (i - 4)) j = byteAt o (i - 4 + j) := by
    intro j
    simp [byteAt, List.getElem?_drop]
  rw [e, a4, slice4_eq _ _ hm (by simp; omega), b, b, b, b, hx,
    show i - 4 + 4 = i by omega, show i - 4 + 5 = i + 1 by omega,
    show i - 4 + 6 = i + 2 by omega, show i - 4 + 7 = i + 3 by omega]

section Report

variable {B : Type} (bytes : B → List U8)

/-- The spec's view of a report the engine raises. -/
def reportView (r : engine.Report B) : IpSpec.Report :=
  { ipv6 := r.ipv6, kind := r.kind.val, code := r.code.val, pointer := r.pointer.val,
    invoking := held bytes r.invoking }

/-- RFC 1122 3.2.2: an IPv4 error is sent from an address of this host that
defines a single host, which are exactly the addresses a datagram may be
sent from (`Assignable`, RFC 1122 3.2.1.3). -/
theorem errorSource4_iff (cfg : IpSpec.Config) (r : IpSpec.Report) (v4 : r.ipv6 = false)
    (a : List UInt8) : IpSpec.ErrorSource cfg r a ↔ IpSpec.Assignable cfg false a := by
  unfold IpSpec.ErrorSource IpSpec.Assignable IpSpec.singleHost4 IpSpec.validSource4
    IpSpec.thisNetwork4
  simp only [v4, Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> simp_all [Bool.and_eq_true]

/-- The source `error_source` picks for an IPv4 report: one the spec
permits, or none when the spec has none (`ErrorAction.noSource`). -/
theorem error_source4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) :
    ∃ o, engine.Ip.error_source inst s r = ok o ∧
      match o with
      | some a => ∃ x, a = .V4 x ∧
          IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) (a4 x)
      | none => ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a := by
  have v4' : (reportView bytes r).ipv6 = false := by simp [reportView, v4]
  obtain ⟨o, ho, hc⟩ := first_local4_spec s.config Q S F H rel.valid
  unfold engine.Ip.error_source
  simp only [v4, Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
  cases o with
  | none => exact ⟨none, rfl, fun a e => hc a ((errorSource4_iff _ _ v4' a).mp e)⟩
  | some a => exact ⟨some (.V4 a), rfl, a, rfl, (errorSource4_iff _ _ v4' _).mpr hc⟩

/-- The quote `error_action` sends for an IPv4 report about `d`: the
longest, up to 548 octets (576 in all, RFC 1122 3.2.2), or the shortest,
its header and eight data octets (`IpSpec.shortQuote4`, RFC 792). -/
def quoteFor4 (d : List UInt8) : engine.Quote → List UInt8
  | .Longest => d.take 548
  | .Shortest => IpSpec.shortQuote4 d

/-- The quote of an IPv4 error (`quote_length`) is `quoteFor4`'s length:
with `Shortest`, the invoking datagram's header and eight data octets
(`shortQuote4`, the least `ErrorAction.send` permits); with `Longest`, up to
548 octets (576 in all). -/
theorem quote_length4_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking) (quote : engine.Quote) :
    ∃ q, engine.quote_length inst.coreconvertAsRefSelfSliceU8Inst r quote = ok q ∧
      q.val = (quoteFor4 (held bytes r.invoking) quote).length := by
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.invoking hin
  unfold engine.quote_length
  simp only [hn, bind_ok, v4, Bool.false_eq_true, ↓reduceIte]
  cases quote with
  | Longest =>
    simp only [bind_ok, quoteFor4, List.length_take]
    by_cases lt : n < 548#u64
    · have : n.val < 548 := lt
      exact ⟨n, by simp [lt], by omega⟩
    · have : ¬ n.val < 548 := lt
      exact ⟨548#u64, by simp [lt], by simp; omega⟩
  | Shortest =>
    obtain ⟨sl, hsl, hsv⟩ := held_bytes bytes laws r.invoking hin
    obtain ⟨b, hb, hbv⟩ := byte_at_spec sl 0#usize
    simp only [hsl, hb, bind_ok, lift, quoteFor4]
    have b15 : (b &&& 15#u8).val = b.val % 16 := by
      rw [UScalar.val_and, show (15#u8).val = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    have small : b.val % 16 < 16 := Nat.mod_lt _ (by omega)
    have c : (UScalar.cast .U64 (b &&& 15#u8)).val = b.val % 16 := by
      rw [U8.cast_U64_val_eq, b15]
    obtain ⟨i3, h3, v3⟩ := ok_of_spec (U64.mul_spec (x := UScalar.cast .U64 (b &&& 15#u8))
      (y := 4#u64) (by scalar_tac))
    obtain ⟨cap, hcap, vcap⟩ := ok_of_spec (U64.add_spec (x := i3) (y := 8#u64) (by scalar_tac))
    simp only [h3, hcap, bind_ok]
    have capv : cap.val = FictionetSpec.Ip.v4Ihl (held bytes r.invoking) * 4 + 8 := by
      rw [vcap, v3, c, hbv, hsv]; rfl
    by_cases lt : n < cap
    · have : n.val < cap.val := lt
      exact ⟨n, by simp [lt], by simp [IpSpec.shortQuote4]; omega⟩
    · have : ¬ n.val < cap.val := lt
      exact ⟨cap, by simp [lt], by simp [IpSpec.shortQuote4]; omega⟩

theorem quoteFor4_length_le (d : List UInt8) (quote : engine.Quote) :
    (quoteFor4 d quote).length ≤ 548 := by
  have : FictionetSpec.Ip.v4Ihl d < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
  cases quote
  · simp [quoteFor4]
  · simp [quoteFor4, IpSpec.shortQuote4]; omega

/-- Each quote is a prefix of the invoking datagram. -/
theorem quote_take (d : List UInt8) (quote : engine.Quote) :
    d.take (quoteFor4 d quote).length = quoteFor4 d quote := by
  cases quote
  · simp only [quoteFor4, List.length_take]
    rw [List.take_eq_take_iff]; omega
  · simp only [quoteFor4, IpSpec.shortQuote4, List.length_take]
    rw [List.take_eq_take_iff]; omega

/-- Each quote holds at least the header and eight data octets
(`ErrorAction.send`'s `quoted`). -/
theorem quoteFor4_quoted (d : List UInt8) (quote : engine.Quote) :
    quoteFor4 d quote <+: d ∧
      min d.length (FictionetSpec.Ip.v4Ihl d * 4 + 8) ≤ (quoteFor4 d quote).length := by
  have : FictionetSpec.Ip.v4Ihl d < 16 := by unfold FictionetSpec.Ip.v4Ihl; omega
  cases quote
  · simp only [quoteFor4, List.length_take]
    exact ⟨List.take_prefix _ _, by omega⟩
  · simp only [quoteFor4, IpSpec.shortQuote4, List.length_take]
    exact ⟨List.take_prefix _ _, by omega⟩

/-- A Usize cast of a value below 2^32 keeps it. -/
theorem cast_usize_small (q : U64) (h : q.val < 2 ^ 32) : (UScalar.cast .Usize q).val = q.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have nb : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) nb
  omega

/-- What `outgoing_storage` charges for a waiting message: its two
addresses, its options and its data. -/
theorem outgoing_charge (inst : core.convert.AsRef B (Slice U8)) (o : engine.IcmpOutgoing B)
    (h1 : HeldIn bytes o.options) (h2 : HeldIn bytes o.message.data)
    (small : (addr o.source).length + (addr o.destination).length + (held bytes o.options).length +
      (held bytes o.message.data).length < 2 ^ 64) :
    ∃ n, engine.outgoing_storage inst o = ok n ∧
      n.val = (addr o.source).length + (addr o.destination).length + (held bytes o.options).length +
        (held bytes o.message.data).length := by
  obtain ⟨a, ha, hav⟩ := octets_addr o.source
  obtain ⟨b, hb, hbv⟩ := octets_addr o.destination
  obtain ⟨c, hc, hcv⟩ := held_len bytes inst o.options h1
  obtain ⟨d, hd, hdv⟩ := held_len bytes inst o.message.data h2
  obtain ⟨i2, h2', v2⟩ := add_ok a b (by omega)
  obtain ⟨i4, h4, v4⟩ := add_ok i2 c (by omega)
  obtain ⟨i6, h6, v6⟩ := add_ok i4 d (by omega)
  unfold engine.outgoing_storage
  simp only [ha, hb, hc, hd, h2', h4, h6, bind_ok]
  exact ⟨i6, rfl, by omega⟩

/-- The first `q` octets of a range, as a range ending `q` after its start. -/
theorem held_prefix (h : types.Held B) (e : Usize) (q : Nat) (he : e.val = h.span.start.val + q)
    (hq : q ≤ h.span.end.val - h.span.start.val) :
    held bytes ⟨h.buf, ⟨h.span.start, e⟩⟩ = (held bytes h).take q := by
  simp only [held, octets, List.map_take, List.take_take, he]
  congr 2
  omega

/-- `error_action` on any IPv4 report, from the source `a` that
`error_source` picks, on a ring holding `xs` with room for one more and
storage that does not overflow: it queues one message, whose view is the
spec's `ErrorAction.send` message for the quote `quoteFor4` (the field
values only: the state is otherwise the same), and charges
`1 + 4 + 4 +` the quote. -/
theorem error_action4_run {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (r : engine.Report B) (v4 : r.ipv6 = false)
    (hin : HeldIn bytes r.invoking)
    (long : 16 ≤ (held bytes r.invoking).length) (quote : engine.Quote) (a : U32)
    (source : engine.Ip.error_source inst s r = ok (some (.V4 a)))
    (xs : List (engine.IcmpOutgoing B)) (ring : FifoHolds s.icmp xs) (room : xs.length < Q.val)
    (budget : s.storage.val + (9 + (quoteFor4 (held bytes r.invoking) quote).length) < 2 ^ 64) :
    ∃ o f v, engine.Ip.error_action inst s r quote = ok { s with storage := v, icmp := f } ∧
      FifoHolds f (xs ++ [o]) ∧ OutgoingIn bytes o ∧
      outgoing bytes o = ⟨a4 a, IpSpec.source4 (held bytes r.invoking), 0, s.ttl.val, [],
        IpSpec.errorMessage (reportView bytes r) (quoteFor4 (held bytes r.invoking) quote), true⟩ ∧
      v.val = s.storage.val + (9 + (quoteFor4 (held bytes r.invoking) quote).length) := by
  obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws r.invoking hin
  have sllen : 16 ≤ sl.val.length := by rw [← octets_length, hslv]; exact long
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (be32_val sl 12#usize (by simp))
  have dst : a4 d = IpSpec.source4 (held bytes r.invoking) := by
    rw [← hslv, IpSpec.source4]
    exact (slice_a4 _ 12 d (by omega) (by rw [octets_length]; omega) (by simpa using hdv)).symm
  obtain ⟨q, hq, hqv⟩ := quote_length4_spec bytes laws r v4 hin quote
  have qsmall : q.val ≤ 548 := by rw [hqv]; exact quoteFor4_length_le _ _
  have qle : q.val ≤ (held bytes r.invoking).length := by
    rw [hqv]; cases quote <;> simp [quoteFor4, IpSpec.shortQuote4]
  have lv : (UScalar.cast .Usize q).val = q.val := cast_usize_small q (by omega)
  obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := r.invoking.span.start)
    (y := UScalar.cast .Usize q) (by have := held_length bytes r.invoking hin; have := hin.2; scalar_tac))
  obtain ⟨t, ht, htv⟩ := laws.clone r.invoking.buf
  let data : types.Held B :=
    { buf := r.invoking.buf, span := { start := r.invoking.span.start, «end» := e } }
  obtain ⟨out, hout, outData, outKind, outRest, outMsg⟩ :=
    error_message_spec bytes false r.kind r.code r.pointer data (held bytes r.invoking)
  unfold engine.Ip.error_action
  simp only [v4, Bool.false_eq_true, ↓reduceIte, source, bind_ok, hsl, hd, hq, lift, he, ht]
  simp only [decide_not, decide_false, Bool.not_false]
  have hout' : engine.error_message false r.kind r.code r.pointer
      { r.invoking with span := { r.invoking.span with «end» := e } } = ok out := hout
  rw [hout', bind_ok]
  have ev : e.val = r.invoking.span.start.val + q.val := by rw [hev, lv]
  have span := held_length bytes r.invoking hin
  have endb := hin.2
  have dataIn : HeldIn bytes data := ⟨by simp only [data]; omega, by simp only [data]; omega⟩
  have optIn : HeldIn bytes
      ({ buf := t, span := { start := 0#usize, «end» := 0#usize } } : types.Held B) :=
    ⟨le_refl _, by simp⟩
  have optNil : held bytes
      ({ buf := t, span := { start := 0#usize, «end» := 0#usize } } : types.Held B) = [] := by
    simp [held, octets]
  have dataQ : held bytes data = quoteFor4 (held bytes r.invoking) quote := by
    rw [held_prefix bytes r.invoking e q.val ev (by omega), hqv, quote_take]
  let o : engine.IcmpOutgoing B :=
    { source := .V4 a, destination := .V4 d, tos := 0#u8, hop_limit := s.ttl,
      options := { buf := t, span := { start := 0#usize, «end» := 0#usize } },
      message := out, fragment := true }
  have qlen := quoteFor4_length_le (held bytes r.invoking) quote
  obtain ⟨n, hn, hnv⟩ := outgoing_charge bytes inst.coreconvertAsRefSelfSliceU8Inst o optIn
    (by simp only [o]; rw [outData]; exact dataIn)
    (by simp only [o, addr, length_a4, optNil, outData, dataQ, List.length_nil]; omega)
  simp only [o, addr, length_a4, optNil, outData, dataQ, List.length_nil] at hnv
  obtain ⟨charge, hc, hcv⟩ := add_ok 1#u64 n (by rw [show (1#u64).val = 1 from rfl]; omega)
  obtain ⟨res, f, hpush, cases⟩ := fifo_push_spec s.icmp xs ring o
  rcases cases with ⟨_, rfl, ring'⟩ | ⟨full, -, -⟩
  · obtain ⟨v, hv, hvv⟩ := add_ok s.storage charge (by rw [show (1#u64).val = 1 from rfl] at hcv; omega)
    refine ⟨o, f, v, ?_, ring', ?_, ?_, ?_⟩
    · simp only [o] at hn hpush
      simp [hn, hc, hpush, core.result.Result.is_ok, hv]
    · refine ⟨optIn, by simp only [o]; rw [outData]; exact dataIn, outKind, outRest, rfl, ?_⟩
      simp only [o]; rw [outData, dataQ]; unfold maxDraft; omega
    · have rv : reportView bytes r = ⟨false, r.kind.val, r.code.val, r.pointer.val,
          held bytes r.invoking⟩ := by simp [reportView, v4]
      simp only [o, outgoing, addr, isV6, dst, optNil, rv]
      rw [outData, outMsg, dataQ]
      rfl
    · rw [show (1#u64).val = 1 from rfl] at hcv
      omega
  · omega


/-- An effect with no field set leaves the machine as it was. -/
theorem empty_apply (m : IpSpec.Machine) : ({} : IpSpec.IcmpEffect).apply m = m := by
  cases m
  simp [IpSpec.IcmpEffect.apply]

/-- `ErrorAction` reads the clock-free fields only (`errorCredit`, `ttl`,
`hopLimit`): it holds of the same effect on any machine that agrees on
them, as the drain's machines do (`{ m with errors := .. }`). -/
theorem errorAction_errors {cfg : IpSpec.Config} {m : IpSpec.Machine} {r : IpSpec.Report}
    {effect : IpSpec.IcmpEffect} (l : List IpSpec.Report) (h : IpSpec.ErrorAction cfg m r effect) :
    IpSpec.ErrorAction cfg { m with errors := l } r effect := by
  cases h with
  | send source quote valid enabled credit quoted bounded =>
    exact .send source quote valid enabled credit quoted bounded
  | limited family credit => exact .limited family credit
  | disabled family kind disabled => exact .disabled family kind disabled
  | noSource absent => exact .noSource absent

/-- RFC 792, RFC 1122 3.2.2: `error_action` for an IPv4 report
of any kind, from any state under `Rel`, quoting as `quote` says.

There is an effect the spec's `ErrorAction` permits such that: `error_goes`,
with any credit, is none exactly when the effect is empty, and otherwise the
octets the effect adds to the machine's storage; an empty effect is
`ErrorAction.noSource` and `error_action` changes nothing; any other effect
queues the message `ErrorAction.send` makes from a valid source with the
quote `quoteFor4` (`IpSpec.shortQuote4` with `Shortest`, the least the spec
permits, or up to 548 octets with `Longest`); and when the machine after the effect fits,
`error_action` returns a state related to it. -/
theorem error_action_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking)
    (long : 16 ≤ (held bytes r.invoking).length) (quote : engine.Quote) (credit : U64) :
    ∃ effect goes, IpSpec.ErrorAction (conf s.config Q S F H) m (reportView bytes r) effect ∧
      engine.Ip.error_goes inst s r credit quote = ok goes ∧
      (goes = none ↔ effect = {}) ∧
      (∀ n, goes = some n → (effect.apply m).storage = m.storage + n.val) ∧
      (effect = {} → engine.Ip.error_action inst s r quote = ok s ∧
        ∀ a, ¬ IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a) ∧
      (effect ≠ {} → ∃ a, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a ∧
        effect.apply m = IpSpec.sent4 m (reportView bytes r) a (quoteFor4 (held bytes r.invoking) quote)) ∧
      ((effect.apply m).Fits (conf s.config Q S F H) →
        ∃ s', engine.Ip.error_action inst s r quote = ok s' ∧ s'.config = s.config ∧
          HandlesStep s s' ∧ Rel bytes s' (effect.apply m)) := by
  have rv4 : (reportView bytes r).ipv6 = false := by simp [reportView, v4]
  obtain ⟨o, ho, hc⟩ := error_source4_spec bytes inst s m rel r v4
  cases o with
  | none =>
    have g : engine.Ip.error_goes inst s r credit quote = ok none := by
      unfold engine.Ip.error_goes
      simp [v4, ho]
    have act : engine.Ip.error_action inst s r quote = ok s := by
      unfold engine.Ip.error_action
      simp [v4, ho]
    refine ⟨{}, none, .noSource hc, g, ⟨fun _ => rfl, fun _ => rfl⟩, fun n h => (by simp at h),
      fun _ => ⟨act, hc⟩, fun hne => absurd rfl hne,
      fun _ => ⟨s, act, rfl, HandlesStep.refl s, by rw [empty_apply]; exact rel⟩⟩
  | some x =>
    obtain ⟨a, rfl, valid⟩ := hc
    let msg := quoteFor4 (held bytes r.invoking) quote
    have ihl : FictionetSpec.Ip.v4Ihl (held bytes r.invoking) < 16 := by
      unfold FictionetSpec.Ip.v4Ihl; omega
    have quoted : msg <+: held bytes r.invoking ∧
        min (held bytes r.invoking).length (FictionetSpec.Ip.v4Ihl (held bytes r.invoking) * 4 + 8)
          ≤ msg.length :=
      quoteFor4_quoted _ _
    have qlen : msg.length ≤ 548 := quoteFor4_length_le _ _
    have act : IpSpec.ErrorAction (conf s.config Q S F H) m (reportView bytes r)
        { outgoing := [IpSpec.errorOut4 m (reportView bytes r) (a4 a) msg] } := by
      have e := IpSpec.ErrorAction.send (cfg := conf s.config Q S F H) (s := m)
        (r := reportView bytes r) (a4 a) msg valid (by simp [rv4]) (by simp [rv4])
        (by simpa only [rv4, reportView, v4, Bool.false_eq_true, ↓reduceIte] using quoted)
        (by simp only [rv4, Bool.false_eq_true, ↓reduceIte]; omega)
      simpa [rv4, IpSpec.errorOut4] using e
    have apply : ({ outgoing := [IpSpec.errorOut4 m (reportView bytes r) (a4 a) msg] } :
        IpSpec.IcmpEffect).apply m = IpSpec.sent4 m (reportView bytes r) (a4 a) msg := by
      cases m
      simp [IpSpec.IcmpEffect.apply, IpSpec.sent4]
    have src4 : (IpSpec.source4 (held bytes r.invoking)).length = 4 := by
      simp [IpSpec.source4, FictionetSpec.Ip.slice]; omega
    have stor : (IpSpec.sent4 m (reportView bytes r) (a4 a) msg).storage =
        m.storage + (9 + msg.length) := by
      rw [IpSpec.sent4_storage, length_a4]
      simp only [reportView, src4]
      omega
    obtain ⟨q, hq, hqv⟩ := quote_length4_spec bytes laws r v4 hin quote
    have qq : q.val = msg.length := hqv
    obtain ⟨n4, hn4, hn4v⟩ := octets_addr (.V4 a)
    have four : n4.val = 4 := by rw [hn4v]; exact length_a4 a
    obtain ⟨i1, h1, v1⟩ := ok_of_spec (U64.mul_spec (x := 2#u64) (y := n4) (by scalar_tac))
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := i1) (by scalar_tac))
    obtain ⟨n, hn, hnv⟩ := ok_of_spec (U64.add_spec (x := i2) (y := q) (by scalar_tac))
    have goes : engine.Ip.error_goes inst s r credit quote = ok (some n) := by
      unfold engine.Ip.error_goes
      simp only [v4, Bool.false_eq_true, ↓reduceIte, ho, bind_ok, hn4, h1, h2, hq, hn]
    have nv : n.val = 9 + msg.length := by
      rw [hnv, v2, v1, four, qq]; rfl
    refine ⟨_, some n, act, goes, ⟨fun h => (by simp at h), fun h => (by simp at h)⟩,
      fun n' h => ?_, fun h => (by simp at h), fun _ => ⟨a4 a, valid, apply⟩, fun fit => ?_⟩
    · cases h
      rw [apply, stor, nv]
    · rw [apply] at fit ⊢
      obtain ⟨xs, ring, hm, hout⟩ := rel.icmp
      have room : xs.length < Q.val := by
        have := fit.2.2.2.1
        simp only [IpSpec.sent4, List.length_append, List.length_singleton, hm, List.length_map,
          conf] at this
        omega
      have budget : s.storage.val + (9 + msg.length) < 2 ^ 64 := by
        have := fit.1
        rw [stor, rel.storage] at this
        have := s.config.state_budget.hBounds
        simp only [conf] at *
        scalar_tac
      obtain ⟨o, f, v, run, ring', oin, hov, hv⟩ :=
        error_action4_run bytes laws s r v4 hin long quote a ho xs ring room budget
      refine ⟨_, run, rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩
      have storage : (IpSpec.sent4 m (reportView bytes r) (a4 a) msg).storage = v.val := by
        rw [stor, hv, rel.storage]
      exact
        { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
          icmp := ⟨xs ++ [o], ring', by
            simp only [IpSpec.sent4, hm, List.map_append, List.map_cons, List.map_nil, hov,
              IpSpec.errorOut4, rel.ttl, reportView]
            rfl, by
            intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hout y hy
            · rw [List.mem_singleton.mp hy]; exact oin⟩
          delivered := rel.delivered, slots := rel.slots, recent := rel.recent, sent := rel.sent
          paths := rel.paths, routes := rel.routes, failed := rel.failed
          controls := rel.controls, errors := rel.errors, storage := storage, fits := fit
          distinct := rel.distinct, oneRoute := rel.oneRoute, onePath := rel.onePath
          pathFamily := rel.pathFamily, pathTimes := rel.pathTimes
          routeFamily := rel.routeFamily, oneFailed := rel.oneFailed, clock := rel.clock
          recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline
          freshSlots := rel.freshSlots
          valid := rel.valid, issued := rel.issued, ids := rel.ids }


/-- One report drained by the action `act` from a machine with no ICMP work
left: the drain ends at the effect applied. -/
theorem drain_one {cfg : IpSpec.Config} {m : IpSpec.Machine} {rv : IpSpec.Report}
    {effect : IpSpec.IcmpEffect} (hc : m.controls = []) (he : m.errors = [])
    (act : IpSpec.ErrorAction cfg m rv effect) :
    IpSpec.IcmpDrain cfg { m with errors := [rv] } (effect.apply m) := by
  refine .error _ _ rv [] effect rfl (errorAction_errors [rv] act) ?_
  have e : { { m with errors := [rv] } with errors := [] } = m := IpSpec.with_errors_nil m he
  rw [e]
  exact .done _ (by simp [IpSpec.IcmpEffect.apply, hc]) (by simp [IpSpec.IcmpEffect.apply, he])

/-- The machine with one message queued fits when its storage is within the
budget and the ICMP queue has a row for it. -/
theorem sent4_fits {cfg : IpSpec.Config} {m : IpSpec.Machine} {r : IpSpec.Report}
    {source quote : List UInt8} (fits : m.Fits cfg)
    (st : (IpSpec.sent4 m r source quote).storage ≤ cfg.stateBudget)
    (row : m.icmpTransmitted.length + 1 ≤ cfg.outgoingRows) :
    (IpSpec.sent4 m r source quote).Fits cfg := by
  unfold IpSpec.Machine.Fits at fits ⊢
  simp only [IpSpec.sent4, List.length_append, List.length_singleton] at fits st ⊢
  omega

/-- RFC 1122 3.2.2, `Admitted`: `report` of an IPv4 report the engine raises,
with no reassembly to release (`END`), from a state under `Rel`. It takes
the report (`true`) exactly when some drain of the report fits, and then
returns a state related to a fitting drain; otherwise it changes nothing,
while a drain exists (the spec's congested case). The drain it takes sends
nothing when there is no source (`ErrorAction.noSource`), else the longest
quote (548 octets at most) when that fits, else the shortest
(`IpSpec.shortQuote4`). -/
theorem report_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v4 : r.ipv6 = false) (hin : HeldIn bytes r.invoking)
    (long : 16 ≤ (held bytes r.invoking).length) :
    ∃ b s', receive.Ip.report inst s r types.END = ok (b, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if b then ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after ∧
          after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after
      else s' = s ∧
        (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after) ∧
        ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after ∧ after.Fits (conf s.config Q S F H) := by
  have rv4 : (reportView bytes r).ipv6 = false := by simp [reportView, v4]
  obtain ⟨effL, goesL, actL, hgoesL, iffL, storL, emptyL, sendL, fitL⟩ :=
    error_action_spec bytes laws s m rel r v4 hin long .Longest s.error_credit
  unfold receive.Ip.report
  rw [slot_charge_end bytes inst s m rel, bind_ok, hgoesL, bind_ok]
  cases goesL with
  | none =>
    have e : effL = {} := iffL.mp rfl
    subst e
    simp only [free_slot_end bytes inst s m rel, bind_ok]
    refine ⟨true, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    refine ⟨m, ?_, rel.fits, rel⟩
    have d := drain_one rel.controls rel.errors actL
    rwa [empty_apply] at d
  | some L =>
    have ne : effL ≠ {} := fun h => by have := iffL.mpr h; simp at this
    obtain ⟨a, valid, applyL⟩ := sendL ne
    have storL' := storL L rfl
    rw [applyL] at storL'
    obtain ⟨xs, ring, hm, -⟩ := rel.icmp
    have lenv : s.icmp.len.val = xs.length := ring.1
    have enabled : ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        { m with errors := [reportView bytes r] } after :=
      ⟨_, IpSpec.drain_short4 _ m _ rv4 rel.controls rel.errors a valid⟩
    -- Any fitting drain queues one more ICMP message, which needs a row.
    have rows : ∀ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        { m with errors := [reportView bytes r] } after → after.Fits (conf s.config Q S F H) →
        xs.length < Q.val := by
      intro after d f
      rcases IpSpec.drain_report4 _ m after _ rv4 rel.controls rel.errors d with
        ⟨_, none⟩ | ⟨src, q, -, -, -, rfl⟩
      · exact absurd valid (none a)
      · have := f.2.2.2.1
        simp only [IpSpec.sent4, List.length_append, List.length_singleton, hm,
          List.length_map, conf] at this
        omega
    simp only [types.Fifo.impl.len, bind_ok]
    by_cases full : s.icmp.len ≥ Q
    · have fullv : Q.val ≤ xs.length := by have := (UScalar.le_equiv _ _).mp full; omega
      simp only [full, ↓reduceIte]
      refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by trivial, enabled, fun ⟨after, d, f⟩ => ?_⟩
      have := rows after d f
      omega
    · have roomv : xs.length < Q.val := by
        have : ¬ Q.val ≤ s.icmp.len.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
        omega
      have row : m.icmpTransmitted.length + 1 ≤ (conf s.config Q S F H).outgoingRows := by
        simp only [hm, List.length_map, conf]; omega
      simp only [full, ↓reduceIte, fits_after_none bytes inst s m rel]
      by_cases fitsL : s.storage.val + L.val ≤ s.config.state_budget.val
      · simp only [fitsL, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
        have fit : (effL.apply m).Fits (conf s.config Q S F H) := by
          rw [applyL]
          refine sent4_fits rel.fits ?_ row
          rw [storL', rel.storage]; simp only [conf]; exact fitsL
        obtain ⟨s', run, cfg', hs, rel'⟩ := fitL fit
        refine ⟨true, s', by rw [run, bind_ok], cfg', hs, ?_⟩
        simp only [↓reduceIte]
        exact ⟨_, drain_one rel.controls rel.errors actL, fit, rel'⟩
      · simp only [fitsL, decide_false]
        obtain ⟨effS, goesS, actS, hgoesS, iffS, storS, emptyS, sendS, fitS⟩ :=
          error_action_spec bytes laws s m rel r v4 hin long .Shortest s.error_credit
        rw [hgoesS, bind_ok]
        cases goesS with
        | none => exact absurd valid ((emptyS (iffS.mp rfl)).2 _)
        | some T =>
          have neS : effS ≠ {} := fun h => by have := iffS.mpr h; simp at this
          obtain ⟨a', valid', applyS⟩ := sendS neS
          have storS' := storS T rfl
          rw [applyS] at storS'
          by_cases fitsT : s.storage.val + T.val ≤ s.config.state_budget.val
          · simp only [fitsT, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
            have fit : (effS.apply m).Fits (conf s.config Q S F H) := by
              rw [applyS]
              refine sent4_fits rel.fits ?_ row
              rw [storS', rel.storage]; simp only [conf]; exact fitsT
            obtain ⟨s', run, cfg', hs, rel'⟩ := fitS fit
            refine ⟨true, s', by simp [run], cfg', hs, ?_⟩
            simp only [↓reduceIte]
            exact ⟨_, drain_one rel.controls rel.errors actS, fit, rel'⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨false, s, by simp [fitsT], rfl, HandlesStep.refl s, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨by trivial, enabled, fun anyFit => ?_⟩
            -- The least drain fits (`report4_least`), and it is the short one.
            have least := IpSpec.report4_least _ m _ rv4 rel.controls rel.errors a' valid' anyFit
            have st := least.1
            have e : IpSpec.shortQuote4 (reportView bytes r).invoking =
                quoteFor4 (held bytes r.invoking) .Shortest := by simp [quoteFor4, reportView]
            rw [e, storS', rel.storage] at st
            simp only [conf] at st
            exact fitsT st

end Report

end IpRust

#print axioms IpRust.fifo_push_spec
#print axioms IpRust.error_message_spec
#print axioms IpRust.errorSource4_iff
#print axioms IpRust.error_source4_spec
#print axioms IpRust.quote_length4_spec
#print axioms IpRust.outgoing_charge
#print axioms IpRust.error_action4_run
#print axioms IpRust.drain_one
#print axioms IpRust.error_action_spec
#print axioms IpRust.report_spec
