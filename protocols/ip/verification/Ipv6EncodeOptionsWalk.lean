import Ipv6EncodeDefs

/-! # The option checks of `ipv6::encode` against `rfc/ip`'s `walkOptions`

`ipv6::zeros`, `ipv6::jumbo_valid`, `ipv6::option_valid` and the loop of
`ipv6::options_valid` each have a `_spec` lemma. The spec side is
`walkOptions` over the octets of the options area, and `OptsSendable` for
what the encoder may send. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6EncodeOptions

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem usize_eq_iff (x y : Usize) : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem u16_eq_iff (x y : U16) : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem wire_length (p : Slice U8) : (wire p.val).length = p.length := by
  simp [Slice.length]

/-! ## Octets and lists -/

theorem be16_seg (b : Bytes) (a e : Nat) (he : e ≤ b.length) (h2 : a + 2 ≤ e) :
    be16 (seg b a e) 0 = be16 b a := by
  rw [be16_eq, be16_eq, byteAt_seg _ _ _ _ he, byteAt_seg _ _ _ _ he]
  simp [show a < e by omega, show a + 1 < e by omega]

theorem be16_lt (b : Bytes) (i : Nat) : be16 b i < 65536 := by
  have h0 := byteAt_lt b i
  have h1 := byteAt_lt b (i + 1)
  rw [be16_eq]
  omega

theorem be32_lt (b : Bytes) (i : Nat) : be32 b i < 4294967296 := by
  have h0 := byteAt_lt b i
  have h1 := byteAt_lt b (i + 1)
  have h2 := byteAt_lt b (i + 2)
  have h3 := byteAt_lt b (i + 3)
  rw [be32_eq]
  omega

theorem seg_two (b : Bytes) (a e : Nat) (he : e ≤ b.length) (h : a + 2 ≤ e) :
    seg b a e = b[a]'(by omega) :: b[a + 1]'(by omega) :: seg b (a + 2) e := by
  rw [seg_cons b a e he (by omega), seg_cons b (a + 1) e he (by omega)]

theorem seg_split (b : Bytes) (a m e : Nat) (h1 : a ≤ m) (h2 : m ≤ e) :
    seg b a e = seg b a m ++ seg b m e := by
  have h := List.take_append_drop (m - a) (seg b a e)
  rw [seg_take b a e (m - a) (by omega), seg_drop, show a + (m - a) = m by omega] at h
  exact h.symm

theorem zeros_seg (b : Bytes) (a e : Nat) (he : e ≤ b.length) :
    (∀ k, k < (seg b a e).length → byteAt (seg b a e) k = 0) ↔
      ∀ k, a ≤ k → k < e → byteAt b k = 0 := by
  constructor
  · intro h k h1 h2
    have h3 := h (k - a) (by rw [seg_length b a e he]; omega)
    rw [byteAt_seg b a e (k - a) he] at h3
    have hc : a + (k - a) < e := by omega
    simp only [hc, ↓reduceIte] at h3
    rw [show a + (k - a) = k by omega] at h3
    exact h3
  · intro h k hk
    rw [seg_length b a e he] at hk
    rw [byteAt_seg b a e k he]
    simp only [show a + k < e by omega, ↓reduceIte]
    exact h (a + k) (by omega) (by omega)

/-! ## The walk over one option -/

/-- The stop `walkOptions` gives for the option `t` with `len` octets of data
`d` (its branches that stop), `none` when the option is read on. -/
def tlvStop (cfg : Ipv6Config) (hb : Bool) (base pos : Nat) (t len : UInt8) (d : Bytes) :
    Option Ipv6Error :=
  if t.toNat = 1 then none
  else if t.toNat = 5 ∧ hb = true then
    (if len.toNat ≠ 2 then some (.optionOverrun (pos + 1)) else none)
  else if t.toNat = 194 then
    (if hb = false then some (.optionUnrecognized pos 3)
     else if len.toNat ≠ 4 then some (.optionOverrun (pos + 1))
     else if base ≠ 0 then some (.jumboMalformed pos)
     else if be32 d 0 ≤ 65535 then some (.jumboMalformed (pos + 2))
     else none)
  else if cfg.recognizesOption t.toNat ∨ optionAction t.toNat = 0 then none
  else some (.optionUnrecognized pos (optionAction t.toNat))

/-- The option `t` `walkOptions` records when it does not stop. -/
def tlvOpts (hb : Bool) (t : UInt8) (d : Bytes) : List Ipv6Option :=
  if t.toNat = 1 then [.padN d]
  else if t.toNat = 5 ∧ hb = true then [.routerAlert (BitVec.ofNat 16 (be16 d 0))]
  else if t.toNat = 194 then [.jumboPayload (BitVec.ofNat 32 (be32 d 0))]
  else [.other t.toNat d]

/-- The soft errors `walkOptions` records for the option `t` when it does not stop. -/
def tlvSoft (hb : Bool) (hs pos : Nat) (t : UInt8) (d : Bytes) : List Ipv6Error :=
  if t.toNat = 1 then
    ((List.range d.length).filter (fun k => byteAt d k ≠ 0)).map
      (fun k => Ipv6Error.padNonzero (pos + 2 + k))
  else if t.toNat = 5 ∧ hb = true then
    (if (pos - hs) % 2 ≠ 0 then [.optionFormat pos] else [])
  else if t.toNat = 194 then
    (if (pos - hs) % 4 ≠ 2 then [.optionFormat pos] else [])
  else []

theorem wo_nil (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) :
    walkOptions cfg hb hs base pos [] = { options := [], soft := [], stop := none } := by
  unfold walkOptions; rfl

theorem wo_pad1 (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t : UInt8) (rest : Bytes)
    (h0 : t.toNat = 0) :
    walkOptions cfg hb hs base pos (t :: rest) =
      { options := .pad1 :: (walkOptions cfg hb hs base (pos + 1) rest).options,
        soft := (walkOptions cfg hb hs base (pos + 1) rest).soft,
        stop := (walkOptions cfg hb hs base (pos + 1) rest).stop } := by
  conv_lhs => rw [walkOptions.eq_def]
  simp [h0]

theorem wo_short (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t : UInt8)
    (h0 : t.toNat ≠ 0) :
    walkOptions cfg hb hs base pos [t] =
      { options := [], soft := [], stop := some (.optionOverrun pos) } := by
  rw [walkOptions]; simp [h0]

theorem wo_long (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8) (d : Bytes)
    (h0 : t.toNat ≠ 0) (hl : d.length < len.toNat) :
    walkOptions cfg hb hs base pos (t :: len :: d) =
      { options := [], soft := [], stop := some (.optionOverrun (pos + 1)) } := by
  rw [walkOptions]; simp [h0, hl]

/-- One option with its data `d` followed by the list `B`, as `walkOptions`
reads it: the option's own stop, else its options and soft errors ahead of
the rest's. -/
theorem wo_tlv (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8)
    (d B : Bytes) (h0 : t.toNat ≠ 0) (hl : len.toNat = d.length) :
    walkOptions cfg hb hs base pos (t :: len :: (d ++ B)) =
      if (tlvStop cfg hb base pos t len d).isSome then
        { options := [], soft := [], stop := tlvStop cfg hb base pos t len d }
      else
        { options := tlvOpts hb t d ++ (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).options,
          soft := tlvSoft hb hs pos t d ++ (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).soft,
          stop := (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).stop } := by
  have hr : (d ++ B).take len.toNat = d := by rw [hl]; exact List.take_left' rfl
  have hr2 : (d ++ B).drop len.toNat = B := by rw [hl]; exact List.drop_left' rfl
  have hgt : ¬ len.toNat > (d ++ B).length := by simp [hl]
  conv_lhs => rw [walkOptions]
  simp only [h0, hgt, hr, hr2, ↓reduceIte]
  unfold tlvStop tlvOpts tlvSoft
  split_ifs <;> simp_all

theorem wo_split (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8)
    (d B : Bytes) (h0 : t.toNat ≠ 0) (hl : len.toNat = d.length) :
    (∀ x, (walkOptions cfg hb hs base pos (t :: len :: d)).stop = some x →
        (walkOptions cfg hb hs base pos (t :: len :: (d ++ B))).stop = some x) ∧
    ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none →
      (walkOptions cfg hb hs base pos (t :: len :: (d ++ B))).stop =
          (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).stop ∧
        (walkOptions cfg hb hs base pos (t :: len :: (d ++ B))).soft =
          (walkOptions cfg hb hs base pos (t :: len :: d)).soft ++
            (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).soft ∧
        (walkOptions cfg hb hs base pos (t :: len :: (d ++ B))).options =
          (walkOptions cfg hb hs base pos (t :: len :: d)).options ++
            (walkOptions cfg hb hs base (pos + 2 + len.toNat) B).options) := by
  have e1 := wo_tlv cfg hb hs base pos t len d B h0 hl
  have e0 := wo_tlv cfg hb hs base pos t len d [] h0 hl
  rw [List.append_nil, wo_nil] at e0
  rw [e1, e0]
  by_cases hS : (tlvStop cfg hb base pos t len d).isSome
  · simp only [hS, ↓reduceIte]
    refine ⟨fun x hx => hx, fun h => ?_⟩
    rw [h] at hS
    simp at hS
  · simp [hS]

/-! ## One option alone -/

/-- One option alone: its stop, options and soft errors. -/
theorem wo_one (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8)
    (d : Bytes) (h0 : t.toNat ≠ 0) (hl : len.toNat = d.length) :
    walkOptions cfg hb hs base pos (t :: len :: d) =
      if (tlvStop cfg hb base pos t len d).isSome then
        { options := [], soft := [], stop := tlvStop cfg hb base pos t len d }
      else { options := tlvOpts hb t d, soft := tlvSoft hb hs pos t d, stop := none } := by
  have e0 := wo_tlv cfg hb hs base pos t len d [] h0 hl
  rw [List.append_nil, wo_nil] at e0
  rw [e0]
  split_ifs <;> simp

/-! ## The classes of option the encoder meets -/

theorem cls_pad (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8) (d : Bytes)
    (ht : t.toNat = 1) (hl : len.toNat = d.length) :
    (walkOptions cfg hb hs base pos (t :: len :: d)).stop = none ∧
      (walkOptions cfg hb hs base pos (t :: len :: d)).options = [.padN d] ∧
      ((walkOptions cfg hb hs base pos (t :: len :: d)).soft = [] ↔
        ∀ k, k < d.length → byteAt d k = 0) := by
  rw [wo_one cfg hb hs base pos t len d (by omega) hl]
  have hs0 : tlvStop cfg hb base pos t len d = none := by simp [tlvStop, ht]
  simp [hs0, tlvOpts, tlvSoft, ht, List.map_eq_nil_iff, List.filter_eq_nil_iff]

theorem cls_ra (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8) (d : Bytes)
    (ht : t.toNat = 5) (hbh : hb = true) (hl : len.toNat = d.length) :
    ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none ↔ len.toNat = 2) ∧
      ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none →
        (walkOptions cfg hb hs base pos (t :: len :: d)).options =
            [.routerAlert (BitVec.ofNat 16 (be16 d 0))] ∧
          ((walkOptions cfg hb hs base pos (t :: len :: d)).soft = [] ↔
            (pos - hs) % 2 = 0)) := by
  rw [wo_one cfg hb hs base pos t len d (by omega) hl]
  simp only [tlvStop, tlvOpts, tlvSoft, ht, hbh, hl]
  by_cases h2 : d.length = 2
  · simp [h2]
  · simp [h2]

theorem cls_194 (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8) (d : Bytes)
    (ht : t.toNat = 194) (hl : len.toNat = d.length) :
    (hb = true →
      ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none ↔
          len.toNat = 4 ∧ base = 0 ∧ 65535 < be32 d 0) ∧
        ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none →
          (walkOptions cfg hb hs base pos (t :: len :: d)).options =
              [.jumboPayload (BitVec.ofNat 32 (be32 d 0))] ∧
            ((walkOptions cfg hb hs base pos (t :: len :: d)).soft = [] ↔
              (pos - hs) % 4 = 2))) ∧
    (hb = false → (walkOptions cfg hb hs base pos (t :: len :: d)).stop =
        some (.optionUnrecognized pos 3)) := by
  have h0 : t.toNat ≠ 0 := by omega
  rw [wo_one cfg hb hs base pos t len d h0 hl]
  cases hb <;> simp only [tlvStop, tlvOpts, tlvSoft, ht] <;> split_ifs <;> simp_all

theorem cls_other (cfg : Ipv6Config) (hb : Bool) (hs base pos : Nat) (t len : UInt8) (d : Bytes)
    (ht0 : t.toNat ≠ 0) (ht1 : t.toNat ≠ 1) (ht5 : ¬ (t.toNat = 5 ∧ hb = true))
    (ht194 : t.toNat ≠ 194) (hl : len.toNat = d.length) :
    ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none ↔
        (cfg.recognizesOption t.toNat = true ∨ optionAction t.toNat = 0)) ∧
      ((walkOptions cfg hb hs base pos (t :: len :: d)).stop = none →
        (walkOptions cfg hb hs base pos (t :: len :: d)).options = [.other t.toNat d] ∧
          (walkOptions cfg hb hs base pos (t :: len :: d)).soft = []) := by
  rw [wo_one cfg hb hs base pos t len d ht0 hl]
  simp only [tlvStop, tlvOpts, tlvSoft, ht1, ht5, ht194]
  split_ifs <;> simp_all


theorem send_pad1 (payload : Nat) (s : ipv6.Seen) (x : List Ipv6Option) :
    OptsSendable payload s (.pad1 :: x) = OptsSendable payload s x := by
  simp [OptsSendable]

theorem seen_pad1 (s : ipv6.Seen) (x : List Ipv6Option) :
    seenAfter s (.pad1 :: x) = seenAfter s x := by
  simp [seenAfter]

theorem send_append (payload : Nat) (s : ipv6.Seen) (A B : List Ipv6Option) :
    OptsSendable payload s (A ++ B) ↔
      OptsSendable payload s A ∧ OptsSendable payload (seenAfter s A) B := by
  induction A generalizing s with
  | nil => simp [OptsSendable, seenAfter]
  | cons x A ih =>
    cases x <;> simp [OptsSendable, seenAfter, ih]

theorem seen_append (s : ipv6.Seen) (A B : List Ipv6Option) :
    seenAfter s (A ++ B) = seenAfter (seenAfter s A) B := by
  induction A generalizing s with
  | nil => simp [seenAfter]
  | cons x A ih => cases x <;> simp [seenAfter, ih]


theorem k_rsvp : ipv6.ALERT_RSVP = 1#u16 := by unfold ipv6.ALERT_RSVP; rfl

/-! ## Combining one option with the rest -/

theorem comb_none (payload : Nat) (sn : ipv6.Seen) (W1 W R : OptionsWalk)
    (hsp1 : ∀ x, W1.stop = some x → W.stop = some x)
    (hsp2 : W1.stop = none → W.stop = R.stop ∧ W.soft = W1.soft ++ R.soft ∧
      W.options = W1.options ++ R.options)
    (hW1 : ¬ (W1.stop = none ∧ W1.soft = [] ∧ OptsSendable payload sn W1.options)) :
    ¬ (W.stop = none ∧ W.soft = [] ∧ OptsSendable payload sn W.options) := by
  rintro ⟨h1, h2, h3⟩
  cases hx : W1.stop with
  | none =>
    obtain ⟨_, hb, hc⟩ := hsp2 hx
    apply hW1
    refine ⟨hx, ?_, ?_⟩
    · rw [hb] at h2; exact (List.append_eq_nil_iff.mp h2).1
    · rw [hc, send_append] at h3; exact h3.1
  | some x =>
    have := hsp1 x hx
    rw [h1] at this
    cases this

theorem comb_some (payload : Nat) (sn s1 : ipv6.Seen) (W1 W R : OptionsWalk)
    (hsp2 : W1.stop = none → W.stop = R.stop ∧ W.soft = W1.soft ++ R.soft ∧
      W.options = W1.options ++ R.options)
    (hW1 : W1.stop = none ∧ W1.soft = [] ∧ OptsSendable payload sn W1.options)
    (hs1 : s1 = seenAfter sn W1.options) (o : Option ipv6.Seen)
    (ho1 : o.isSome = true ↔ (R.stop = none ∧ R.soft = [] ∧ OptsSendable payload s1 R.options))
    (ho2 : ∀ s, o = some s → s = seenAfter s1 R.options) :
    (o.isSome = true ↔ (W.stop = none ∧ W.soft = [] ∧ OptsSendable payload sn W.options)) ∧
      ∀ s, o = some s → s = seenAfter sn W.options := by
  subst hs1
  obtain ⟨a, b, c⟩ := hsp2 hW1.1
  rw [a, b, c, hW1.2.1, List.nil_append, send_append, seen_append]
  refine ⟨?_, ho2⟩
  rw [ho1]
  exact ⟨fun h => ⟨h.1, h.2.1, hW1.2.2, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

end Ipv6EncodeOptions
