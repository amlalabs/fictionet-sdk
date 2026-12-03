import Ipv6EncodeOptionsWalk

/-! # The option checks of `ipv6::encode` under the receiver's limits

`ipv6::options_valid` sends an options area only when the receiver takes it
(`R::options_max` options other than padding, runs of at most seven octets of
padding, PadN data zero), as `walkLinux` reads it. These lemmas read
`walkLinux` one option at a time, as `Ipv6EncodeOptionsWalk` reads
`walkOptions`, and combine the two. -/

open Aeneas Aeneas.Std
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6EncodeOptions

theorem byteAt_append_left (d B : Bytes) (k : Nat) (hk : k < d.length) :
    byteAt (d ++ B) k = byteAt d k := by
  unfold byteAt
  rw [List.getElem?_append_left hk]

/-- PadN with its data `d` followed by the list `B`, as `walkLinux` reads it. -/
theorem wl_padN (cfg : Ipv6Config) (hb : Bool) (base most pos count padding : Nat) (t len : UInt8)
    (d B : Bytes) (h1 : t.toNat = 1) (hl : len.toNat = d.length) :
    walkLinux cfg hb base most pos count padding (t :: len :: (d ++ B)) =
      if padding + (2 + len.toNat) > paddingMax ∨ ¬ (∀ k, k < len.toNat → byteAt d k = 0) then .limit pos
      else walkLinux cfg hb base most (pos + 2 + len.toNat) count (padding + (2 + len.toNat)) B := by
  rw [walkLinux_padN (cfg := cfg) hb base most pos count padding t len (d ++ B) h1 (by simp [hl])]
  have hr2 : (d ++ B).drop len.toNat = B := by rw [hl]; exact List.drop_left' rfl
  have hz : (∀ k, k < len.toNat → byteAt (d ++ B) k = 0) ↔ (∀ k, k < len.toNat → byteAt d k = 0) := by
    constructor
    · intro h k hk; rw [← byteAt_append_left d B k (by omega)]; exact h k hk
    · intro h k hk; rw [byteAt_append_left d B k (by omega)]; exact h k hk
  rw [hr2]
  simp only [hz]

/-- `optStop` is the stop `walkOptions` gives for one option. -/
theorem optStop_eq (cfg : Ipv6Config) (hb : Bool) (base pos : Nat) (t len : UInt8) (d : Bytes) :
    optStop cfg hb base pos t.toNat len.toNat d = tlvStop cfg hb base pos t len d := by
  unfold optStop tlvStop
  rfl

/-- An option other than Pad1 and PadN with its data `d` followed by the
list `B`, as `walkLinux` reads it. -/
theorem wl_other (cfg : Ipv6Config) (hb : Bool) (base most pos count padding : Nat) (t len : UInt8)
    (d B : Bytes) (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1) (hl : len.toNat = d.length) :
    walkLinux cfg hb base most pos count padding (t :: len :: (d ++ B)) =
      if count + 1 > most then .limit pos
      else match tlvStop cfg hb base pos t len d with
        | some e => .rfc e
        | none => walkLinux cfg hb base most (pos + 2 + len.toNat) (count + 1) 0 B := by
  rw [walkLinux_other (cfg := cfg) hb base most pos count padding t len (d ++ B) h0 h1 (by simp [hl])]
  have hr : (d ++ B).take len.toNat = d := by rw [hl]; exact List.take_left' rfl
  have hr2 : (d ++ B).drop len.toNat = B := by rw [hl]; exact List.drop_left' rfl
  rw [hr, hr2, optStop_eq]
  by_cases hc : count + 1 > most
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]
    cases tlvStop cfg hb base pos t len d <;> rfl

/-- A Pad1 octet, as `walkLinux` reads it. -/
theorem wl_pad1 (cfg : Ipv6Config) (hb : Bool) (base most pos count padding : Nat) (t : UInt8)
    (rest : Bytes) (h0 : t.toNat = 0) :
    walkLinux cfg hb base most pos count padding (t :: rest) =
      if padding + 1 > paddingMax then .limit pos
      else walkLinux cfg hb base most (pos + 1) count (padding + 1) rest :=
  walkLinux_pad1 (cfg := cfg) hb base most pos count padding t rest h0

/-- An area whose first option the encoder may not send, under the limits too. -/
theorem comb_none_l (payload : Nat) (sn : ipv6.Seen) (W1 W R : OptionsWalk) (L : OptOut)
    (hsp1 : ∀ x, W1.stop = some x → W.stop = some x)
    (hsp2 : W1.stop = none → W.stop = R.stop ∧ W.soft = W1.soft ++ R.soft ∧
      W.options = W1.options ++ R.options)
    (hW1 : ¬ (W1.stop = none ∧ W1.soft = [] ∧ OptsSendable payload sn W1.options)) :
    ¬ (W.stop = none ∧ W.soft = [] ∧ OptsSendable payload sn W.options ∧ L = .pass) := fun h =>
  comb_none payload sn W1 W R hsp1 hsp2 hW1 ⟨h.1, h.2.1, h.2.2.1⟩

/-- An area whose first option the encoder may send, under the limits too:
the area goes as the rest goes. -/
theorem comb_some_l (payload : Nat) (sn s1 : ipv6.Seen) (W1 W R : OptionsWalk) (L Lr : OptOut)
    (hL : L = Lr)
    (hsp2 : W1.stop = none → W.stop = R.stop ∧ W.soft = W1.soft ++ R.soft ∧
      W.options = W1.options ++ R.options)
    (hW1 : W1.stop = none ∧ W1.soft = [] ∧ OptsSendable payload sn W1.options)
    (hs1 : s1 = seenAfter sn W1.options) (o : Option ipv6.Seen)
    (ho1 : o.isSome = true ↔
      (R.stop = none ∧ R.soft = [] ∧ OptsSendable payload s1 R.options ∧ Lr = .pass))
    (ho2 : ∀ s, o = some s → s = seenAfter s1 R.options) :
    (o.isSome = true ↔ (W.stop = none ∧ W.soft = [] ∧ OptsSendable payload sn W.options ∧ L = .pass)) ∧
      ∀ s, o = some s → s = seenAfter sn W.options := by
  subst hs1 hL
  obtain ⟨a, b, c⟩ := hsp2 hW1.1
  rw [a, b, c, hW1.2.1, List.nil_append, send_append, seen_append]
  refine ⟨?_, ho2⟩
  rw [ho1]
  exact ⟨fun h => ⟨h.1, h.2.1, ⟨hW1.2.2, h.2.2.1⟩, h.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1.2, h.2.2.2⟩⟩

end Ipv6EncodeOptions
