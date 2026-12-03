import Ip.Facts.ProtoSpec

/-! # IPv6 options under Linux's limits

`rfc/ip`'s `walkOptions` reads the options of a Hop-by-Hop or Destination
Options header as RFC 8200 section 4.2 states them. A node that reads them as
Linux's `ip6_parse_tlv` does also refuses an options area with more options
other than padding than it takes (`max_hbh_opts_number`,
`max_dst_opts_number`), a run of more than seven octets of padding, or PadN
data that is not zero (RFC 8504 section 5.3, RFC 4942 section 2.1.9.5). Such
a packet is discarded with no message.

`walkLinux` is the walk of one options area with those limits: where the RFC
walk stops, or where a limit refuses the area first. `Limited` says a limit
refuses an options header that the walk over the packet's headers
(`walkChain`) reaches. -/

open FictionetSpec.Ip

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Ipv6Walk

variable {cfg : Ipv6Config}

/-- Where `walkOptions` stops at one option of type `t`, `len` octets of
data `d`, at `pos`, other than Pad1; `none` when it goes on past it. -/
def optStop (cfg : Ipv6Config) (hbh : Bool) (base pos t len : Nat) (d : Bytes) : Option Ipv6Error :=
  if t = 1 then none
  else if t = 5 ∧ hbh = true then (if len ≠ 2 then some (.optionOverrun (pos + 1)) else none)
  else if t = 194 then
    if hbh = false then some (.optionUnrecognized pos 3)
    else if len ≠ 4 then some (.optionOverrun (pos + 1))
    else if base ≠ 0 then some (.jumboMalformed pos)
    else if be32 d 0 ≤ 65535 then some (.jumboMalformed (pos + 2))
    else none
  else if cfg.recognizesOption t = true ∨ optionAction t = 0 then none
  else some (.optionUnrecognized pos (optionAction t))

theorem walkOptions_tlv (hbh : Bool) (hs base pos : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (hl : len.toNat ≤ data.length) :
    (walkOptions cfg hbh hs base pos (t :: len :: data)).stop =
      match optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
      | some e => some e
      | none => (walkOptions cfg hbh hs base (pos + 2 + len.toNat) (data.drop len.toNat)).stop := by
  rw [walkOptions]
  simp only [h0, ↓reduceIte, show ¬ len.toNat > data.length by omega]
  unfold optStop
  by_cases t1 : t.toNat = 1
  · simp [t1]
  by_cases t5 : t.toNat = 5 ∧ hbh = true
  · simp only [t1, ↓reduceIte, t5, and_self]
    obtain ⟨t5, hb⟩ := t5
    subst hb
    by_cases l2 : len.toNat = 2 <;> simp [l2, t5]
  simp only [t1, ↓reduceIte]
  have t5' : ¬ (t.toNat = 5 ∧ hbh = true) := t5
  simp only [show ¬ (t.toNat = 5 ∧ decide (hbh = true) = true) by simpa using t5', ↓reduceIte, t5']
  by_cases t194 : t.toNat = 194
  · simp only [t194, ↓reduceIte]
    cases hbh <;> simp
    by_cases l4 : len.toNat = 4 <;> simp [l4]
    by_cases b0 : base = 0 <;> simp [b0]
    by_cases j : be32 (List.take 4 data) 0 ≤ 65535 <;> simp [j]
  · simp only [t194, ↓reduceIte]
    by_cases ro : cfg.recognizesOption t.toNat = true <;>
      by_cases a0 : optionAction t.toNat = 0 <;> simp [ro, a0]

theorem walkOptions_nil (hbh : Bool) (hs base pos : Nat) :
    (walkOptions cfg hbh hs base pos []).stop = none := by
  unfold walkOptions; rfl

theorem walkOptions_pad1 (hbh : Bool) (hs base pos : Nat) (t : UInt8) (rest : Bytes) (h0 : t.toNat = 0) :
    (walkOptions cfg hbh hs base pos (t :: rest)).stop = (walkOptions cfg hbh hs base (pos + 1) rest).stop := by
  conv_lhs => rw [walkOptions.eq_def]
  simp [h0]

theorem walkOptions_short (hbh : Bool) (hs base pos : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) :
    (walkOptions cfg hbh hs base pos [t]).stop = some (.optionOverrun pos) := by
  rw [walkOptions]; simp [h0]

theorem walkOptions_long (hbh : Bool) (hs base pos : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    (walkOptions cfg hbh hs base pos (t :: len :: data)).stop = some (.optionOverrun (pos + 1)) := by
  rw [walkOptions]; simp [h0, hl]

/-- The options walk never stops for a reason outside the headers. -/
theorem wo_ne (hbh : Bool) (hs base : Nat) : ∀ n (pos : Nat) (l : Bytes), l.length ≤ n →
    (walkOptions cfg hbh hs base pos l).stop ≠ some .truncated ∧
      (walkOptions cfg hbh hs base pos l).stop ≠ some .badVersion := by
  intro n
  induction n with
  | zero =>
    intro pos l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [walkOptions_nil]
  | succ n ih =>
    intro pos l hl
    match l with
    | [] => simp [walkOptions_nil]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkOptions_pad1 _ _ _ _ _ _ h0]; exact ih _ _ (by simp at hl; omega)
      match rest with
      | [] => rw [walkOptions_short _ _ _ _ _ h0]; simp
      | len :: data =>
        by_cases hl2 : data.length < len.toNat
        · rw [walkOptions_long _ _ _ _ _ _ _ h0 hl2]; simp
        rw [walkOptions_tlv _ _ _ _ _ _ _ h0 (by omega)]
        split
        · rename_i e heq
          unfold optStop at heq
          constructor <;> intro h <;> simp only [Option.some.injEq] at h <;> subst h <;>
            split_ifs at heq <;> simp at heq
        · exact ih _ _ (by simp at hl ⊢; omega)

/-! ## One options area under the limits -/

/-- What a node with Linux's limits makes of an options area: it takes it,
it stops where the RFC walk stops, or a limit refuses it at the option at
`q`. -/
inductive OptOut where
  | pass
  | rfc (e : Ipv6Error)
  | limit (q : Nat)
  deriving DecidableEq, Repr

/-- The longest run of padding Linux takes, in octets (`ip6_parse_tlv`). -/
def paddingMax : Nat := 7

/-- The options area `l` whose first octet is at `pos`, in order, for a node
that takes at most `most` options other than padding: `count` options other
than padding and a run of `padding` octets of padding come before `l`. Pad1
and PadN add to the run, which may reach `paddingMax` octets; PadN data must
be zero; any other option ends the run and is counted. Where these hold the
option is read as `walkOptions` reads it. -/
def walkLinux (cfg : Ipv6Config) (hbh : Bool) (base most : Nat) (pos count padding : Nat) :
    Bytes → OptOut
  | [] => .pass
  | t :: rest =>
    if t.toNat = 0 then
      if padding + 1 > paddingMax then .limit pos
      else walkLinux cfg hbh base most (pos + 1) count (padding + 1) rest
    else
      match rest with
      | [] => .rfc (.optionOverrun pos)
      | len :: data =>
        if len.toNat > data.length then .rfc (.optionOverrun (pos + 1))
        else if t.toNat = 1 then
          if padding + (2 + len.toNat) > paddingMax ∨
              ¬ (∀ k, k < len.toNat → byteAt data k = 0) then .limit pos
          else walkLinux cfg hbh base most (pos + 2 + len.toNat) count (padding + (2 + len.toNat))
            (data.drop len.toNat)
        else if count + 1 > most then .limit pos
        else
          match optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
          | some e => .rfc e
          | none => walkLinux cfg hbh base most (pos + 2 + len.toNat) (count + 1) 0 (data.drop len.toNat)
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem walkLinux_nil (hbh : Bool) (base most pos count padding : Nat) :
    walkLinux cfg hbh base most pos count padding [] = .pass := by
  rw [walkLinux.eq_def]

theorem walkLinux_pad1 (hbh : Bool) (base most pos count padding : Nat) (t : UInt8) (rest : Bytes)
    (h0 : t.toNat = 0) :
    walkLinux cfg hbh base most pos count padding (t :: rest) =
      if padding + 1 > paddingMax then .limit pos
      else walkLinux cfg hbh base most (pos + 1) count (padding + 1) rest := by
  conv_lhs => rw [walkLinux.eq_def]
  simp [h0]

theorem walkLinux_short (hbh : Bool) (base most pos count padding : Nat) (t : UInt8) (h0 : t.toNat ≠ 0) :
    walkLinux cfg hbh base most pos count padding [t] = .rfc (.optionOverrun pos) := by
  rw [walkLinux]; simp [h0]

theorem walkLinux_long (hbh : Bool) (base most pos count padding : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (hl : data.length < len.toNat) :
    walkLinux cfg hbh base most pos count padding (t :: len :: data) = .rfc (.optionOverrun (pos + 1)) := by
  rw [walkLinux]; simp [h0, hl]

theorem walkLinux_padN (hbh : Bool) (base most pos count padding : Nat) (t len : UInt8) (data : Bytes)
    (h1 : t.toNat = 1) (hl : len.toNat ≤ data.length) :
    walkLinux cfg hbh base most pos count padding (t :: len :: data) =
      if padding + (2 + len.toNat) > paddingMax ∨ ¬ (∀ k, k < len.toNat → byteAt data k = 0) then .limit pos
      else walkLinux cfg hbh base most (pos + 2 + len.toNat) count (padding + (2 + len.toNat))
        (data.drop len.toNat) := by
  rw [walkLinux]
  simp only [h1, one_ne_zero, ↓reduceIte, show ¬ len.toNat > data.length by omega]

theorem walkLinux_other (hbh : Bool) (base most pos count padding : Nat) (t len : UInt8) (data : Bytes)
    (h0 : t.toNat ≠ 0) (h1 : t.toNat ≠ 1) (hl : len.toNat ≤ data.length) :
    walkLinux cfg hbh base most pos count padding (t :: len :: data) =
      if count + 1 > most then .limit pos
      else match optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
        | some e => .rfc e
        | none => walkLinux cfg hbh base most (pos + 2 + len.toNat) (count + 1) 0 (data.drop len.toNat) := by
  rw [walkLinux]
  simp only [h0, ↓reduceIte, show ¬ len.toNat > data.length by omega, h1]

/-- Where the limits let an options area through, or refuse it for a rule of
the RFC, the RFC walk agrees: it goes through, or stops with that error. -/
theorem walkLinux_walkOptions (hbh : Bool) (hs base most : Nat) :
    ∀ n (pos count padding : Nat) (l : Bytes), l.length ≤ n →
      match walkLinux cfg hbh base most pos count padding l with
      | .pass => (walkOptions cfg hbh hs base pos l).stop = none
      | .rfc e => (walkOptions cfg hbh hs base pos l).stop = some e
      | .limit _ => True := by
  intro n
  induction n with
  | zero =>
    intro pos count padding l hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rw [walkLinux_nil, walkOptions_nil]
  | succ n ih =>
    intro pos count padding l hl
    match l with
    | [] => rw [walkLinux_nil, walkOptions_nil]
    | t :: rest =>
      by_cases h0 : t.toNat = 0
      · rw [walkLinux_pad1 _ _ _ _ _ _ _ _ h0, walkOptions_pad1 _ _ _ _ _ _ h0]
        by_cases hp : padding + 1 > paddingMax
        · simp [hp]
        · simp only [hp, ↓reduceIte]
          exact ih _ _ _ _ (by simp at hl; omega)
      match rest with
      | [] => rw [walkLinux_short _ _ _ _ _ _ _ h0, walkOptions_short _ _ _ _ _ h0]
      | len :: data =>
        by_cases hl2 : data.length < len.toNat
        · rw [walkLinux_long _ _ _ _ _ _ _ _ _ h0 hl2, walkOptions_long _ _ _ _ _ _ _ h0 hl2]
        have hl' : len.toNat ≤ data.length := by omega
        have hlen : (data.drop len.toNat).length ≤ n := by simp at hl ⊢; omega
        rw [walkOptions_tlv _ _ _ _ _ _ _ h0 hl']
        by_cases h1 : t.toNat = 1
        · rw [walkLinux_padN _ _ _ _ _ _ _ _ _ h1 hl']
          have hn : optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) = none := by
            unfold optStop; simp [h1]
          rw [hn]
          by_cases hc : padding + (2 + len.toNat) > paddingMax ∨ ¬ (∀ k, k < len.toNat → byteAt data k = 0)
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte]
            exact ih _ _ _ _ hlen
        · rw [walkLinux_other _ _ _ _ _ _ _ _ _ h0 h1 hl']
          by_cases hc : count + 1 > most
          · simp only [hc, ↓reduceIte]
          · simp only [hc, ↓reduceIte]
            cases ho : optStop cfg hbh base pos t.toNat len.toNat (data.take len.toNat) with
            | some e => simp only
            | none =>
              simp only
              exact ih _ _ _ _ hlen

/-! ## Options headers the walk over the headers reaches -/

/-- `walkChain` goes on from the header `nh` at `pos`, over the octets `l`
from `pos` to the end of the payload, to the header named by the octet at
`pos`, `size` octets on: a Hop-by-Hop Options header right after the IPv6
header, or a Destination Options header, whose options the RFC walk takes; a
Routing header with no segments left; or an atomic fragment's Fragment
header (RFC 8200 sections 4.3 to 4.5, `walkChain`). -/
def Continues (cfg : Ipv6Config) (pl base : Nat) (nh : Nat) (first : Bool) (pos : Nat) (l : Bytes)
    (size : Nat) : Prop :=
  ((nh = nhHopByHop ∧ first = true ∨ nh = nhDestination ∨ nh = nhRouting) ∧ 2 ≤ l.length ∧
    size = 8 + 8 * byteAt l 1 ∧ size ≤ l.length ∧
    (nh = nhRouting → byteAt l 3 = 0) ∧
    (nh ≠ nhRouting →
      (walkOptions cfg (decide (nh = nhHopByHop)) pos base (pos + 2) (slice l 2 (size - 2))).stop = none)) ∨
  (nh = nhFragment ∧ pl ≤ 65535 ∧ 8 ≤ l.length ∧ size = 8 ∧ be16 l 2 / 8 = 0 ∧ be16 l 2 % 2 ≠ 1 ∧
    byteAt l 0 ≠ nhHopByHop)

/-- A node that takes at most `most hbh` options other than padding in a
header (`hbh` for Hop-by-Hop Options) refuses, at the option at `q`, an
options header that the walk from the header `nh` at `pos` reaches: the
Hop-by-Hop Options header right after the IPv6 header, or a Destination
Options header, that fits in the payload and whose options `walkLinux`
refuses at `q`. -/
inductive Limited (cfg : Ipv6Config) (pl base : Nat) (most : Bool → Nat) :
    Nat → Bool → Nat → Bytes → Nat → Prop
  | here {nh : Nat} {first : Bool} {pos : Nat} {l : Bytes} {q : Nat} :
      (nh = nhHopByHop ∧ first = true ∨ nh = nhDestination) → 2 ≤ l.length →
      8 + 8 * byteAt l 1 ≤ l.length →
      walkLinux cfg (decide (nh = nhHopByHop)) base (most (decide (nh = nhHopByHop))) (pos + 2) 0 0
        (slice l 2 (6 + 8 * byteAt l 1)) = .limit q →
      Limited cfg pl base most nh first pos l q
  | next {nh : Nat} {first : Bool} {pos : Nat} {l : Bytes} {size q : Nat} :
      Continues cfg pl base nh first pos l size →
      Limited cfg pl base most (byteAt l 0) false (pos + size) (l.drop size) q →
      Limited cfg pl base most nh first pos l q

/-- The packet `b` is refused, at the option at `q`, by a node that reads
options with Linux's limits, `most hbh` options other than padding in a
header: the Hop-by-Hop Options header of a packet with a zero Payload Length,
read before its length is known (as `v6EarlyHbhError` reads it), or an
options header the walk over the packet's headers reaches. -/
def Ipv6OptionLimited (cfg : Ipv6Config) (most : Bool → Nat) (b : Bytes) (q : Nat) : Prop :=
  b.length ≥ 40 ∧ v6Version b = 6 ∧
  ((v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ b.length ≥ 48 + 8 * byteAt b 41 ∧
      walkLinux cfg true 0 (most true) 42 0 0 (slice b 42 (6 + 8 * byteAt b 41)) = .limit q) ∨
    (b.length ≥ 40 + v6PacketPayloadLength b ∧
      ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) ∧
      Limited cfg (v6PacketPayloadLength b) (v6PayloadLength b) most (v6NextHeader b) true 40
        (v6Payload b) q))

end Ipv6Walk
