import Ip.Spec.WireSpec

/-! # IPv6 options header count and padding limits (RFC 8504 5.3, RFC 4942 2.1.9.5)

Plain predicates over parsed `Ipv6Option` lists and extension-header chains:
at most `maxOptions` non-padding options per Hop-by-Hop or Destination Options
header, at most 7 consecutive octets of `Pad1`/`PadN` padding, and all-zero
`PadN` data octets (matching Linux `ip6_parse_tlv`). -/

section

namespace FictionetSpec.Ip

/-- Count of non-padding options (neither Pad1 nor PadN) in an options header. -/
def nonPaddingCount : List Ipv6Option → Nat
  | [] => 0
  | .pad1 :: rest => nonPaddingCount rest
  | .padN _ :: rest => nonPaddingCount rest
  | _ :: rest => 1 + nonPaddingCount rest

/-- Longest consecutive run of padding octets (`pad1` = 1, `padN d` = `2 + d.length`)
in an options header, starting from an accumulated run of `cur` octets. -/
def maxPaddingRunFrom (cur : Nat) : List Ipv6Option → Nat
  | [] => cur
  | .pad1 :: rest => max (cur + 1) (maxPaddingRunFrom (cur + 1) rest)
  | .padN d :: rest => max (cur + 2 + d.length) (maxPaddingRunFrom (cur + 2 + d.length) rest)
  | _ :: rest => max cur (maxPaddingRunFrom 0 rest)

/-- Longest consecutive run of padding octets in an options header. -/
def maxPaddingRun (opts : List Ipv6Option) : Nat := maxPaddingRunFrom 0 opts

/-- Every PadN option in an options header carries all-zero data octets. -/
def padNAllZero : List Ipv6Option → Prop
  | [] => True
  | .padN d :: rest => (∀ b ∈ d, b = 0) ∧ padNAllZero rest
  | _ :: rest => padNAllZero rest

/-- An options header meets the receive limits (RFC 8504 5.3, RFC 4942 2.1.9.5,
Linux `ip6_parse_tlv`): at most `maxOptions` non-padding options, at most 7
consecutive octets of padding, and all-zero PadN data. -/
def OptionsWithinLimit (maxOptions : Nat) (opts : List Ipv6Option) : Prop :=
  nonPaddingCount opts ≤ maxOptions ∧ maxPaddingRun opts ≤ 7 ∧ padNAllZero opts

/-- Every Hop-by-Hop and Destination Options header in an extension-header chain
meets `OptionsWithinLimit maxOptions`. -/
def ExtsWithinLimit (maxOptions : Nat) (exts : List Ipv6ExtEntry) : Prop :=
  ∀ e ∈ exts, match e.ext with
    | .hopByHop opts => OptionsWithinLimit maxOptions opts
    | .destination opts => OptionsWithinLimit maxOptions opts
    | _ => True

/-- The byte offset where the early Hop-by-Hop header breaks the receive option
limits (before any earlier ordinary option error), when `Payload Length = 0`
and `Next Header = 0`. -/
def v6EarlyHbhLimit (cfg : Ipv6Config) (maxOptions : Nat) (b : Bytes) : Option Nat :=
  if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ b.length ≥ 48 + 8 * byteAt b 41 then
    let area := slice b 42 (6 + 8 * byteAt b 41)
    match optionLimitStop maxOptions 42 0 0 area with
    | some at' => if optionErrorBefore at' (walkOptions cfg true 40 0 42 area).stop then none else some at'
    | none => none
  else none

/-- The byte offset where the extension-header chain first breaks the receive
option limits (`optionLimitStop`) before any ordinary walk error, or `none`. -/
def walkChainOptionLimit (cfg : Ipv6Config) (maxOptions : Nat)
    (pl nh _nhPos : Nat) (fromIpv6Header : Bool) (pos : Nat) (l : Bytes) (basePayloadLength : Nat) : Option Nat :=
  if nh = nhNoNext then none
  else if nh = nhHopByHop ∧ ¬ fromIpv6Header then none
  else if nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting then
    if l.length < 2 then none
    else
      let size := 8 + 8 * byteAt l 1
      if _h : size ≤ l.length then
        let n := byteAt l 0; let content := slice l 2 (size - 2); let rest := l.drop size
        if nh = nhRouting then
          if byteAt content 1 ≠ 0 then none
          else walkChainOptionLimit cfg maxOptions pl n pos false (pos + size) rest basePayloadLength
        else
          let walked := walkOptions cfg (nh = nhHopByHop) pos basePayloadLength (pos + 2) content
          match optionLimitStop maxOptions (pos + 2) 0 0 content with
          | some at' => if optionErrorBefore at' walked.stop then none else some at'
          | none => match walked.stop with
            | some _ => none
            | none => walkChainOptionLimit cfg maxOptions pl n pos false (pos + size) rest basePayloadLength
      else none
  else if nh = nhFragment then
    if pl > 65535 then none
    else if _h : l.length < 8 then none
    else
      let n := byteAt l 0; let offset := be16 l 2 / 8; let more := be16 l 2 % 2 = 1
      if offset = 0 ∧ n = nhHopByHop then none
      else if offset = 0 ∧ ¬ more then walkChainOptionLimit cfg maxOptions pl n pos false (pos + 8) (l.drop 8) basePayloadLength
      else none
  else none
termination_by l.length
decreasing_by all_goals (simp [List.length_drop]; omega)

/-- The byte offset where packet `b` first breaks the receive option limits
(`maxOptions` non-padding options, 7 consecutive padding octets, or nonzero
PadN data) before any earlier RFC 8200 / 2675 / 2711 header error. -/
def ipv6OptionLimitAt (cfg : Ipv6Config) (maxOptions : Nat) (b : Bytes) : Option Nat :=
  if b.length < 40 ∨ v6Version b ≠ 6 then none
  else match v6EarlyHbhLimit cfg maxOptions b with
  | some at' => some at'
  | none =>
    if v6EarlyHbhError cfg b ≠ none ∨ b.length < 40 + v6PacketPayloadLength b then none
    else if v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none then
      if b.length < 42 ∨ b.length < 48 + 8 * byteAt b 41 then none
      else
        let area := slice b 42 (6 + 8 * byteAt b 41)
        match optionLimitStop maxOptions 42 0 0 area with
        | some at' => if optionErrorBefore at' (walkOptions cfg true 40 0 42 area).stop then none else some at'
        | none => none
    else walkChainOptionLimit cfg maxOptions (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b) (v6PayloadLength b)

/-- Why an IPv6 receiver rejects a packet: an RFC 8200 / 2675 / 2711 / 4302 /
4303 / 7112 header error (`Ipv6Error`) or a receive option-limit violation
(`ipv6OptionLimitAt`: more than 8 non-padding options, more than 7 consecutive
padding octets, or nonzero PadN data; Linux `net/ipv6/exthdrs.c`
`ip6_parse_tlv`, `include/net/ipv6.h` `IP6_DEFAULT_MAX_HBH_OPTS_CNT` /
`IP6_DEFAULT_MAX_DST_OPTS_CNT`, RFC 8504 5.3, RFC 4942 2.1.9.5). -/
inductive Ipv6ReceiveError where
  | rfc (e : Ipv6Error)
  | optionLimit (ptr : Nat)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8200 3:
  Hop Limit           8-bit unsigned integer.  Decremented by 1 by
                      each node that forwards the packet.  When
                      forwarding, the packet is discarded if Hop
                      Limit was zero when received or is decremented
                      to zero.  A node that is the destination of a
                      packet should not discard a packet with Hop
                      Limit equal to zero; it should process the
                      packet normally.
-/
/-- A destination node's receiver for packets addressed to it. "A node that is the
destination of a packet should not discard a packet with Hop Limit equal to zero;
it should process the packet normally" (RFC 8200 3): Hop Limit plays no part.
Every must-reject packet and every packet breaking the receive option limits
(`ipv6OptionLimitAt cfg 8 b ≠ none`: more than 8 non-padding options per
options header, more than 7 consecutive padding octets, or nonzero PadN data;
Linux `net/ipv6/exthdrs.c` `ip6_parse_tlv`, `include/net/ipv6.h`, RFC 8504 5.3,
RFC 4942 2.1.9.5) is rejected; every valid packet within those limits is
accepted with its meaning. -/
structure Ipv6ReceiverContract (cfg : Ipv6Config) (dec : Bytes → Except Ipv6ReceiveError Ipv6Packet) : Prop where
  rejects_for_real_errors : ∀ b e, dec b = .error e →
    match e with
    | .rfc err => Ipv6HasError cfg b err
    | .optionLimit ptr => ipv6OptionLimitAt cfg 8 b = some ptr
  rejects_when_required : ∀ b, Ipv6MustReject cfg b ∨ ipv6OptionLimitAt cfg 8 b ≠ none → ∃ e, dec b = .error e
  accepts_with_meaning : ∀ b p, dec b = .ok p → ipv6Meaning cfg b = some p ∧ ipv6OptionLimitAt cfg 8 b = none
  accepts_valid : ∀ b, Ipv6Valid cfg b → ipv6OptionLimitAt cfg 8 b = none → ∃ p, dec b = .ok p

end FictionetSpec.Ip

end
