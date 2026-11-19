import Http2EngineSpec
import FictionetProtoPrefixInt.Groups.prefix_int_Integer_new

/-! # The HPACK integer limits the codec implements

RFC 7541 section 5.1: "Integer encodings that exceed implementation limits
-- in value or octet length -- MUST be treated as decoding errors." The spec
takes those limits as `Config.hpack`. The decoder reads every integer
(indices, string lengths, table size updates) with
`fictionet_proto_prefix_int::Integer::new`, and `codec_limits` proves, on
its Aeneas translation, that this reader's limits are `codecLimits` for
every prefix size: any value up to `u64::MAX`, in at most `MAX_BYTES` (11)
octets, the prefix octet included. The decoder obligations
(`Obligations.read`, `Obligations.decoderReceive`) are stated with
`codecLimits` where they are discharged; the constructor theorems
(`Http2EngineStarts`) hold for any limits.
-/

open Aeneas Aeneas.Std Result
open Http2Spec Http2Spec.Interface

namespace Http2EngineCodec

/-- The integer limits of `Integer::new`, the same for every integer use. -/
def codecLimits : Hpack.Limits := ⟨fun _ => 2 ^ 64 - 1, fun _ => 11⟩

/-- The translated `Integer::new` keeps exactly `codecLimits`: its value
limit is `u64::MAX` and its octet limit is 11, whatever the prefix size and
whatever the integer is used for. -/
theorem codec_limits (p : Std.U8) :
    ∃ i, fictionet_proto_prefix_int.prefix_int.Integer.new p = ok i ∧
      ∀ use, i.max_value.val = codecLimits.maxValue use ∧
        i.max_octets.val = codecLimits.maxOctets use := by
  unfold fictionet_proto_prefix_int.prefix_int.Integer.new
    fictionet_proto_prefix_int.prefix_int.Integer.with_limits
    fictionet_proto_prefix_int.prefix_int.MAX_BYTES
  obtain ⟨size, hsize⟩ : ∃ size, fictionet_proto_prefix_int.prefix_int.prefix_size p = ok size := by
    unfold fictionet_proto_prefix_int.prefix_int.prefix_size
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  have nonzero : ¬ (11#usize = 0#usize) := by decide
  simp only [hsize, nonzero, ↓reduceIte]
  refine ⟨{ «prefix» := size, max_value := core.num.U64.MAX, max_octets := 11#usize,
              value := 0#u64, shift := 0#u32, octets := 0#usize,
              phase := fictionet_proto_prefix_int.prefix_int.Phase.Prefix, out := none },
    by simp, ?_⟩
  intro _
  exact ⟨rfl, rfl⟩

#print axioms codec_limits

end Http2EngineCodec
