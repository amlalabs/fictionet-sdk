import LinkNdKinds
import FictionetProtoLink.Groups.ndp_received_option
import Library
import LinkNdPrefixFacts

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkNdPrefix

/-- Every valid prefix is delivered with exactly the RFC prefix meaning;
the other advertised fields retain their parsed values. -/
theorem received_prefix_refines (header : ndp.Header) (info : ndp.PrefixInformation)
    (valid : info.prefix_len.val ≤ 128) :
    ∃ value, ndp.received_option header (.PrefixInformation info) =
        ok (.Ok (.PrefixInformation { info with «prefix» := value })) ∧
      LinkWire.ip6 value.val =
        Link.Nd.maskPrefix (LinkWire.ip6 info.prefix.val) info.prefix_len.val := by
  have notLarge : ¬ info.prefix_len > 128#u8 := by scalar_tac
  by_cases zero : info.prefix_len = 0#u8
  · refine ⟨0#u128, ?_, ?_⟩
    · simp [ndp.received_option, zero]
    · have number : info.prefix_len.val = 0 := by scalar_tac
      rw [number]
      change LinkWire.ip6 0 = _
      simpa [Nat.shiftLeft_eq] using
        (LinkNdPrefixFacts.maskPrefix_ip6 info.prefix.val 0 (by decide)).symm
  · by_cases full : info.prefix_len.val = 128
    · refine ⟨info.prefix, ?_, ?_⟩
      · have notSmall : ¬ info.prefix_len < 128#u8 := by scalar_tac
        simp [ndp.received_option, notLarge, zero, notSmall]
      · rw [full]
        have bound : info.prefix.val < 2 ^ 128 := by scalar_tac
        simpa [Nat.shiftLeft_eq, Nat.mod_eq_of_lt bound] using
          (LinkNdPrefixFacts.maskPrefix_ip6 info.prefix.val 128 (by decide)).symm
    · have small : info.prefix_len < 128#u8 := by scalar_tac
      have converted : (core.convert.num.FromU32U8.from info.prefix_len).val =
          info.prefix_len.val := core.convert.num.FromU32U8.from_val_eq _
      have nonzero : info.prefix_len.val ≠ 0 := by scalar_tac
      obtain ⟨amount, subtraction, amountMeaning⟩ := Library.ok_of_spec
        (U32.sub_spec (x := 128#u32)
          (y := core.convert.num.FromU32U8.from info.prefix_len) (by scalar_tac))
      have amountValue : amount.val = 128 - info.prefix_len.val := by
        have literal : (128#u32).val = 128 := rfl
        simpa only [converted, literal] using amountMeaning.1
      have shiftBound : amount.val < 128 := by scalar_tac
      obtain ⟨mask, shifted, meaning⟩ := Library.ok_of_spec
        (U128.ShiftLeft_spec core.num.U128.MAX amount shiftBound)
      refine ⟨info.prefix &&& mask, ?_, ?_⟩
      · simp [ndp.received_option, notLarge, zero, small, lift, subtraction, shifted]
      · rw [UScalar.val_and, meaning.1, amountValue]
        have maximum : core.num.U128.MAX.val = 2 ^ 128 - 1 := rfl
        have width : U128.size = 2 ^ 128 := by scalar_tac
        rw [maximum, width]
        exact (LinkNdPrefixFacts.maskPrefix_ip6 info.prefix.val info.prefix_len.val valid).symm

/-- Interpreting a framed option always returns normally, including
malformed prefixes and both endpoint prefix lengths. -/
theorem received_option_total (header : ndp.Header) (option : ndp.NdOption) :
    ∃ result, ndp.received_option header option = ok result := by
  cases option <;> try exact ⟨_, rfl⟩
  rename_i info
  by_cases valid : info.prefix_len.val ≤ 128
  · obtain ⟨value, call, _⟩ := received_prefix_refines header info valid
    exact ⟨_, call⟩
  · have large : info.prefix_len > 128#u8 := by scalar_tac
    simp only [ndp.received_option, large, ↓reduceIte]
    rw [LinkNdOptions.uses_option_spec]
    simp only [bind_ok]
    split <;> exact ⟨_, rfl⟩

/-- A Prefix Information option whose Prefix Length exceeds 128 is
malformed under RFC 4861 section 4.6.2. Its use by an RA permits discard. -/
theorem malformed_prefix_rejected (info : ndp.PrefixInformation)
    (hop : U8) (managed other : Bool) (lifetime : U16) (reachable retrans : U32)
    (invalid : 128 < info.prefix_len.val) :
    ndp.received_option
      (.RouterAdvertisement hop managed other lifetime reachable retrans)
      (.PrefixInformation info) = ok (.Err .OptionLength) := by
  have large : info.prefix_len > 128#u8 := by scalar_tac
  simp [ndp.received_option, large, LinkNdOptions.uses_option_spec,
    LinkNdOptions.headerKind, Link.Nd.Kind.uses, Link.Nd.optPrefixInfo,
    ndp.option.PREFIX_INFORMATION]

#print axioms received_option_total
#print axioms malformed_prefix_rejected
#print axioms received_prefix_refines

end LinkNdPrefix
