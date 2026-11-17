import LinkNdKinds
import FictionetProtoLink.Groups.ndp_received_option
import Library

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkNdPrefix

/-- Interpreting a framed option always returns normally, including
malformed prefixes and both endpoint prefix lengths. -/
theorem received_option_total (header : ndp.Header) (option : ndp.NdOption) :
    ∃ result, ndp.received_option header option = ok result := by
  have returns : ndp.received_option header option ⦃ _ => True ⦄ := by
    cases option <;> unfold ndp.received_option
    all_goals simp
    rename_i info
    split
    · rw [LinkNdOptions.uses_option_spec]
      simp only [bind_ok]
      split <;> simp
    · step*
      have converted : (core.convert.num.FromU32U8.from info.prefix_len).val =
          info.prefix_len.val := core.convert.num.FromU32U8.from_val_eq _
      have nonzero : info.prefix_len.val ≠ 0 := by scalar_tac
      obtain ⟨amount, subtraction, value⟩ := Library.ok_of_spec
        (U32.sub_spec (x := 128#u32)
          (y := core.convert.num.FromU32U8.from info.prefix_len) (by scalar_tac))
      have small : amount.val < 128 := by scalar_tac
      obtain ⟨mask, shifted, _⟩ := Library.ok_of_spec
        (U128.ShiftLeft_spec core.num.U128.MAX amount small)
      simp only [lift, bind_ok, subtraction, shifted, WP.spec_ok]
  obtain ⟨result, h, _⟩ := Library.ok_of_spec returns
  exact ⟨result, h⟩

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

end LinkNdPrefix
