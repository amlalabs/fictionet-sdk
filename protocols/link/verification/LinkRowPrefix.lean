import LinkRfcNotation
import LinkNdOptionInverse

/-! # Row Link.Nd.NoLinkLocalPrefix: no Prefix Information option for the link-local prefix (RFC 4861 section 4.6.2)

One theorem: `PutOption::new`, on every option and buffer, against this
rule of `rfc/link`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec
open LinkRfc

namespace LinkRows

/-- The option encoder against RFC 4861 section 4.6.2's rule that a
router not send a prefix option for the link-local prefix
(`Link.Nd.NoLinkLocalPrefix`), on every option: when `PutOption::new`
accepts, the option its emitter writes meets the rule exactly when it is
not a Prefix Information option whose Prefix Length is at least 10 and
whose prefix is link-local; every other option meets it. `PutOption::new`
never refuses a link-layer address or MTU option. Which prefixes to
advertise is the caller's choice. -/
theorem nd_option_no_link_local_prefix_rfc (option : ndp.NdOption) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new option bytes = ok r ∧
      match r with
      | .Ok e => ∃ o : Link.Nd.RawOption,
          writes⟦ndp.PutOption.Insts.Fictionet_codecEmitEmit, e,
            (Link.Nd.RawOption.bytes o).map Link.toWire⟧ ∧
          (Link.Nd.NoLinkLocalPrefix o ↔
            match option with
            | .PrefixInformation p =>
              ¬ (p.prefix_len.val ≥ 10 ∧ Link.Nd.isLinkLocal addr⟦p.prefix⟧ = true)
            | _ => True)
      | .Err _ =>
          match option with
          | .SourceLinkLayer _ | .TargetLinkLayer _ | .Mtu _ => False
          | _ => True := by
  obtain ⟨r, hr, hm⟩ := LinkRfc.nd_put_option_rfc option bytes
  refine ⟨r, hr, ?_⟩
  cases r with
  | Err _ => cases option <;> first | exact hm | trivial
  | Ok e =>
    obtain ⟨o, hw, hmeet⟩ := hm
    refine ⟨o, hw, ?_⟩
    have hnot : o.type ≠ Link.Nd.optPrefixInfo → Link.Nd.NoLinkLocalPrefix o := fun hne => by
      unfold Link.Nd.NoLinkLocalPrefix
      exact fun h => absurd h hne
    cases option with
    | SourceLinkLayer _ =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.source_inverse o _ hi).1
      exact iff_of_true (hnot (by rw [ht]; decide)) trivial
    | TargetLinkLayer _ =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.target_inverse o _ hi).1
      exact iff_of_true (hnot (by rw [ht]; decide)) trivial
    | PrefixInformation p =>
      obtain ⟨hok, hi⟩ := hmeet
      obtain ⟨ht, hb, hip⟩ := LinkNdOptionInverse.prefix_fields o _ hok hi
      have hb' : Link.byteAt o.body 0 = p.prefix_len.val := hb
      have hip' : Link.Nd.ip6At o.body 14 = addr⟦p.prefix⟧ := hip
      unfold Link.Nd.NoLinkLocalPrefix
      simp only [ht, hb', hip', true_implies, iff_self]
    | RedirectedHeader _ =>
      obtain ⟨hok, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.redirect_fields o _ hok hi).1
      exact iff_of_true (hnot (by rw [ht]; decide)) trivial
    | Mtu _ =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := LinkNdOptionInverse.mtu_type o _ hi
      exact iff_of_true (hnot (by rw [ht]; decide)) trivial
    | Unknown _ _ =>
      obtain ⟨-, hi⟩ := hmeet
      obtain ⟨ht, hk⟩ := LinkNdOptionInverse.unknown_type o _ _ hi
      exact iff_of_true (hnot (by
        rw [ht]
        intro h
        exact hk ⟨by rw [h]; decide, by rw [h]; decide⟩)) trivial

end LinkRows
