import LinkRfcNotation
import LinkNdOptionInverse

/-! # Row Link.Nd.RedirectQuote: a Redirected Header quotes a prefix of the triggering packet (RFC 4861 sections 4.6.3 and 8.2)

One theorem: `PutOption::new`, on every option and buffer, against this
rule of `rfc/link`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec
open LinkRfc

namespace LinkRows

/-- The option encoder against the Redirected Header rule of RFC 4861
sections 4.6.3 and 8.2 (`Link.Nd.RedirectQuote`), on every option: when
`PutOption::new` accepts a Redirected Header of the octets `q` (the span
`s` of `bytes`), the option its emitter writes is a Redirected Header, and
it quotes the first `n` octets of a packet `trigger` exactly when those
are the first `n` octets of `q` and `n` octets pad to the option's Length
as `q` does; so it quotes every packet `q` is a prefix of, with `n` the
length of `q`. Every other option is not a Redirected Header. When it
refuses a Redirected Header whose span lies in `bytes`, no option a sender
may send quotes `q`. It never refuses a link-layer address or MTU option.
Which octets to quote is the caller's choice. -/
theorem nd_option_redirect_quote_rfc (option : ndp.NdOption) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new option bytes = ok r ∧
      match r with
      | .Ok e => ∃ o : Link.Nd.RawOption,
          writes⟦ndp.PutOption.Insts.Fictionet_codecEmitEmit, e,
            (Link.Nd.RawOption.bytes o).map Link.toWire⟧ ∧
          match option with
          | .RedirectedHeader s =>
            o.type = Link.Nd.optRedirectedHeader ∧
            ∀ (trigger : Link.Bytes) (n : Nat),
              Link.Nd.RedirectQuote o trigger n ↔
                n ≤ trigger.length ∧ span⟦s, bytes⟧.take n = trigger.take n ∧
                  (8 + span⟦s, bytes⟧.length) / 8 = (8 + n + 7) / 8
          | _ => o.type ≠ Link.Nd.optRedirectedHeader
      | .Err _ =>
          match option with
          | .RedirectedHeader s => s.start.val ≤ s.end.val → s.end.val ≤ bytes.val.length →
              ∀ o, Link.Nd.optionSenderOk o →
                Link.Nd.interpret o ≠ .redirectedHeader span⟦s, bytes⟧
          | .SourceLinkLayer _ | .TargetLinkLayer _ | .Mtu _ => False
          | _ => True := by
  obtain ⟨r, hr, hm⟩ := LinkRfc.nd_put_option_rfc option bytes
  refine ⟨r, hr, ?_⟩
  cases r with
  | Err _ => cases option <;> first | exact hm | trivial
  | Ok e =>
    obtain ⟨o, hw, hmeet⟩ := hm
    refine ⟨o, hw, ?_⟩
    cases option with
    | SourceLinkLayer mac =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.source_inverse o _ hi).1
      show o.type ≠ Link.Nd.optRedirectedHeader
      rw [ht]; decide
    | TargetLinkLayer mac =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.target_inverse o _ hi).1
      show o.type ≠ Link.Nd.optRedirectedHeader
      rw [ht]; decide
    | PrefixInformation p =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := LinkNdOptionInverse.prefix_type o _ hi
      show o.type ≠ Link.Nd.optRedirectedHeader
      rw [ht]; decide
    | RedirectedHeader sp =>
      obtain ⟨hok, hi⟩ := hmeet
      obtain ⟨ht, hb, hlen⟩ := LinkNdOptionInverse.redirect_fields o _ hok hi
      have hl : o.len = (8 + span⟦sp, bytes⟧.length) / 8 := by omega
      refine ⟨ht, fun trigger n => ?_⟩
      unfold Link.Nd.RedirectQuote
      rw [hb, hl]
    | Mtu m =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := LinkNdOptionInverse.mtu_type o _ hi
      show o.type ≠ Link.Nd.optRedirectedHeader
      rw [ht]; decide
    | Unknown kind sp =>
      obtain ⟨-, hi⟩ := hmeet
      obtain ⟨ht, hk⟩ := LinkNdOptionInverse.unknown_type o _ _ hi
      show o.type ≠ Link.Nd.optRedirectedHeader
      rw [ht]
      simp only [Link.Nd.optRedirectedHeader]
      omega

end LinkRows
