import LinkRfcNotation
import LinkNdOptionInverse

/-! # Row Link.Nd.linkAddrOk: the address a link-layer address option carries (RFC 4861 sections 4.4, 4.5, 4.6.1; RFC 2464 section 6)

One theorem: `PutOption::new`, on every option and buffer, against this
rule of `rfc/link`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link fictionet_codec
open LinkRfc

namespace LinkRows

/-- The option encoder against the link-layer address rule
(`Link.Nd.linkAddrOk`), on every option: when `PutOption::new` accepts,
the option its emitter writes carries the address it was given, so it
meets the rule for a sender, a message kind and a cause exactly when that
address is the one the rule names. A Source Link-Layer Address must be the
sender's MAC (RFC 4861 section 4.6.1; RFC 2464 section 6); a Target
Link-Layer Address must be the sender's MAC in a Neighbor Advertisement
(section 4.4) and the target's known address in a Redirect (sections 4.5,
8.2), and is free in the other messages. Every other option meets the rule
whatever the sender. `PutOption::new` never refuses a link-layer address
option. Which address to give is the caller's choice. -/
theorem nd_option_link_addr_rfc (option : ndp.NdOption) (bytes : Slice U8) :
    ∃ r, ndp.PutOption.new option bytes = ok r ∧
      match r with
      | .Ok e => ∃ o : Link.Nd.RawOption,
          writes⟦ndp.PutOption.Insts.Fictionet_codecEmitEmit, e,
            (Link.Nd.RawOption.bytes o).map Link.toWire⟧ ∧
          ∀ (s : Link.Nd.Sender) (cause : Link.Nd.Cause) (k : Link.Nd.Kind),
            Link.Nd.linkAddrOk s cause k o ↔
              match option with
              | .SourceLinkLayer mac => mac.val.map Link.ofWire = s.mac.toList
              | .TargetLinkLayer mac =>
                match k with
                | .neighborAdvertisement => mac.val.map Link.ofWire = s.mac.toList
                | .redirect =>
                  match cause with
                  | .redirects _ _ (some m) => mac.val.map Link.ofWire = m.toList
                  | _ => False
                | _ => True
              | _ => True
      | .Err _ =>
          match option with
          | .SourceLinkLayer _ | .TargetLinkLayer _ => False
          | _ => True := by
  obtain ⟨r, hr, hm⟩ := LinkRfc.nd_put_option_rfc option bytes
  refine ⟨r, hr, ?_⟩
  cases r with
  | Err _ => cases option <;> first | exact hm | trivial
  | Ok e =>
    obtain ⟨o, hw, hmeet⟩ := hm
    refine ⟨o, hw, fun s cause k => ?_⟩
    have hnot : o.type ≠ Link.Nd.optSourceLinkAddr ∧ o.type ≠ Link.Nd.optTargetLinkAddr →
        Link.Nd.linkAddrOk s cause k o := fun ⟨h1, h2⟩ =>
      ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    cases option with
    | SourceLinkLayer mac =>
      obtain ⟨-, hi⟩ := hmeet
      obtain ⟨ht, hb⟩ := LinkNdOptionInverse.source_inverse o _ hi
      simp [Link.Nd.linkAddrOk, ht, hb, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr]
    | TargetLinkLayer mac =>
      obtain ⟨-, hi⟩ := hmeet
      obtain ⟨ht, hb⟩ := LinkNdOptionInverse.target_inverse o _ hi
      simp only [Link.Nd.linkAddrOk, ht, hb, Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr,
        show ¬ (2 : Nat) = 1 by decide, false_implies, true_and, forall_const]
      cases k <;> (try rcases cause with _ | _ | _ | ⟨_, _, _ | _⟩) <;> exact Iff.rfl
    | PrefixInformation p =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := LinkNdOptionInverse.prefix_type o _ hi
      exact iff_of_true (hnot ⟨by rw [ht]; decide, by rw [ht]; decide⟩) trivial
    | RedirectedHeader sp =>
      obtain ⟨hok, hi⟩ := hmeet
      have ht := (LinkNdOptionInverse.redirect_fields o _ hok hi).1
      exact iff_of_true (hnot ⟨by rw [ht]; decide, by rw [ht]; decide⟩) trivial
    | Mtu m =>
      obtain ⟨-, hi⟩ := hmeet
      have ht := LinkNdOptionInverse.mtu_type o _ hi
      exact iff_of_true (hnot ⟨by rw [ht]; decide, by rw [ht]; decide⟩) trivial
    | Unknown kind sp =>
      obtain ⟨-, hi⟩ := hmeet
      obtain ⟨ht, hk⟩ := LinkNdOptionInverse.unknown_type o _ _ hi
      refine iff_of_true (hnot ⟨?_, ?_⟩) trivial <;>
        · rw [ht]; simp only [Link.Nd.optSourceLinkAddr, Link.Nd.optTargetLinkAddr]; omega

end LinkRows
