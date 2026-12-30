import FictionetEngineDns
import Library

/-! # `responder::layout` and `Builder::layout`

`layout` answers for every `Limits`, without a panic. The lengths it gives
leave the stage 65,600 octets before the largest `usize`, which the reply
encoder's position arithmetic needs. -/

open Aeneas Aeneas.Std Result WP fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder

/-- `need` is what `limits` ask for: a stage for twice the octets, two names of 255
octets per reply record, the question's name and the OPT record. -/
structure LaidOut (limits : responder.Limits) (need : responder.Layout) : Prop where
  records_least : 1 ≤ limits.reply_records.val
  records_most : limits.reply_records.val ≤ 65535
  zones : need.zones = limits.zones
  records : need.records = limits.records
  blocked : need.blocked = limits.blocked
  octets : need.octets = limits.octets
  stage : need.stage.val = limits.octets.val * 2 + limits.reply_records.val * 2 * 255 + 271
  sections : need.sections.val = limits.reply_records.val + 1
  headroom : need.stage.val + 65600 ≤ Usize.max

@[step] theorem STAGE_FIXED_spec : responder.STAGE_FIXED ⦃ n => n.val = 271 ⦄ := by
  unfold responder.STAGE_FIXED responder.names.NAME_MAX
  step*

@[step] theorem OCTETS_MOST_spec :
    responder.OCTETS_MOST ⦃ n => n.val * 2 + 65535 * 2 * 255 + 271 + 65600 ≤ Usize.max ∧
      Usize.max ≤ n.val * 2 + 65535 * 2 * 255 + 271 + 65601 ⦄ := by
  unfold responder.OCTETS_MOST responder.STAGE_HEADROOM responder.REPLY_RECORDS_MOST
    responder.names.NAME_MAX
  step*
  omega

@[step] theorem layout_spec (limits : responder.Limits) :
    responder.layout limits ⦃ r => ∀ need, r = .Ok need → LaidOut limits need ⦄ := by
  unfold responder.layout responder.REPLY_RECORDS_MOST responder.names.NAME_MAX
  step*
  rintro need ⟨rfl⟩
  constructor <;> grind

/-- `Builder::layout` answers for every builder. -/
@[step] theorem builder_layout_spec {A : Type} (b : responder.builder.Builder A) :
    responder.builder.Builder.layout b ⦃ r => ∀ need, r = .Ok need →
      512 ≤ b.config.udp_payload.val ∧ LaidOut b.limits need ⦄ := by
  unfold responder.builder.Builder.layout responder.builder.UDP_LEAST
  step*

/-- `limits` that a server can be made for. -/
structure Fits (limits : responder.Limits) : Prop where
  records_least : 1 ≤ limits.reply_records.val
  records_most : limits.reply_records.val ≤ 65535
  octets : limits.octets.val * 2 + 65535 * 2 * 255 + 271 + 65600 ≤ Usize.max

theorem layout_takes (limits : responder.Limits) (fits : Fits limits) : responder.layout limits ⦃ r => ∃ need, r = .Ok need ⦄ := by
  obtain ⟨least, most, octets⟩ := fits
  unfold responder.layout responder.REPLY_RECORDS_MOST responder.names.NAME_MAX
  step*

theorem builder_layout_takes {A : Type} (b : responder.builder.Builder A) (payload : 512 ≤ b.config.udp_payload.val)
    (reply : 512 ≤ b.config.udp_reply_bytes.val) (fits : Fits b.limits) :
    ∃ need, responder.builder.Builder.layout b = ok (.Ok need) ∧ LaidOut b.limits need := by
  obtain ⟨_, run, need, rfl⟩ := Library.ok_of_spec (layout_takes b.limits fits)
  have laid := layout_spec b.limits
  rw [run, Std.WP.spec_ok] at laid
  refine ⟨need, ?_, laid need rfl⟩
  unfold responder.builder.Builder.layout responder.builder.UDP_LEAST
  simp [run, show ¬ b.config.udp_payload < 512#u16 by scalar_tac, show ¬ b.config.udp_reply_bytes < 512#u16 by scalar_tac]

end DnsEffect.Responder
