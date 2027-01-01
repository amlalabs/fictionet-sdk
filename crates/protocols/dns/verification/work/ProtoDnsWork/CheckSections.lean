import DnsEncCheckLoop
import FictionetProtoDnsCounted.dns_message_check_questions_loop
import FictionetProtoDnsCounted.dns_message_check_records_loop
import FictionetProtoDnsCounted.dns_message_Message_emitter
import ProtoDnsWork.CheckRecord

/-! # The work to check the sections of a message before it is written

What the spec writes for a section pays for checking it. -/

open Aeneas Aeneas.Std Result Counted DnsEncAccept

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem next_of_drop {α : Type} {entries : Slice α} {i : Nat} {entry : α} {rest : List α} (left : entries.val.drop i = entry :: rest) :
    core.slice.iter.IteratorSliceIter.next ⟨entries, i⟩ = ok (some entry, ⟨entries, i + 1⟩) ∧ entries.val.drop (i + 1) = rest := by
  have inside : i < entries.val.length := by
    by_contra over
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt over)] at left
  rw [List.drop_eq_getElem_cons inside, List.cons.injEq] at left
  exact ⟨left.1 ▸ DnsEncCheck.next_some_l entries i inside, left.2⟩

variable {bytes : Slice U8}

theorem dns_message.check_records_loop.gives (most : bytes.length + 65600 ≤ Usize.max) {records : Slice dns_message.Record}
    («section» : dns_message.Section) (chains : dns_message.Chains) {entries : List Dns.AdditionalRecord} {left : List dns_message.Record}
    (means : List.Forall₂ (AMean bytes) left entries) (i : Nat)
    (drop : records.val.drop i = left) (seen : dns_message.Seen) (valid : core.result.Result Unit dns_message.Error) :
    Gives (dns_message.check_records_loop ⟨records, i⟩ «section» seen bytes chains valid) fun answer c =>
      answer.2.2 = chains ∧ c ≤ 16 * (entries.flatMap Dns.Encode.additional).length := by
  induction means generalizing i seen valid with
  | nil =>
    rw [check_records_loop]
    refine .run (DnsEncCheck.next_none_l records i (by simpa using drop)) (.pure ?_)
    simp
  | @cons _ entry _ _ mean _ ih =>
    obtain ⟨found, drop⟩ := next_of_drop drop
    have check := fun seen => dns_message.check_record.gives mean most «section» seen chains
    have loop := fun seen valid chains' (same : chains' = chains) => same ▸ ih (i + 1) drop seen valid
    have written : 0 < (Dns.Encode.additional entry).length := by
      cases entry <;> simp [Dns.Encode.additional, Dns.Encode.rr, Dns.Encode.opt, Dns.beBytes]
    rw [check_records_loop, List.flatMap_cons, List.length_append]
    refine .run found ?_
    gives_walk
    · exact (loop _ _ _ (by grind)).mono (by grind)
    · grind

theorem dns_message.check_records.gives (most : bytes.length + 65600 ≤ Usize.max) {records : Slice dns_message.Record}
    («section» : dns_message.Section) (chains : dns_message.Chains) {entries : List Dns.AdditionalRecord}
    (means : List.Forall₂ (AMean bytes) records.val entries) (seen : dns_message.Seen) :
    Gives (dns_message.check_records records «section» seen bytes chains) fun answer c =>
      answer.2.2 = chains ∧ c ≤ 16 * (entries.flatMap Dns.Encode.additional).length + 1 := by
  have loop := dns_message.check_records_loop.gives most «section» chains means 0 rfl seen (.Ok ())
  unfold dns_message.check_records
  refine .after .tick fun _ _ _ => .run (DnsEncCheck.into_iter_l records) (loop.mono ?_)
  grind

theorem dns_message.check_questions_loop.gives {questions : Slice dns_message.Question} (chains : dns_message.Chains)
    {entries : List Dns.Question} {left : List dns_message.Question} (means : List.Forall₂ (QMean bytes) left entries) (i : Nat)
    (drop : questions.val.drop i = left) (valid : core.result.Result Unit dns_message.Error) :
    Gives (dns_message.check_questions_loop ⟨questions, i⟩ bytes chains valid) fun answer c =>
      answer.2 = chains ∧ c ≤ 16 * (entries.flatMap Dns.Encode.question).length := by
  induction means generalizing i valid with
  | nil =>
    rw [check_questions_loop]
    refine .run (DnsEncCheck.next_none_l questions i (by simpa using drop)) (.pure ?_)
    simp
  | @cons question entry _ _ mean _ ih =>
    obtain ⟨found, drop⟩ := next_of_drop drop
    obtain ⟨inside, ⟨_, read⟩, -⟩ := mean
    obtain ⟨size, sized, expanded⟩ := DnsEncName.expand_field_flat question.name bytes chains read inside
    obtain ⟨_, long⟩ := flat_length read inside
    have paid : (Dns.Encode.question entry).length = size.val + 4 := by
      simp [Dns.Encode.question, Dns.Wire.length_flat, sized, Dns.beBytes]
    have owner := (dns_message.expand_field.gives question.name bytes chains).known (fun _ => dns_message.expand_field.erase ..) expanded
    have loop := fun valid chains' (same : chains' = chains) => same ▸ ih (i + 1) drop valid
    rw [check_questions_loop, List.flatMap_cons, List.length_append]
    refine .run found ?_
    gives_walk
    · exact (loop _ _ (by grind)).mono (by grind)
    · grind

theorem dns_message.check_questions.gives {questions : Slice dns_message.Question} (chains : dns_message.Chains) {entries : List Dns.Question}
    (means : List.Forall₂ (QMean bytes) questions.val entries) :
    Gives (dns_message.check_questions questions bytes chains) fun answer c =>
      answer.2 = chains ∧ c ≤ 16 * (entries.flatMap Dns.Encode.question).length + 1 := by
  have loop := dns_message.check_questions_loop.gives chains means 0 rfl (.Ok ())
  unfold dns_message.check_questions
  refine .after .tick fun _ _ _ => .run (DnsEncCheck.into_iter_l questions) (loop.mono ?_)
  grind

/-- A message starts with no chains, so that none is built. -/
theorem dns_message.Chains.build.none_work (chains : dns_message.Chains) : Bounded (dns_message.Chains.build chains bytes 0#usize) 2 := by
  refine Gives.bounded ?_
  unfold dns_message.Chains.build dns_message.Chains.extend
  gives_walk
  all_goals scalar_tac

/-- What the spec writes for the message pays for checking it. -/
theorem dns_message.Message.emitter.work {msg : dns_message.Message} {m : Dns.Message} (most : bytes.length + 65600 ≤ Usize.max)
    (means : Mean msg bytes m) (accepted : accepts msg bytes = true) (scratch : dns_message.Scratch) :
    Bounded (dns_message.Message.emitter msg bytes scratch) (16 * (Dns.Encode.message m).length + 50) := by
  obtain ⟨answered, authorized, -⟩ := accepts_recs msg bytes accepted
  obtain ⟨-, questions, answers, authorities, additionals⟩ := means
  have steps {α : Type} {good : α → Prop} {K : Nat} {t : C α} (gives : Gives t fun a c => good a ∧ c ≤ K) : Bounded t K :=
      (gives.mono fun _ _ is => is.2).bounded
  have questions := fun chains => steps (dns_message.check_questions.gives chains questions)
  have answers := fun chains seen =>
    steps (dns_message.check_records.gives most .Answer chains (amean_of_rmean bytes answers fun r is => (answered r is).2) seen)
  have authorities := fun chains seen =>
    steps (dns_message.check_records.gives most .Authority chains (amean_of_rmean bytes authorities fun r is => (authorized r is).2) seen)
  have additionals := fun chains seen => steps (dns_message.check_records.gives most .Additional chains additionals seen)
  simp only [map_rr_flat] at answers authorities
  have parts : (Dns.Encode.message m).length = 12 + (m.question.flatMap Dns.Encode.question).length + (m.answer.flatMap Dns.Encode.rr).length +
      (m.authority.flatMap Dns.Encode.rr).length + (m.additional.flatMap Dns.Encode.additional).length := by
    simp only [Dns.Encode.message, List.length_append]
    simp [Dns.Encode.header, Dns.beBytes]
  clear steps
  have none' := dns_message.Chains.build.none_work (bytes := bytes) scratch.chains
  unfold dns_message.Message.emitter
  bound_walk
  all_goals
    try simp only [dns_message.section_count.cost, dns_message.Header.new.cost, dns_message.check_opcode.cost, dns_message.Seen.new.cost,
      dns_message.check_rcode.cost, dns_message.Pieces.new.cost]
    omega

end fictionet_proto_dns.Counted
