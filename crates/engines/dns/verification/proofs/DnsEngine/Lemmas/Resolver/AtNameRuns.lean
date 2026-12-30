import DnsEngine.Lemmas.Resolver.AtName

/-! # The run of `Message::at_name` -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

private theorem selects_eq (qtype kind : U16) : ∃ b, message.selects qtype kind = ok b ∧
    (b = true ↔ Dns.QuestionSelectsType qtype.val kind.val) :=
  ⟨_, rfl, by
    simp [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila,
      Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.md, Dns.RRType.mf,
      UScalar.eq_equiv, or_assoc]⟩

/-- `at_name` tells what the answers hold at the name. -/
theorem at_name_shows {msg : message.Message} {q : Question} {nm : names.Name} {n v : Dns.Name}
    {answers : List Dns.RR} (short : msg.octets.length ≤ 65535) (named : IsName nm v)
    (count : msg.answers.val = answers.length)
    (rows : ∀ (k : Nat) a, answers[k]? = some a →
      ∃ row, msg.records.val[k]? = some row ∧ IsRecord msg.octets row a) :
    ∃ found, message.Message.at_name msg nm q = ok found ∧
      ShowsAt (askedAt q n) answers v found := by
  have none_ : ShowsAt (askedAt q n) [] v .Nothing := ⟨by simp, by simp [Last]⟩
  refine over_rows (xs := answers) (Inv := fun seen => ShowsAt (askedAt q n) seen v)
    (last := msg.answers) (by simpa using count) (fun k a found i at_ place below shows_ => ?_)
    (fun found i past => ?_) none_
  swap
  · rw [message.Message.at_name_loop.eq_def, ite_eq_right (by scalar_tac)]
  obtain ⟨row, isRow, is_⟩ := rows k a at_
  have reads : Slice.index_usize msg.records i = ok row :=
    (slice_index_iff _ _ _).2 (by simpa [place] using isRow)
  obtain ⟨here, atHere, isHere⟩ := is_at_eq short is_.owner named
  obtain ⟨wanted, selects, isWanted⟩ := selects_eq q.qtype row.kind
  rw [message.Message.at_name_loop.eq_def, ite_eq_left (by scalar_tac)]
  simp only [reads, bind_ok, atHere, selects]
  have sameClass : row.class = q.qclass ↔ a.rclass = (askedAt q n).qclass := by
    rw [UScalar.eq_equiv, is_.class, Fin.ext_iff]; rfl
  have counts : (wanted && (decide (row.class = q.qclass) || decide (q.qclass = 255#u16))) = true ↔
      Selected (askedAt q n) a := by
    rw [Bool.and_eq_true, isWanted, is_.kind, and_comm]
    simp [Selected, sameClass, UScalar.eq_equiv, Dns.RRClass.any, DnsQueryWire.u16Fin, or_comm]
  have follows : ((q.qtype != 5#u16 && q.qtype != 255#u16) && decide (row.class = q.qclass) &&
      decide (row.kind = 5#u16)) = true ↔ Followed (askedAt q n) a := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, sameClass, ne_eq, UScalar.eq_equiv,
      is_.kind]
    exact ⟨fun ⟨⟨⟨notAlias, notAny⟩, cls⟩, kind⟩ => ⟨kind, cls, notAlias, notAny⟩,
      fun ⟨kind, cls, notAlias, notAny⟩ => ⟨⟨⟨notAlias, notAny⟩, cls⟩, kind⟩⟩
  by_cases atV : Dns.Name.Equiv a.name v
  swap
  · refine ⟨found, shows_.skip fun at_ => absurd at_ atV, ?_⟩
    rw [ite_eq_right (mt isHere.1 atV), bind_ok]
  rw [ite_eq_left (isHere.2 atV)]
  by_cases selected : Selected (askedAt q n) a
  · refine ⟨_, shows_.data atV selected, ?_⟩
    rw [ite_eq_left (counts.2 selected)]
    cases found <;> simp only [bind_ok]
  rw [ite_eq_right (mt counts.1 selected)]
  by_cases follow : Followed (askedAt q n) a
  swap
  · refine ⟨found, shows_.skip fun _ => ⟨selected, follow⟩, ?_⟩
    rw [ite_eq_right (mt follows.1 follow), bind_ok]
  obtain ⟨t, data, valid, _, spells⟩ := is_.target follow.kind
  obtain ⟨target, read, isTarget⟩ := name_at_spelled (msg := msg)
    (place := UScalar.cast .Usize row.data_start) valid short (by simpa using spells)
  simp only [ite_eq_left (follows.2 follow), lift, bind_ok, read]
  cases found with
  | Data => exact ⟨.Bizarre, shows_.late atV follow, bind_ok ..⟩
  | Bizarre => exact ⟨.Bizarre, Odd.more shows_, bind_ok ..⟩
  | Nothing => exact ⟨.Alias target, shows_.first atV follow data isTarget, bind_ok ..⟩
  | Alias first =>
    obtain ⟨u, isFirst, alias_⟩ := shows_
    obtain ⟨same, eq, isSame⟩ := name_eq isFirst isTarget
    refine ⟨_, alias_.second isFirst atV follow data, ?_⟩
    simp only [eq, bind_ok, ← isSame]
    cases same <;> simp

end DnsResolver
