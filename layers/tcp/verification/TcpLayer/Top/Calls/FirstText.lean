import TcpLayer.Inv.TopInv.TcpTopRel
import TcpProtoSpec.SendStream

/-! # The first text a connection sends

`first_text`: a log that sent any text has a segment that starts at the octet after our SYN, with an ACK and no RST, and its text
is the start of what the application gave SEND (RFC 9293 3.4: "the first data octet immediately following the header is the
lowest numbered"). -/

open TcpProtoSpec TcpProtoSpec.SendStream TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry Message)} {iss : UInt32}

/-- The first segment with text that was never sent before. -/
private theorem first_new (some_ : sentNew a tr ≠ 0) : ∃ before x more later, tr = before ++ .sent x more :: later ∧
    sentNew a before = 0 ∧ newOctets a (proj before) x.seg ≠ 0 := by
  induction tr using List.reverseRecOn with
  | nil => exact absurd rfl some_
  | append_singleton tr e ih =>
    by_cases old : sentNew a tr = 0
    · rw [sentNew_snoc, old, Nat.zero_add] at some_
      cases e with
      | sent x more => exact ⟨tr, x, more, [], rfl, old, some_⟩
      | _ => exact absurd rfl some_
    · obtain ⟨before, x, more, later, rfl, first⟩ := ih old
      exact ⟨before, x, more, later ++ [e], by simp, first⟩

/-- A segment that starts no later than SND.NXT and has text there starts at SND.NXT. -/
private theorem starts_at_next {seq nxt : UInt32} {n : Nat} (le : le32 seq nxt = true)
    (inside : inRange32 nxt n seq = true) (short : n < 2 ^ 31) : seq = nxt := by
  have h1 := seq.toNat_lt
  have h2 := nxt.toNat_lt
  simp only [le32, lt32_toNat, inRange32_toNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ← UInt32.toNat_inj, UInt32.toNat_sub] at *
  omega

/-- **The first text of a connection**, once its SYN has gone without text. -/
theorem first_text (shape : ShapeOk tr) (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (data : SendDataOk a tr)
    (bare : ∀ s ∈ ourSyns (proj tr), s.data = []) (selected : (sndState a (proj tr)).iss = some iss)
    (some_ : sentNew a tr ≠ 0) : ∃ before x more later, tr = before ++ .sent x more :: later ∧
      sentNew a (before ++ [.sent x more]) ≠ 0 ∧ x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.syn = false ∧
      x.seg.header.flags.ack = true ∧ x.seg.header.flags.rst = false ∧ x.seg.data ≠ [] ∧ x.seg.data <+: sendStream tr := by
  obtain ⟨before, x, more, later, rfl, none_, new⟩ := first_new some_
  have sends : sentNew a (before ++ [.sent x more]) ≠ 0 := by rw [sentNew_snoc, none_, Nat.zero_add]; exact new
  have split : proj (before ++ .sent x more :: later) = proj before ++ .sent x :: proj later := by
    rw [SendStream.proj_append]; rfl
  rw [split] at events bare selected
  have event := events _ (Uniq.mem_withPrefix_split _ _ _)
  have inside : x ∈ txs (proj before ++ .sent x :: proj later) := List.mem_filterMap.mpr ⟨.sent x, by simp, rfl⟩
  have place : (before, .sent x more) ∈ prefixes (before ++ .sent x more :: later) := by
    rw [List.append_cons]
    exact SendStream.prefixes_append _ _ (EndpointSatisfiable.mem_prefixes_last _ _)
  unfold newOctets at new
  split at new
  case isFalse => exact absurd rfl new
  case isTrue stream =>
  have text : x.seg.data ≠ [] := by rintro is; simp [is] at new
  obtain ⟨rst, alive⟩ : x.seg.header.flags.rst = false ∧ keepAliveForm (sndState a (proj before)) x.seg = false := by
    simpa [streamSend] using stream
  have syn : x.seg.header.flags.syn = false := by
    by_contra is
    exact text (bare x.seg (List.mem_filter.mpr ⟨List.mem_map_of_mem inside, by simpa [Segment.isSyn] using is⟩))
  have rules := event.sent_rules
  obtain ⟨sequence, -, -, -, -, -, past, -⟩ := rules
  obtain ⟨-, ack, le, -⟩ := past syn rst
  rcases seqState (fun _ _ => True) before (fun e there => shape e (List.mem_append_left _ there))
      (fun pe there => events pe (withPrefix_append_mem there)) (fun pe _ => by cases pe.2 <;> simp) with
    ⟨-, quiet, -⟩ | ⟨s, U, is, state⟩
  · rcases noIss_send quiet event with is | ⟨is, -⟩ | ⟨-, -, -, is, -⟩
    · exact (Bool.false_ne_true (rst.symm.trans is)).elim
    · exact (Bool.false_ne_true (syn.symm.trans is)).elim
    · exact (text is).elim
  rw [none_] at state
  have empty : sentOctets a (proj before) = [] := List.eq_nil_iff_forall_not_mem.mpr fun h there => by
    obtain ⟨_, _, _, low, -⟩ := state.octets h there
    exact Nat.not_lt_zero _ low
  have starts : x.seg.firstDataSeq = x.seg.header.seq := by simp [Segment.firstDataSeq, syn]
  have some_ := List.length_pos_of_ne_nil text
  rw [SendSequenceOk, alive, ite_eq_right Bool.false_ne_true] at sequence
  obtain ⟨-, each, -⟩ := sequence rst
  obtain ⟨fits, open_⟩ := each 0 some_
  have at_ : x.seg.header.seq = (sndState a (proj before)).nxt := by
    simp only [empty, List.find?_nil, is, reduceCtorEq, false_or, starts] at fits
    exact starts_at_next le (by simpa using fits) ((data_le event.sent_ok).trans_lt (by decide))
  have finless : ourFinSeq (proj before) = none := by
    refine Option.eq_none_iff_forall_ne_some.mpr fun f fin => ?_
    have past := open_ f fin
    simp only [starts, at_, state.nxt, state.fin f fin, fin, lt32_toNat, Bool.and_eq_true, decide_eq_true_eq] at past
    have back := sub_pos s 2 1
    simp at past back
    omega
  have next : x.seg.header.seq = iss + 1 := by
    have stays : ∀ q : List Event, (sndState a (proj before ++ q)).iss = some s := fun q => by
      induction q using List.reverseRecOn with
      | nil => simpa using is
      | append_singleton q e ih => rw [← List.append_assoc]; exact iss_stays _ e ih
    obtain rfl := Option.some.inj ((stays _).symm.trans selected)
    rw [at_, state.nxt, finless]; rfl
  have fresh (y : UInt32) : sentBefore a (proj before) y = false := by simp [sentBefore, empty]
  refine ⟨before, x, more, later, rfl, sends, next, syn, ack, rst, text, ?_⟩
  rw [SendStream.sendStream_append]
  refine List.IsPrefix.trans (List.prefix_iff_getElem?.mpr fun i low => ?_) (List.prefix_append _ _)
  have octet := data _ place stream i low (fresh _)
  simpa [none_, newIndex, fresh, low] using octet

#print axioms first_text

end TcpTop
