import LinkNdInitial

open Aeneas Aeneas.Std Result fictionet_proto_link

namespace LinkNdControl

theorem full_spec {R : Type} (inst : ndp.ReceiverView R) (s : ndp.Message R) :
    ndp.Message.Insts.Fictionet_codecParseBytewise.full inst s =
      ok (s.done || s.out.isSome) := by
  cases h : s.done <;>
    simp only [ndp.Message.Insts.Fictionet_codecParseBytewise.full,
      h, Bool.false_eq_true, ↓reduceIte, Library.option_is_some,
      Bool.false_or, Bool.true_or]

/-- A buffered event is delivered before the final end event. -/
def takeOutput {R : Type} (s : ndp.Message R) :
    Option (core.result.Result (fictionet_codec.parse.Fed ndp.Event) ndp.Error) × ndp.Message R :=
  match s.out with
  | some event => (some event, { s with out := none })
  | none => if s.ended then
      (some (.Ok (.Last .End)), { s with out := none, ended := false })
    else (none, { s with out := none })

theorem next_spec {R : Type} (inst : ndp.ReceiverView R) (s : ndp.Message R) :
    ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next inst s = ok (takeOutput s) := by
  unfold ndp.Message.Insts.Fictionet_codecMachineSourceResultFedEventError.next
  simp only [Library.option_take]
  cases h : s.out <;> simp only [h, takeOutput]
  · cases s.ended <;> rfl
  · rfl

theorem reset_spec {R : Type} (inst : ndp.ReceiverView R) (s : ndp.Message R) :
    ∃ next, ndp.Message.Insts.Fictionet_codecParseParseEventError.reset inst s = ok next ∧
      LinkNdInitial.Ready s.envelope s.receiver next s.sending := by
  obtain ⟨sum, call, valid⟩ := LinkNdChecksum.checksum_spec s.envelope
  refine ⟨{ s with
      sum := sum, total := 0#usize, header := .RouterSolicitation,
      fixed := .Start, header_done := false, option := .Mtu 0#u32,
      option_have := 0#usize, option_size := 0#usize, option_start := 0#usize,
      option_fields := .Ignore,
      out := none, done := false, ended := false }, ?_, ?_⟩
  · simp only [ndp.Message.Insts.Fictionet_codecParseParseEventError.reset, call, bind_ok]
  · exact ⟨rfl, rfl, valid, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Ending preserves the state on refusal and marks both completion flags
only after the complete header and option stream pass validation. -/
def finish {R : Type} (s : ndp.Message R) (checksumZero : Bool) :
    core.result.Result Unit ndp.Error × ndp.Message R :=
  if s.done then (.Ok (), s)
  else if s.header_done then
    if s.option_have != 0#usize then (.Err .Cut, s)
    else if s.sending || checksumZero then (.Ok (), { s with done := true, ended := true })
    else (.Err .Checksum, s)
  else (.Err .Cut, s)

theorem end_spec {R : Type} (inst : ndp.ReceiverView R) (s : ndp.Message R) :
    ∃ value, ndp.checksum_value s.sum s.total = ok (.Ok value) ∧
      ndp.Message.Insts.Fictionet_codecParseParseEventError.end inst s =
        ok (finish s (value == 0#u16)) := by
  obtain ⟨value, call, _⟩ := LinkNdChecksum.checksum_value_spec s.sum s.total
  obtain ⟨branch, branch_call, branch_value⟩ := Library.ok_of_spec
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ndp.Error) value)
  subst branch_value
  refine ⟨value, call, ?_⟩
  unfold ndp.Message.Insts.Fictionet_codecParseParseEventError.end finish
  cases s.done <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases s.header_done <;> simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases ho : s.option_have = 0#usize
  · simp only [ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases s.sending <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.true_or, Bool.false_or]
    rw [call, bind_ok, branch_call, bind_ok]
    by_cases hv : value = 0#u16 <;> simp [hv]
  · simp [ho]

theorem end_receive_refines {R : Type} (inst : ndp.ReceiverView R) (s : ndp.Message R)
    (ip : Link.Nd.IpFields) (bytes : Wire.Bytes)
    (hsource : Wire.beBytes 16 s.envelope.source.val = ip.src.toList.map Link.toWire)
    (hdestination : Wire.beBytes 16 (LinkNdChecksum.destination s.envelope).val =
      ip.pseudoDestination.toList.map Link.toWire)
    (hstate : CodecMeaning.Holds s.sum (LinkNdChecksum.pseudoStart s.envelope ++ bytes))
    (hlength : s.total.val = bytes.length) :
    ndp.Message.Insts.Fictionet_codecParseParseEventError.end inst s =
      ok (finish s (Link.Nd.checksumValid ip (bytes.map Link.ofWire))) := by
  obtain ⟨value, call, end_call⟩ := end_spec inst s
  obtain ⟨wireValue, wire_call, wire_valid⟩ := LinkNdChecksum.checksum_valid_refines
    s.envelope ip s.sum s.total bytes hsource hdestination hstate hlength
  have same : value = wireValue := by simpa only [call, ok.injEq,
    core.result.Result.Ok.injEq] using wire_call
  subst same
  have valid : (value == 0#u16) = Link.Nd.checksumValid ip (bytes.map Link.ofWire) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using wire_valid
  simpa only [valid] using end_call

#print axioms full_spec
#print axioms next_spec
#print axioms reset_spec
#print axioms end_spec
#print axioms end_receive_refines

end LinkNdControl
