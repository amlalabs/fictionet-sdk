import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `reply::edns_refused`, the one place proofs read it

`edns_refused` is whether an EDNS query was answered without OPT with
FORMERR or NOTIMP, or for a lookup that requires EDNS (RFC 6891 section
6.2.2). `edns_refused_effect` states a run as `EdnsRefusedRun`, one
constructor per outcome; it is the only proof that unfolds
`reply.edns_refused`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

variable {B : Type} {R S A : Usize}

/-- Whether a lookup's EDNS mode requires EDNS. -/
def ednsRequired (mode : EdnsMode) : Bool :=
  match mode with
  | .Off => false
  | .Optional => false
  | .Required => true

/-- Whether an EDNS query answered without OPT with RCODE `rcode` failed,
for a lookup with EDNS mode `mode`: FORMERR, NOTIMP, or EDNS required. -/
def ednsRefusal (rcode : U16) (mode : EdnsMode) : Bool :=
  (decide (rcode = 1#u16) || decide (rcode = 4#u16)) || ednsRequired mode

/-- What a run of `edns_refused` answered: no for a query without OPT or a
reply with OPT; `ednsRefusal` for a query with OPT answered without. -/
inductive EdnsRefusedRun (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (rcode : U16) : Bool → Prop
  | plain (off : p.edns = false) : EdnsRefusedRun octInst p msg rcode false
  | answered (on : p.edns = true) (opt : message.Message.has_opt octInst msg = ok true) :
      EdnsRefusedRun octInst p msg rcode false
  | bare (on : p.edns = true) (opt : message.Message.has_opt octInst msg = ok false) :
      EdnsRefusedRun octInst p msg rcode (ednsRefusal rcode p.request.edns)

/-- The tail of a run on a query with OPT answered without: whether it
failed is `ednsRefusal`. -/
private theorem edns_refused_tail {rcode : U16} {mode : EdnsMode} {b1 : Bool}
    (h : (match mode with
      | EdnsMode.Off => ok false
      | EdnsMode.Optional => ok false
      | EdnsMode.Required => ok true : Result Bool) = ok b1) :
    (decide (rcode = 1#u16) || decide (rcode = 4#u16) || b1) = ednsRefusal rcode mode := by
  cases mode <;> cases ok_inj h <;> rfl

private theorem edns_refused_of_run {octInst : message.Octets B} {p : Pending S A}
    {msg : message.Message B R} {rcode : U16} {b : Bool}
    (run : EdnsRefusedRun octInst p msg rcode b) :
    reply.edns_refused octInst p msg rcode = ok b := by
  cases run with
  | plain off =>
    unfold reply.edns_refused
    simp only [off, Bool.false_eq_true, ↓reduceIte]
  | answered on opt =>
    unfold reply.edns_refused
    simp only [on, ↓reduceIte, opt, bind_ok, bind_tc_ok]
  | bare on opt =>
    unfold reply.edns_refused ednsRefusal ednsRequired
    simp only [on, ↓reduceIte, opt, bind_ok, bind_tc_ok, Bool.false_eq_true]
    cases p.request.edns <;> simp

private theorem run_of_edns_refused {octInst : message.Octets B} {p : Pending S A}
    {msg : message.Message B R} {rcode : U16} {b : Bool}
    (h : reply.edns_refused octInst p msg rcode = ok b) :
    EdnsRefusedRun octInst p msg rcode b := by
  unfold reply.edns_refused at h
  cases on : p.edns with
  | false =>
    simp only [on, Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .plain on
  | true =>
    simp only [on, ↓reduceIte] at h
    obtain ⟨opt, hopt, h⟩ := bind_ok_inv h
    cases opt with
    | true =>
      simp only [↓reduceIte] at h
      rw [← ok_inj h]
      exact .answered on hopt
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
      rw [← ok_inj h, edns_refused_tail hb1]
      exact .bare on hopt

/-- The effect lemma of `reply::edns_refused`. -/
theorem edns_refused_effect (octInst : message.Octets B) (p : Pending S A)
    (msg : message.Message B R) (rcode : U16) (b : Bool) :
    reply.edns_refused octInst p msg rcode = ok b ↔ EdnsRefusedRun octInst p msg rcode b :=
  ⟨run_of_edns_refused, edns_refused_of_run⟩

theorem ednsRefusal_true (rcode : U16) (mode : EdnsMode) :
    ednsRefusal rcode mode = true ↔ (rcode = 1#u16 ∨ rcode = 4#u16 ∨ mode = .Required) := by
  unfold ednsRefusal ednsRequired
  cases mode <;> simp [or_assoc]

end DnsEffect.Reply
