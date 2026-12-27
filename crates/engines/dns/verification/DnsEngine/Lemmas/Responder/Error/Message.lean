import FictionetEngineDns
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsEngine.Lemmas.Responder.Error.Flags
import DnsEngine.Lemmas.Responder.Error.Header

/-! # The message a header-only reply stands for

`headerOnly id F adds`: a message with the header read from `id` and the
flag word `F`, no question, answer or authority record, and the additional
records `adds` (OPT or nothing, `addsOf`).

* `fits_header_only`: it is within the field limits and meets the sender
  rules when its Z, RCODE and OPT are.
* `header_only_message`: for the flag word `flagWord` of a query and an
  RCODE the sender rules allow, it fits and meets the sender rules, and its
  header is the query's ID, OPCODE and RD, with QR set and the RCODE
  (`HeaderOnlyMessage`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderError

/-- The message a reply with no question, answer or authority records stands
for: the header the spec reads from the ID and the flag word, and the
additional records. -/
def headerOnly (id F : Nat) (adds : List Dns.AdditionalRecord) : Dns.Message :=
  { header := Dns.decodeHeader (Dns.beBytes 2 id ++ Dns.beBytes 2 F)
    question := [], answer := [], authority := [], additional := adds }

/-- The additional section: OPT or nothing. -/
def addsOf : Option Dns.Opt → List Dns.AdditionalRecord
  | none => []
  | some o => [.opt o]

theorem fits_header_only (id F : Nat) (oo : Option Dns.Opt)
    (ho : ∀ o, oo = some o → o.z.val = 0 ∧ o.options = [])
    (hz : (headerOnly id F (addsOf oo)).header.z.val < 4)
    (hrc : (headerOnly id F (addsOf oo)).rcode ≤ Dns.Rcode.baseLimit (headerOnly id F (addsOf oo)).header.qr ∨
      ((headerOnly id F (addsOf oo)).header.qr = true ∧ (headerOnly id F (addsOf oo)).rcode = 9) ∨
      ((headerOnly id F (addsOf oo)).header.qr = true ∧
        (headerOnly id F (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly id F (addsOf oo)).opt?.isSome)) :
    Dns.Wire.MessageFits (headerOnly id F (addsOf oo)) ∧
      Dns.SenderRules (headerOnly id F (addsOf oo)) := by
  constructor
  · cases oo with
    | none =>
      simp [Dns.Wire.MessageFits, headerOnly, addsOf, Dns.optCount, Dns.CountsFit]
    | some o =>
      obtain ⟨-, hopts⟩ := ho o rfl
      simp [Dns.Wire.MessageFits, headerOnly, addsOf, Dns.optCount, Dns.CountsFit, Dns.Wire.AddFits,
        Dns.Wire.OptFits, hopts]
  · refine ⟨hz, hrc, ?_⟩
    and_intros
    all_goals cases oo
    all_goals simp [headerOnly, addsOf, Dns.Message.records, Dns.Message.additionalRRs,
      Dns.Message.opt?]
    all_goals first
      | (obtain ⟨h1, h2⟩ := ho _ rfl
         exact ⟨Fin.ext h1, by simp [h2]⟩)
      | (intro pre x post h ht
         have hx : x ∈ pre ++ x :: post := by simp
         rw [← h] at hx
         simp at hx
         subst hx
         simp [Dns.isTsigOrSig0] at ht)

/-- The message a header-only reply stands for meets the field limits and the
sender rules, and its header and RCODE are the ones the reply sets. -/
structure HeaderOnlyMessage (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt) : Prop where
  fits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo))
  sender_rules : Dns.SenderRules (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo))
  rcode_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val
  qr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true
  id_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.id.val = Q.id.val
  opcode_val : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.opcode.val =
    Q.flags.val / 2048 % 16
  aa : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.aa = false
  tc : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.tc = false
  ra : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.ra = false
  rd : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.rd =
    (Q.flags.val / 256 % 2 == 1)
  opt_present : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt?.isSome = oo.isSome

theorem header_only_message (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt)
    (hext : ∀ o, oo = some o → o.extendedRcode.val = rcode.val / 16 ∧ o.z.val = 0 ∧ o.options = [])
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    HeaderOnlyMessage Q rcode oo := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have hdr := header_of Q.id.val (flagWord Q.flags.val rcode.val) hid (flagWord_lt _ _)
  have h_id := hdr.id_val; have h_qr := hdr.qr; have h_op := hdr.opcode_val
  have h_aa := hdr.aa; have h_tc := hdr.tc; have h_rd := hdr.rd; have h_ra := hdr.ra
  have h_z := hdr.z_val; have h_rc := hdr.rcode_val
  have fqr := flag_qr Q.flags.val rcode.val
  have fop := flag_opcode Q.flags.val rcode.val
  have faa := flag_aa Q.flags.val rcode.val
  have ftc := flag_tc Q.flags.val rcode.val
  have frd := flag_rd Q.flags.val rcode.val
  have fra := flag_ra Q.flags.val rcode.val
  have fz := flag_z Q.flags.val rcode.val
  have frc := flag_rcode Q.flags.val rcode.val
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hqr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true := by
    simp only [headerOnly, h_qr, fqr]; rfl
  have hopt : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt? = oo := by
    cases oo <;> simp [headerOnly, addsOf, Dns.Message.opt?]
  have hrcv : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val := by
    unfold Dns.Message.rcode
    rw [hopt]
    cases oo with
    | none =>
      simp only [headerOnly, h_rc, frc]
      simp at hrc
      omega
    | some o =>
      obtain ⟨he, -, -⟩ := hext o rfl
      simp only [headerOnly, h_rc, frc, he]
      omega
  have hz : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.z.val < 4 := by
    simp only [headerOnly, h_z, fz]
    omega
  have hsr : (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode ≤
        Dns.Rcode.baseLimit (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr ∨
      ((headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = 9) ∨
      ((headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly Q.id.val (flagWord Q.flags.val rcode.val) (addsOf oo)).opt?.isSome) := by
    rw [hqr, hrcv, hopt]
    simp only [Dns.Rcode.baseLimit, ↓reduceIte, true_and]
    exact hrc
  obtain ⟨hfits, hsend⟩ := fits_header_only Q.id.val (flagWord Q.flags.val rcode.val) oo
    (fun o ho => by obtain ⟨-, hz0, hopts⟩ := hext o ho; exact ⟨hz0, hopts⟩) hz hsr
  refine {
    fits := hfits, sender_rules := hsend, rcode_val := hrcv, qr := hqr,
    id_val := ?_, opcode_val := ?_, aa := ?_, tc := ?_, ra := ?_, rd := ?_,
    opt_present := by rw [hopt] }
  · simp only [headerOnly, h_id]
  · simp only [headerOnly, h_op, fop]; omega
  · simp only [headerOnly, h_aa, faa]; rfl
  · simp only [headerOnly, h_tc, ftc]; rfl
  · simp only [headerOnly, h_ra, fra]; rfl
  · simp only [headerOnly, h_rd, frd]; norm_num

/-- The message a truncated header-only reply stands for meets the field
limits and the sender rules, with TC set and the query's header fields. -/
structure HeaderOnlyMessageTc (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt) : Prop where
  fits : Dns.Wire.MessageFits (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo))
  sender_rules : Dns.SenderRules (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo))
  rcode_val : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val
  qr : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.qr = true
  id_val : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.id.val = Q.id.val
  opcode_val : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.opcode.val =
    Q.flags.val / 2048 % 16
  aa : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.aa = false
  tc : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.tc = true
  ra : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.ra = false
  rd : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.rd =
    (Q.flags.val / 256 % 2 == 1)
  opt_present : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).opt?.isSome = oo.isSome

theorem header_only_message_tc (Q : responder.read.Query) (rcode : Std.U16) (oo : Option Dns.Opt)
    (hext : ∀ o, oo = some o → o.extendedRcode.val = rcode.val / 16 ∧ o.z.val = 0 ∧ o.options = [])
    (hrc : rcode.val ≤ Dns.Rcode.yxDomain ∨ rcode.val = 9 ∨
      (rcode.val = Dns.Rcode.badVers ∧ oo.isSome = true)) :
    HeaderOnlyMessageTc Q rcode oo := by
  have hid : Q.id.val < 2 ^ 16 := by scalar_tac
  have hdr := header_of Q.id.val (flagWordTc Q.flags.val rcode.val) hid (flagWordTc_lt _ _)
  have h_id := hdr.id_val; have h_qr := hdr.qr; have h_op := hdr.opcode_val
  have h_aa := hdr.aa; have h_tc := hdr.tc; have h_rd := hdr.rd; have h_ra := hdr.ra
  have h_z := hdr.z_val; have h_rc := hdr.rcode_val
  have fqr := flagTc_qr Q.flags.val rcode.val
  have fop := flagTc_opcode Q.flags.val rcode.val
  have faa := flagTc_aa Q.flags.val rcode.val
  have ftc := flagTc_tc Q.flags.val rcode.val
  have frd := flagTc_rd Q.flags.val rcode.val
  have fra := flagTc_ra Q.flags.val rcode.val
  have fz := flagTc_z Q.flags.val rcode.val
  have frc := flagTc_rcode Q.flags.val rcode.val
  have hyx : Dns.Rcode.yxDomain = 6 := rfl
  have hbv : Dns.Rcode.badVers = 16 := rfl
  have hqr : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.qr = true := by
    simp only [headerOnly, h_qr, fqr]; rfl
  have hopt : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).opt? = oo := by
    cases oo <;> simp [headerOnly, addsOf, Dns.Message.opt?]
  have hrcv : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).rcode = rcode.val := by
    unfold Dns.Message.rcode
    rw [hopt]
    cases oo with
    | none =>
      simp only [headerOnly, h_rc, frc]
      simp at hrc
      omega
    | some o =>
      obtain ⟨he, -, -⟩ := hext o rfl
      simp only [headerOnly, h_rc, frc, he]
      omega
  have hz : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.z.val < 4 := by
    simp only [headerOnly, h_z, fz]
    omega
  have hsr : (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).rcode ≤
        Dns.Rcode.baseLimit (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.qr ∨
      ((headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).rcode = 9) ∨
      ((headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).header.qr = true ∧
        (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).rcode = Dns.Rcode.badVers ∧
        (headerOnly Q.id.val (flagWordTc Q.flags.val rcode.val) (addsOf oo)).opt?.isSome) := by
    rw [hqr, hrcv, hopt]
    simp only [Dns.Rcode.baseLimit, ↓reduceIte, true_and]
    exact hrc
  obtain ⟨hfits, hsend⟩ := fits_header_only Q.id.val (flagWordTc Q.flags.val rcode.val) oo
    (fun o ho => by obtain ⟨-, hz0, hopts⟩ := hext o ho; exact ⟨hz0, hopts⟩) hz hsr
  refine {
    fits := hfits, sender_rules := hsend, rcode_val := hrcv, qr := hqr,
    id_val := ?_, opcode_val := ?_, aa := ?_, tc := ?_, ra := ?_, rd := ?_,
    opt_present := by rw [hopt] }
  · simp only [headerOnly, h_id]
  · simp only [headerOnly, h_op, fop]; omega
  · simp only [headerOnly, h_aa, faa]; rfl
  · simp only [headerOnly, h_tc, ftc]; rfl
  · simp only [headerOnly, h_ra, fra]; rfl
  · simp only [headerOnly, h_rd, frd]; norm_num

end DnsResponderError
