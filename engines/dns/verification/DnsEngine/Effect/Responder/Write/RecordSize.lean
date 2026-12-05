import FictionetEngineDns

/-! # `responder::write::record_size`, the one place proofs read it

The size of a record on the wire, saturating at the largest `usize`: its
owner name, 10 octets of TYPE, CLASS, TTL and RDLENGTH, and its RDATA, each
span's length read with `Span::len`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]


/-- A run of `record_size`, stated with `Span::len`: the owner's length `a`
and the RDATA's length `b`, the size `a + 10 + b`, saturating. -/
inductive RecordSizeRun (r : fictionet_proto_dns.dns_message.Record) : Std.Usize → Prop
  | sized {a b : Std.Usize} (owner : fictionet_codec.parse.Span.len r.name.wire = ok a)
      (rdata : fictionet_codec.parse.Span.len r.data = ok b) :
      RecordSizeRun r (core.num.Usize.saturating_add (core.num.Usize.saturating_add a 10#usize) b)

/-- The effect lemma of `record_size`. -/
theorem record_size_effect (r : fictionet_proto_dns.dns_message.Record) (n : Std.Usize) :
    responder.write.record_size r = ok n ↔ RecordSizeRun r n := by
  unfold responder.write.record_size
  constructor
  · intro h
    obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
    simp only [lift, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
    rw [ok.injEq] at h
    subst h
    exact .sized ha hb
  · intro h
    cases h with
    | sized owner rdata =>
      rw [owner, bind_ok]
      simp only [lift, bind_ok, rdata]

/-- The size, as a number: the two lengths and 10, saturating. -/
theorem record_size_val {r : fictionet_proto_dns.dns_message.Record} {a b n : Std.Usize}
    (ha : fictionet_codec.parse.Span.len r.name.wire = ok a)
    (hb : fictionet_codec.parse.Span.len r.data = ok b)
    (h : responder.write.record_size r = ok n) :
    n.val = min Usize.max (a.val + 10 + b.val) := by
  cases (record_size_effect r n).mp h with
  | sized owner rdata =>
    rw [ha, ok.injEq] at owner
    rw [hb, ok.injEq] at rdata
    subst owner rdata
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq,
      UScalar.max_USize_eq]
    have : (10#usize : Std.Usize).val = 10 := rfl
    omega

@[step] theorem record_size_spec (r : fictionet_proto_dns.dns_message.Record) {a b : Std.Usize}
    (ha : fictionet_codec.parse.Span.len r.name.wire = ok a)
    (hb : fictionet_codec.parse.Span.len r.data = ok b) :
    responder.write.record_size r ⦃ n => n.val = min Usize.max (a.val + 10 + b.val) ⦄ := by
  have run := (record_size_effect r _).mpr (.sized ha hb)
  rw [run, WP.spec_ok]
  exact record_size_val ha hb run

end DnsEffect.Responder.Write
