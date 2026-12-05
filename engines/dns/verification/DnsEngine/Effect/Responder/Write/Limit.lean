import FictionetEngineDns
import DnsEngine.Effect.Responder.Write.Asked

/-! # `responder::write::limit`, the one place proofs read it

The largest reply a transport carries: over TCP `TCP_LIMIT` (a frame's 65,535
octets, RFC 1035 4.2.2); over UDP the smaller of what the requestor can take
(`asked`) and the server's own payload size, at least 512 (RFC 6891 6.2.5). -/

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

/-- The largest TCP reply, a frame's length field's largest value. -/
theorem TCP_LIMIT_eq : responder.write.TCP_LIMIT = 65535#usize := by
  unfold responder.write.TCP_LIMIT; rfl

theorem TCP_LIMIT_val : responder.write.TCP_LIMIT.val = 65535 := by
  rw [TCP_LIMIT_eq]; rfl

/-- A run of `limit`, stated with `asked`. -/
inductive LimitRun (q : responder.read.Query) (own : Std.U16) :
    responder.Transport → Std.Usize → Prop
  /-- Over UDP: the smaller of `asked` and the server's own size, at least 512. -/
  | udp {req n : Std.Usize} (ask : responder.write.asked q = ok req)
      (pick : n.val = min (max own.val 512) req.val) : LimitRun q own .Udp n
  /-- Over TCP: `TCP_LIMIT`. -/
  | tcp : LimitRun q own .Tcp responder.write.TCP_LIMIT

/-- The effect lemma of `limit`. -/
theorem limit_effect (on : responder.Transport) (q : responder.read.Query) (own : Std.U16)
    (n : Std.Usize) :
    responder.write.limit on q own = ok n ↔ LimitRun q own on n := by
  unfold responder.write.limit
  cases on with
  | Tcp =>
    simp only [ok.injEq]
    constructor
    · rintro rfl; exact .tcp
    · intro h; cases h; rfl
  | Udp =>
    have hserver : ∃ sv : Std.Usize,
        (if own < 512#u16 then ok 512#usize else ok (UScalar.cast .Usize own)) = ok sv ∧
          sv.val = max own.val 512 := by
      by_cases h : own < 512#u16
      · refine ⟨512#usize, by simp only [h, ↓reduceIte], ?_⟩
        have : own.val < 512 := by scalar_tac
        show 512 = max own.val 512; omega
      · refine ⟨UScalar.cast .Usize own, by simp only [h, ↓reduceIte], ?_⟩
        have : 512 ≤ own.val := by scalar_tac
        have : (UScalar.cast .Usize own).val = own.val := by scalar_tac
        omega
    obtain ⟨sv, hsv, hsvv⟩ := hserver
    constructor
    · intro h
      obtain ⟨req, hreq, h⟩ := bind_eq_ok.mp h
      rw [hsv, bind_ok] at h
      refine .udp hreq ?_
      by_cases hlt : sv < req
      · simp only [hlt, ↓reduceIte, ok.injEq] at h
        subst h
        have : sv.val < req.val := hlt
        omega
      · simp only [hlt, ↓reduceIte, ok.injEq] at h
        subst h
        have : ¬ sv.val < req.val := hlt
        omega
    · intro h
      cases h with
      | @udp req _ ask pick =>
        rw [ask, bind_ok, hsv, bind_ok]
        by_cases hlt : sv < req
        · simp only [hlt, ↓reduceIte, ok.injEq]
          have : sv.val < req.val := hlt
          exact UScalar.eq_of_val_eq (by omega)
        · simp only [hlt, ↓reduceIte, ok.injEq]
          have : ¬ sv.val < req.val := hlt
          exact UScalar.eq_of_val_eq (by omega)

end DnsEffect.Responder.Write
