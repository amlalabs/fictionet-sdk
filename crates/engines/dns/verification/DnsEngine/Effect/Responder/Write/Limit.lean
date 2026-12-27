import FictionetEngineDns
import Library
import DnsEngine.Effect.Responder.Write.Asked

/-! # `responder::write::limit`, the one place proofs read it

The largest reply a transport carries: over TCP `TCP_LIMIT` (a frame's 65,535
octets, RFC 1035 4.2.2); over UDP the smaller of what the requestor can take
(`asked`), the server's own payload size `own`, and its cap on replies to
clients without a cookie `nocookie`, each at least 512 (RFC 6891 6.2.5). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The largest TCP reply, a frame's length field's largest value. -/
theorem TCP_LIMIT_eq : responder.write.TCP_LIMIT = 65535#usize := by
  unfold responder.write.TCP_LIMIT; rfl

theorem TCP_LIMIT_val : responder.write.TCP_LIMIT.val = 65535 := by
  rw [TCP_LIMIT_eq]; rfl

/-- A run of `limit`, stated with `asked`. -/
inductive LimitRun (q : responder.read.Query) (own nocookie : Std.U16) :
    responder.Transport → Std.Usize → Prop
  /-- Over UDP: the smaller of `asked`, `own`, and `nocookie`, each at least 512. -/
  | udp {req n : Std.Usize} (ask : responder.write.asked q = ok req)
      (pick : n.val = min (max nocookie.val 512) (min (max own.val 512) req.val)) :
      LimitRun q own nocookie .Udp n
  /-- Over TCP: `TCP_LIMIT`. -/
  | tcp : LimitRun q own nocookie .Tcp responder.write.TCP_LIMIT

private theorem clamp512 (x : Std.U16) :
    ∃ sv : Std.Usize,
      (if x < 512#u16 then ok 512#usize else ok (UScalar.cast .Usize x)) = ok sv ∧
        sv.val = max x.val 512 := by
  by_cases h : x < 512#u16
  · refine ⟨512#usize, by simp only [h, ↓reduceIte], ?_⟩
    have : x.val < 512 := by scalar_tac
    show 512 = max x.val 512; omega
  · refine ⟨UScalar.cast .Usize x, by simp only [h, ↓reduceIte], ?_⟩
    have : 512 ≤ x.val := by scalar_tac
    have : (UScalar.cast .Usize x).val = x.val := by scalar_tac
    omega

/-- The effect lemma of `limit`. -/
theorem limit_effect (on : responder.Transport) (q : responder.read.Query) (own nocookie : Std.U16)
    (n : Std.Usize) :
    responder.write.limit on q own nocookie = ok n ↔ LimitRun q own nocookie on n := by
  unfold responder.write.limit
  cases on with
  | Tcp =>
    simp only [ok.injEq]
    constructor
    · rintro rfl; exact .tcp
    · intro h; cases h; rfl
  | Udp =>
    obtain ⟨sv, hsv, hsvv⟩ := clamp512 own
    obtain ⟨cp, hcp, hcpv⟩ := clamp512 nocookie
    constructor
    · intro h
      obtain ⟨req, hreq, h⟩ := Library.bind_eq_ok.mp h
      rw [hsv, bind_ok, hcp, bind_ok] at h
      obtain ⟨off, hoff, h⟩ := Library.bind_eq_ok.mp h
      have hoffv : off.val = min sv.val req.val := by
        by_cases hlt : sv < req
        · simp only [hlt, ↓reduceIte, ok.injEq] at hoff
          subst hoff
          have : sv.val < req.val := hlt
          omega
        · simp only [hlt, ↓reduceIte, ok.injEq] at hoff
          subst hoff
          have : ¬ sv.val < req.val := hlt
          omega
      refine .udp hreq ?_
      by_cases hlt : cp < off
      · simp only [hlt, ↓reduceIte, ok.injEq] at h
        subst h
        have : cp.val < off.val := hlt
        omega
      · simp only [hlt, ↓reduceIte, ok.injEq] at h
        subst h
        have : ¬ cp.val < off.val := hlt
        omega
    · intro h
      match h with
      | .udp (req := req) (ask := ask) (pick := pick) =>
        rw [ask, bind_ok, hsv, bind_ok, hcp, bind_ok]
        have hoff : ∃ off : Std.Usize,
            (if sv < req then ok sv else ok req) = ok off ∧ off.val = min sv.val req.val := by
          by_cases hlt : sv < req
          · refine ⟨sv, by simp only [hlt, ↓reduceIte], ?_⟩
            have : sv.val < req.val := hlt; omega
          · refine ⟨req, by simp only [hlt, ↓reduceIte], ?_⟩
            have : ¬ sv.val < req.val := hlt; omega
        obtain ⟨off, hoff, hoffv⟩ := hoff
        rw [hoff, bind_ok]
        by_cases hlt : cp < off
        · simp only [hlt, ↓reduceIte, ok.injEq]
          have : cp.val < off.val := hlt
          exact UScalar.eq_of_val_eq (by omega)
        · simp only [hlt, ↓reduceIte, ok.injEq]
          have : ¬ cp.val < off.val := hlt
          exact UScalar.eq_of_val_eq (by omega)

end DnsEffect.Responder.Write
