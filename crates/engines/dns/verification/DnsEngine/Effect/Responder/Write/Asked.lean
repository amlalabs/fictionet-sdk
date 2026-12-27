import FictionetEngineDns

/-! # `responder::write::asked`, the one place proofs read it

The reply size the requestor can take over UDP: 512 without OPT; with OPT
its payload size, raised to 512 and capped at `UDP_MAX` (RFC 1035 4.2.1,
RFC 6891 6.2.3 and 6.2.5). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- The largest UDP payload: 65,535 less the IP and UDP headers. -/
theorem UDP_MAX_eq : responder.write.UDP_MAX = 65527#usize := by
  unfold responder.write.UDP_MAX; rfl

theorem UDP_MAX_val : responder.write.UDP_MAX.val = 65527 := by
  rw [UDP_MAX_eq]; rfl

/-- A run of `asked`, one constructor per outcome. -/
inductive AskedRun (q : responder.read.Query) : Std.Usize → Prop
  /-- No OPT: 512. -/
  | plain (noOpt : q.opt = none) : AskedRun q 512#usize
  /-- An OPT offering less than 512: 512. -/
  | small {o : responder.read.Opt} (opt : q.opt = some o) (below : o.payload.val < 512) :
      AskedRun q 512#usize
  /-- An OPT offering more than `UDP_MAX`: `UDP_MAX`. -/
  | large {o : responder.read.Opt} (opt : q.opt = some o)
      (above : responder.write.UDP_MAX.val < o.payload.val) : AskedRun q responder.write.UDP_MAX
  /-- An OPT offering 512 to `UDP_MAX`: what it offers. -/
  | offered {o : responder.read.Opt} {n : Std.Usize} (opt : q.opt = some o)
      (atLeast : 512 ≤ o.payload.val) (atMost : o.payload.val ≤ responder.write.UDP_MAX.val)
      (size : n.val = o.payload.val) : AskedRun q n

/-- The effect lemma of `asked`. -/
theorem asked_effect (q : responder.read.Query) (n : Std.Usize) :
    responder.write.asked q = ok n ↔ AskedRun q n := by
  unfold responder.write.asked
  cases hopt : q.opt with
  | none =>
    simp only [ok.injEq]
    constructor
    · rintro rfl; exact .plain hopt
    · intro h
      cases h with
      | plain _ => rfl
      | small opt _ => cases opt.symm.trans hopt
      | large opt _ => cases opt.symm.trans hopt
      | offered opt _ _ _ => cases opt.symm.trans hopt
  | some o =>
    have hcast : (UScalar.cast .Usize o.payload).val = o.payload.val := by scalar_tac
    have hmax := UDP_MAX_val
    simp only [lift, bind_ok]
    have read : ∀ {o' : responder.read.Opt}, q.opt = some o' → o' = o := by
      intro o' h; rw [hopt] at h; cases h; rfl
    by_cases h1 : UScalar.cast .Usize o.payload < 512#usize
    · have hv : o.payload.val < 512 := by scalar_tac
      simp only [h1, ↓reduceIte, ok.injEq]
      constructor
      · rintro rfl; exact .small hopt hv
      · intro h
        cases h with
        | plain opt => cases opt.symm.trans hopt
        | small _ _ => rfl
        | large opt above => have := read opt; subst this; omega
        | offered opt atLeast _ _ => have := read opt; subst this; omega
    · have hge : 512 ≤ o.payload.val := by scalar_tac
      simp only [h1, ↓reduceIte]
      by_cases h2 : UScalar.cast .Usize o.payload > responder.write.UDP_MAX
      · have hv : responder.write.UDP_MAX.val < o.payload.val := by scalar_tac
        simp only [h2, ↓reduceIte, ok.injEq]
        constructor
        · rintro rfl; exact .large hopt hv
        · intro h
          cases h with
          | plain opt => cases opt.symm.trans hopt
          | small opt below => have := read opt; subst this; omega
          | large _ _ => rfl
          | offered opt _ atMost _ => have := read opt; subst this; omega
      · have hv : o.payload.val ≤ responder.write.UDP_MAX.val := by scalar_tac
        simp only [h2, ↓reduceIte, ok.injEq]
        constructor
        · rintro rfl; exact .offered hopt hge hv hcast
        · intro h
          cases h with
          | plain opt => cases opt.symm.trans hopt
          | small opt below => have := read opt; subst this; omega
          | large opt above => have := read opt; subst this; omega
          | offered opt _ _ size =>
            have := read opt; subst this
            exact UScalar.eq_of_val_eq (by rw [hcast, size])

/-- `asked` always answers. -/
@[step] theorem asked_spec (q : responder.read.Query) :
    responder.write.asked q ⦃ n => AskedRun q n ⦄ := by
  cases hopt : q.opt with
  | none =>
    rw [(asked_effect q 512#usize).mpr (.plain hopt), WP.spec_ok]
    exact .plain hopt
  | some o =>
    by_cases h1 : o.payload.val < 512
    · rw [(asked_effect q 512#usize).mpr (.small hopt h1), WP.spec_ok]
      exact .small hopt h1
    · by_cases h2 : responder.write.UDP_MAX.val < o.payload.val
      · rw [(asked_effect q _).mpr (.large hopt h2), WP.spec_ok]
        exact .large hopt h2
      · have hcast : (UScalar.cast .Usize o.payload).val = o.payload.val := by scalar_tac
        have run : AskedRun q (UScalar.cast .Usize o.payload) := .offered hopt (by omega) (by omega) hcast
        rw [(asked_effect q _).mpr run, WP.spec_ok]
        exact run

end DnsEffect.Responder.Write
