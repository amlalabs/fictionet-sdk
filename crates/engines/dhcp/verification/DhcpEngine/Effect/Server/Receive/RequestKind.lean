import DhcpEngine.Lemmas.Server.Lib

/-! # `receive::request_kind`, the one place proofs read it

`request_kind request`: the client state a DHCPREQUEST comes from (RFC 2131
section 4.3.2, Table 4): SELECTING (option 54 and option 50 set, 'ciaddr'
zero), INIT-REBOOT (option 50 set, no option 54, 'ciaddr' zero), RENEWING
or REBINDING (neither option, 'ciaddr' set); none for any other form.

Form: branching (four outcomes). `KindRun` has one constructor per outcome
and `request_kind_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DhcpServerRecv

/-- A run of `request_kind`, one constructor per outcome. -/
inductive KindRun (r : server.request.Request) : Option server.receive.RequestKind → Prop
  /-- SELECTING. -/
  | selecting {c a : U32} (sid : r.server_id = .Valid c) (req : r.requested = .Valid a)
      (ciaddr : r.header.ciaddr = 0#u32) :
      KindRun r (some (.Selecting c a))
  /-- INIT-REBOOT. -/
  | rebooting {a : U32} (sid : r.server_id = .Absent) (req : r.requested = .Valid a)
      (ciaddr : r.header.ciaddr = 0#u32) :
      KindRun r (some (.Rebooting a))
  /-- RENEWING or REBINDING. -/
  | extending (sid : r.server_id = .Absent) (req : r.requested = .Absent)
      (ciaddr : r.header.ciaddr ≠ 0#u32) :
      KindRun r (some (.Extending r.header.ciaddr))
  /-- None of the three forms. -/
  | unformed
      (notSelecting : ∀ c a, r.server_id = .Valid c → r.requested = .Valid a →
        r.header.ciaddr ≠ 0#u32)
      (notRebooting : ∀ a, r.server_id = .Absent → r.requested = .Valid a →
        r.header.ciaddr ≠ 0#u32)
      (notExtending : r.server_id = .Absent → r.requested = .Absent → r.header.ciaddr = 0#u32) :
      KindRun r none

/-- The effect lemma of `receive::request_kind`. -/
theorem request_kind_effect (r : server.request.Request)
    (res : Option server.receive.RequestKind) :
    server.receive.request_kind r = ok res ↔ KindRun r res := by
  unfold server.receive.request_kind
  constructor
  · intro h
    cases hs : r.server_id <;> cases hq : r.requested <;> simp only [hs, hq] at h <;>
      by_cases hc : r.header.ciaddr = 0#u32 <;>
      (try simp only [hc, bne_self_eq_false, bne_iff_ne, ne_eq, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, ↓reduceIte] at h) <;>
      cases ok_inj h
    all_goals first
      | exact .selecting hs hq hc
      | exact .rebooting hs hq hc
      | exact .extending hs hq hc
      | exact .unformed (fun _ _ h1 h2 => by simp_all) (fun _ h1 h2 => by simp_all)
          (fun h1 h2 => by simp_all)
  · intro hr
    cases hr with
    | selecting hs hq hc => simp only [hs, hq, hc, ↓reduceIte]
    | rebooting hs hq hc => simp only [hs, hq, hc, ↓reduceIte]
    | extending hs hq hc =>
      simp only [hs, hq, bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte]
    | unformed hsel hreb hext =>
      cases hs : r.server_id <;> cases hq : r.requested <;> simp only [hs, hq] <;>
        by_cases hc : r.header.ciaddr = 0#u32
      all_goals first
        | exact absurd hc (hsel _ _ hs hq)
        | exact absurd hc (hreb _ hs hq)
        | exact absurd (hext hs hq) hc
        | simp [hc]

end DhcpServerRecv
