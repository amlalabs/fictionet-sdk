import FictionetEngineDns

/-! # The RCODEs `responder::write` answers with

Each constant's value, the one place proofs read it (RFC 1035 4.1.1,
RFC 6891 9, RFC 6672 2.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

/-- `NOERROR`, RCODE 0: no error. -/
theorem NOERROR_eq : responder.write.NOERROR = 0#u16 := by
  unfold responder.write.NOERROR; rfl

theorem NOERROR_val : responder.write.NOERROR.val = 0 := by
  rw [NOERROR_eq]; rfl

/-- `FORMERR`, RCODE 1: format error. -/
theorem FORMERR_eq : responder.write.FORMERR = 1#u16 := by
  unfold responder.write.FORMERR; rfl

theorem FORMERR_val : responder.write.FORMERR.val = 1 := by
  rw [FORMERR_eq]; rfl

/-- `SERVFAIL`, RCODE 2: server failure. -/
theorem SERVFAIL_eq : responder.write.SERVFAIL = 2#u16 := by
  unfold responder.write.SERVFAIL; rfl

theorem SERVFAIL_val : responder.write.SERVFAIL.val = 2 := by
  rw [SERVFAIL_eq]; rfl

/-- `NXDOMAIN`, RCODE 3: name error. -/
theorem NXDOMAIN_eq : responder.write.NXDOMAIN = 3#u16 := by
  unfold responder.write.NXDOMAIN; rfl

theorem NXDOMAIN_val : responder.write.NXDOMAIN.val = 3 := by
  rw [NXDOMAIN_eq]; rfl

/-- `NOTIMP`, RCODE 4: not implemented. -/
theorem NOTIMP_eq : responder.write.NOTIMP = 4#u16 := by
  unfold responder.write.NOTIMP; rfl

theorem NOTIMP_val : responder.write.NOTIMP.val = 4 := by
  rw [NOTIMP_eq]; rfl

/-- `REFUSED`, RCODE 5: refused. -/
theorem REFUSED_eq : responder.write.REFUSED = 5#u16 := by
  unfold responder.write.REFUSED; rfl

theorem REFUSED_val : responder.write.REFUSED.val = 5 := by
  rw [REFUSED_eq]; rfl

/-- `YXDOMAIN`, RCODE 6: name exists when it should not (RFC 6672 2.2). -/
theorem YXDOMAIN_eq : responder.write.YXDOMAIN = 6#u16 := by
  unfold responder.write.YXDOMAIN; rfl

theorem YXDOMAIN_val : responder.write.YXDOMAIN.val = 6 := by
  rw [YXDOMAIN_eq]; rfl

/-- `BADVERS`, RCODE 16: bad OPT version (RFC 6891 9). -/
theorem BADVERS_eq : responder.write.BADVERS = 16#u16 := by
  unfold responder.write.BADVERS; rfl

theorem BADVERS_val : responder.write.BADVERS.val = 16 := by
  rw [BADVERS_eq]; rfl


end DnsEffect.Responder.Write
