import FictionetEngineDns

/-! # The TYPE values the store names

`responder::store`'s TYPE constants (RFC 1035 3.2.2, RFC 3596 2.1, RFC 2782,
RFC 6672 2.1, RFC 4034 5, RFC 2535 5.2), each as its value. -/

open Aeneas Aeneas.Std fictionet_engine_dns

namespace DnsEffect.Responder.Store

theorem A_eq : responder.store.A = 1#u16 := by unfold responder.store.A; rfl
theorem NS_eq : responder.store.NS = 2#u16 := by unfold responder.store.NS; rfl
theorem CNAME_eq : responder.store.CNAME = 5#u16 := by unfold responder.store.CNAME; rfl
theorem SOA_eq : responder.store.SOA = 6#u16 := by unfold responder.store.SOA; rfl
theorem MX_eq : responder.store.MX = 15#u16 := by unfold responder.store.MX; rfl
theorem AAAA_eq : responder.store.AAAA = 28#u16 := by unfold responder.store.AAAA; rfl
theorem NXT_eq : responder.store.NXT = 30#u16 := by unfold responder.store.NXT; rfl
theorem SRV_eq : responder.store.SRV = 33#u16 := by unfold responder.store.SRV; rfl
theorem DNAME_eq : responder.store.DNAME = 39#u16 := by unfold responder.store.DNAME; rfl
theorem DS_eq : responder.store.DS = 43#u16 := by unfold responder.store.DS; rfl

theorem A_val : responder.store.A.val = 1 := by rw [A_eq]; rfl
theorem NS_val : responder.store.NS.val = 2 := by rw [NS_eq]; rfl
theorem CNAME_val : responder.store.CNAME.val = 5 := by rw [CNAME_eq]; rfl
theorem SOA_val : responder.store.SOA.val = 6 := by rw [SOA_eq]; rfl
theorem MX_val : responder.store.MX.val = 15 := by rw [MX_eq]; rfl
theorem AAAA_val : responder.store.AAAA.val = 28 := by rw [AAAA_eq]; rfl
theorem NXT_val : responder.store.NXT.val = 30 := by rw [NXT_eq]; rfl
theorem SRV_val : responder.store.SRV.val = 33 := by rw [SRV_eq]; rfl
theorem DNAME_val : responder.store.DNAME.val = 39 := by rw [DNAME_eq]; rfl
theorem DS_val : responder.store.DS.val = 43 := by rw [DS_eq]; rfl

end DnsEffect.Responder.Store
