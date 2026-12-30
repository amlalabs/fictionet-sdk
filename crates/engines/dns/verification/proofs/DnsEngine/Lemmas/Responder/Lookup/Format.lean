import Dns.Spec.Wire
import FictionetEngineDns

/-! # The TYPE of an RR from the format of its RDATA -/

namespace DnsResponderLookupSets

/-- The TYPE whose RDATA format is `f` (NS, MD, MF, MB or MX). -/
theorem fmt_kind_one (T C n : Nat) (f : Dns.RDataFormat)
    (hf : f = .ns ∧ n = 2 ∨ f = .md ∧ n = 3 ∨ f = .mf ∧ n = 4 ∨ f = .mb ∧ n = 7 ∨ f = .mx ∧ n = 15)
    (h : Dns.rdataFormat T C = f) : T = n := by
  unfold Dns.rdataFormat at h
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [ite_eq_iff, reduceCtorEq, and_false, or_false, false_or, and_true] at h <;>
    simp only [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx] at h <;> omega

structure FmtKind (T C : Nat) : Prop where
  ns : Dns.rdataFormat T C = .ns → T = 2
  md : Dns.rdataFormat T C = .md → T = 3
  mf : Dns.rdataFormat T C = .mf → T = 4
  mb : Dns.rdataFormat T C = .mb → T = 7
  mx : Dns.rdataFormat T C = .mx → T = 15

theorem fmt_kind (T C : Nat) : FmtKind T C := {
  ns := fmt_kind_one T C 2 .ns (by simp),
  md := fmt_kind_one T C 3 .md (by simp),
  mf := fmt_kind_one T C 4 .mf (by simp),
  mb := fmt_kind_one T C 7 .mb (by simp),
  mx := fmt_kind_one T C 15 .mx (by simp) }

theorem rdataFormat_srv (C : Nat) : Dns.rdataFormat 33 C = (if C = Dns.RRClass.inet then .srv else .unknown) := by
  unfold Dns.rdataFormat
  simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname,
      Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr, Dns.RRType.null, Dns.RRType.wks,
      Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo, Dns.RRType.mx, Dns.RRType.txt,
      Dns.RRType.aaaa]

/-- An RR whose RDATA is an NS target is an NS RR. -/
theorem type_of_ns {x : Dns.RR} {t : Dns.Name}
    (hfits : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata) (hrd : x.rdata = .ns t) :
    x.type.val = 2 := by
  rw [hrd] at hfits
  generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
  cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
  exact (fmt_kind _ _).ns hfm

end DnsResponderLookupSets
