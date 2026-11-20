import FictionetProtoDns
import DnsProtoSpec
import Library

/-! # RDATA layouts on receipt: the translated table against the spec

One table drives the translated reader and writer: `rdata_layout`, keyed
on TYPE and CLASS, gives the fixed octets before the name fields, how many
name fields, what follows them, and whether a name may end in a pointer.
`DataRule::new` builds the reader's rule from it.

RFC 2782 gives SRV RDATA as priority, weight and port (six octets), then the
target, a domain name. The spec reads it with `rdataFormat 33 _ = .srv` and
`extensionLayout _ .srv _ _ = (6, 1)`: six fixed octets, then one name
field, then nothing (`expectEnd`). For the receiver profile the engine uses
(`ReceiverDecodes true`, RFC 3597 section 4), the target may be compressed
(`RDataFormat.legacy .srv`), and its literal labels are prior occurrences.
The translated table row for type 33 in any class is the same
(`rdata_layout_srv`), and `DataRule::new` reads the RDATA as `Names` with 6
octets to skip, one name that may be compressed, and no tail
(`dataRule_new_srv`), the name read by a `NameScan` from the seventh octet.
`DataRule::finish` on such a rule accepts only once the six octets and the
name are read and nothing is left (`finish_names_fixed`). So RDATA shorter
than the six fixed octets and a name, the empty RDATA among them, is
refused by both the translation and the spec (`srv_empty_refused`).

RFC 6672 section 2.1 gives DNAME RDATA as one domain name. The spec reads it
as one name field filling RDATA (`extensionLayout .dname = (0, 1)`, then
`expectEnd`), with an empty table: DNAME is not a legacy format, so a
pointer in it is refused. The translated row for type 39 is the same
(`dname_layout`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dns

namespace DnsSrvReceive

/-- The spec's format and layout for type 33 in every class. -/
theorem spec_srv_layout (cls : Nat) (msg : Dns.Bytes) (s e : Nat) :
    Dns.rdataFormat 33 cls = .srv ∧ Dns.extensionLayout msg .srv s e = .ok (6, 1) ∧
      Dns.RDataFormat.legacy .srv = true := by
  refine ⟨?_, rfl, rfl⟩
  simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
    Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
    Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
    Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]

/-- The translated row of type 33, in every class: six fixed octets, one
name that may be compressed, no tail. -/
theorem rdata_layout_srv (cls : U16) :
    dns_message.rdata_layout 33#u16 cls =
      ok (some { skip := 6#u8, names := 1#u8, tail := .Fixed 0#u8,
        compressed := .Allowed }) := by
  rfl

/-- DNAME (RFC 6672 section 2.1): the translated row of type 39, in every
class, is one name field filling RDATA that may not end in a pointer; the
spec reads type 39 as `.dname`, one name field after no fixed octets, not
a legacy format. -/
theorem dname_layout (cls : U16) (msg : Dns.Bytes) (s e : Nat) :
    dns_message.rdata_layout 39#u16 cls =
        ok (some { skip := 0#u8, names := 1#u8, tail := .Fixed 0#u8,
          compressed := .Refused }) ∧
      Dns.rdataFormat 39 cls.val = .dname ∧ Dns.extensionLayout msg .dname s e = .ok (0, 1) ∧
      Dns.RDataFormat.legacy .dname = false := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
    Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
    Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
    Dns.RRType.mx, Dns.RRType.txt, Dns.RRType.aaaa]

theorem checked_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Usize, Usize.checked_add a b = some z ∧ z.val = a.val + b.val := by
  have hs := Usize.checked_add_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

/-- `DataRule::new` for type 33, in every class and for every RDLENGTH,
reads the RDATA as six fixed octets and one name field starting at the
seventh octet, which may be compressed (RFC 2782; the spec's
`extensionLayout .srv` and `RDataFormat.legacy .srv`). -/
theorem dataRule_new_srv (cls : U16) (length start : Usize) (h : start.val + 6 ≤ Usize.max) :
    ∃ ns : dns_message.NameScan,
      dns_message.DataRule.new 33#u16 cls length start =
        ok (.Ok (.Names 6#u8 1#u8 (.Fixed 0#u8) ns)) ∧ ns.start.val = start.val + 6 ∧
        ns.compressed = .Allowed := by
  obtain ⟨z, hz, hzv⟩ := checked_add_ok start (core.convert.num.FromUsizeU8.from 6#u8)
    (by rw [core.convert.num.FromUsizeU8.from_val_eq]; simpa using h)
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hzv
  obtain ⟨ns, hns, hstart, hcomp⟩ : ∃ ns, dns_message.NameScan.new z .Allowed = ok ns ∧
      ns.start = z ∧ ns.compressed = .Allowed := ⟨_, rfl, rfl, rfl⟩
  refine ⟨ns, ?_, by rw [hstart]; simpa using hzv, hcomp⟩
  have tail :
      (do
        let o ← dns_message.rdata_layout 33#u16 cls
        match o with
        | none => ok (core.result.Result.Ok dns_message.DataRule.Opaque)
        | some layout =>
          let tr ← dns_message.TailRule.new layout.tail
          let i ← lift (core.convert.num.FromUsizeU8.from layout.skip)
          let o1 ← lift (Usize.checked_add start i)
          let r ← core.option.Option.ok_or o1 dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let ns ← dns_message.NameScan.new val layout.compressed
            ok (core.result.Result.Ok (dns_message.DataRule.Names layout.skip layout.names tr
              ns))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) =
        ok (.Ok (.Names 6#u8 1#u8 (.Fixed 0#u8) ns)) := by
    simp [rdata_layout_srv, dns_message.TailRule.new, lift, hz, Library.result_branch_ok, hns]
  unfold dns_message.DataRule.new
  rw [if_neg (by decide)]
  split
  · rename_i heq
    exact absurd heq (by decide)
  · rename_i heq
    exact absurd heq (by decide)
  rw [bind_ok, if_neg (by decide)]
  split
  · split
    · rename_i heq
      exact absurd heq (by decide)
    · rename_i heq
      exact absurd heq (by decide)
    · rename_i heq
      exact absurd heq (by decide)
    rw [bind_ok, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    exact tail
  · rw [if_neg (by decide)]
    exact tail

/-- `DataRule::finish` on a names rule with a fixed tail accepts exactly
when the fixed octets, the names and the tail have all been read. -/
theorem finish_names_fixed (skip left t : U8) (ns : dns_message.NameScan) :
    dns_message.DataRule.finish (.Names skip left (.Fixed t) ns) =
      ok (if skip = 0#u8 ∧ left = 0#u8 ∧ t = 0#u8 then .Ok () else .Err .Rdata) := by
  unfold dns_message.DataRule.finish dns_message.TailRule.finish
  by_cases h1 : skip = 0#u8 <;> by_cases h2 : left = 0#u8 <;> by_cases h3 : t = 0#u8 <;>
    simp [h1, h2, h3]

/-- The spec refuses SRV RDATA with fewer than its six fixed octets
(RFC 2782), in both receiver profiles. -/
theorem spec_srv_short (msg : Dns.Bytes) (opq : Bool) (tbl : Dns.Table) (s e : Nat)
    (h : e < s + 6) :
    Dns.decodeRData msg opq tbl .srv s e = .error .rdataLengthMismatch := by
  simp [Dns.decodeRData, Dns.decodeExtension, Dns.extensionLayout, h]
  rfl

/-- Empty SRV RDATA (RDLENGTH 0): the translated receiver finishes the
record at once with the rule `DataRule::new` chose, and refuses it; the
spec refuses it too. -/
theorem srv_empty_refused (cls : U16) (start : Usize) (h : start.val + 6 ≤ Usize.max) :
    (∃ rule, dns_message.DataRule.new 33#u16 cls 0#usize start = ok (.Ok rule) ∧
      dns_message.DataRule.finish rule = ok (.Err .Rdata)) ∧
    ∀ msg opq tbl s, Dns.decodeRData msg opq tbl (Dns.rdataFormat 33 cls.val) s s =
      .error .rdataLengthMismatch := by
  obtain ⟨ns, hn, _⟩ := dataRule_new_srv cls 0#usize start h
  refine ⟨⟨_, hn, ?_⟩, fun msg opq tbl s => ?_⟩
  · rw [finish_names_fixed]
    simp
  · rw [(spec_srv_layout cls.val msg s s).1]
    exact spec_srv_short msg opq tbl s s (by omega)

#print axioms spec_srv_layout
#print axioms rdata_layout_srv
#print axioms dname_layout
#print axioms dataRule_new_srv
#print axioms finish_names_fixed
#print axioms spec_srv_short
#print axioms srv_empty_refused

end DnsSrvReceive
