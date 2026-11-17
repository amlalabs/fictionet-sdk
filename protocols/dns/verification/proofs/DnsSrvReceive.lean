import FictionetProtoDns
import DnsProtoSpec
import Library

/-! # SRV on receipt: the translated layout against the spec

RFC 2782 gives SRV RDATA as priority, weight and port (six octets), then the
target, a domain name. The spec reads it with `rdataFormat 33 _ = .srv` and
`extensionLayout _ .srv _ _ = (6, 1)`: six fixed octets, then one name
field, then nothing (`expectEnd`). For the receiver profile the engine uses
(`ReceiverDecodes true`, RFC 3597 section 4), the target may be compressed
(`RDataFormat.legacy .srv`), and its literal labels are prior occurrences.

The translated receiver chooses the RDATA rule with `DataRule::new`: for
type 33 in any class it is `Names` with 6 octets to skip, one name, and no
tail (`dataRule_new_srv`), reading the name with a `NameScan` from the
seventh octet, the scan that records literal labels as prior occurrences
and follows pointers to them. `DataRule::finish` accepts only once the six
octets and the name are read and nothing is left (`finish_names`). So RDATA
shorter than the six fixed octets and a name, the empty RDATA among them,
is refused by both the translation and the spec (`srv_short_refused`). -/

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

/-- The translated layout of type 33: six fixed octets, one name, no tail. -/
theorem rdata_layout_srv : dns_message.rdata_layout 33#u16 = ok (some (6#u8, 1#u8, 0#u8)) := by
  rfl

theorem checked_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Usize, Usize.checked_add a b = some z ∧ z.val = a.val + b.val := by
  have hs := Usize.checked_add_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

/-- `DataRule::new` for type 33, in every class and for every RDLENGTH,
reads the RDATA as six fixed octets and one name field starting at the
seventh octet (RFC 2782; the spec's `extensionLayout .srv`). -/
theorem dataRule_new_srv (cls : U16) (length start : Usize) (h : start.val + 6 ≤ Usize.max) :
    ∃ ns : dns_message.NameScan,
      dns_message.DataRule.new 33#u16 cls length start =
        ok (.Ok (.Names 6#u8 1#u8 0#u8 ns)) ∧ ns.start.val = start.val + 6 := by
  obtain ⟨z, hz, hzv⟩ := checked_add_ok start (core.convert.num.FromUsizeU8.from 6#u8)
    (by rw [core.convert.num.FromUsizeU8.from_val_eq]; simpa using h)
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hzv
  obtain ⟨ns, hns, hstart⟩ : ∃ ns, dns_message.NameScan.new z = ok ns ∧ ns.start = z :=
    ⟨_, rfl, rfl⟩
  refine ⟨ns, ?_, by rw [hstart]; simpa using hzv⟩
  unfold dns_message.DataRule.new
  split
  · rename_i heq
    exact absurd heq (by decide)
  · rename_i heq
    exact absurd heq (by decide)
  rw [bind_ok]
  split
  · rename_i hf
    exact absurd hf (by decide)
  have tail :
      (do
        let o ← dns_message.rdata_layout 33#u16
        match o with
        | none => ok (core.result.Result.Ok dns_message.DataRule.Opaque)
        | some layout =>
          let (skip, left, tail) := layout
          let i ← lift (core.convert.num.FromUsizeU8.from skip)
          let o1 ← lift (Usize.checked_add start i)
          let r ← core.option.Option.ok_or o1 dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let ns ← dns_message.NameScan.new val
            ok (core.result.Result.Ok (dns_message.DataRule.Names skip left tail ns))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) =
        ok (.Ok (.Names 6#u8 1#u8 0#u8 ns)) := by
    simp [rdata_layout_srv, lift, hz, Library.result_branch_ok, hns]
  split
  · split
    · rename_i heq
      exact absurd heq (by decide)
    · rename_i heq
      exact absurd heq (by decide)
    · rename_i heq
      exact absurd heq (by decide)
    rw [bind_ok]
    split
    · rename_i hf
      exact absurd hf (by decide)
    exact tail
  · exact tail

/-- `DataRule::finish` on a names rule accepts exactly when the fixed
octets, the names and the tail have all been read. -/
theorem finish_names (skip left tail : U8) (ns : dns_message.NameScan) :
    dns_message.DataRule.finish (.Names skip left tail ns) =
      ok (if skip = 0#u8 ∧ left = 0#u8 ∧ tail = 0#u8 then .Ok () else .Err .Rdata) := by
  unfold dns_message.DataRule.finish
  by_cases h1 : skip = 0#u8 <;> by_cases h2 : left = 0#u8 <;> by_cases h3 : tail = 0#u8 <;>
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
spec refuses it too. A record of type 33 with RDLENGTH 0 used to complete
as opaque data. -/
theorem srv_empty_refused (cls : U16) (start : Usize) (h : start.val + 6 ≤ Usize.max) :
    (∃ rule, dns_message.DataRule.new 33#u16 cls 0#usize start = ok (.Ok rule) ∧
      dns_message.DataRule.finish rule = ok (.Err .Rdata)) ∧
    ∀ msg opq tbl s, Dns.decodeRData msg opq tbl (Dns.rdataFormat 33 cls.val) s s =
      .error .rdataLengthMismatch := by
  obtain ⟨ns, hn, _⟩ := dataRule_new_srv cls 0#usize start h
  refine ⟨⟨_, hn, ?_⟩, fun msg opq tbl s => ?_⟩
  · rw [finish_names]
    simp
  · rw [(spec_srv_layout cls.val msg s s).1]
    exact spec_srv_short msg opq tbl s s (by omega)

#print axioms spec_srv_layout
#print axioms rdata_layout_srv
#print axioms dataRule_new_srv
#print axioms finish_names
#print axioms spec_srv_short
#print axioms srv_empty_refused

end DnsSrvReceive
