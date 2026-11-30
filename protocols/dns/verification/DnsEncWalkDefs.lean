import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec

/-! # The encoder's pass over RDATA: what it does octet by octet

`Message::emitter` checks each record's RDATA, and `WriteMessage` lays it
out, with one pass (`rdata_check`, `rdata_walk`) under the reader's rule
for the record's TYPE and CLASS (`DataRule`): runs of octets outside name
fields (`Walk::octets`, `Walk::run`: `DataRule::skip` over all but the
last octet of a run, `DataRule::plain_byte` on the last), each name field
taken whole (`expand`, `name_size`, then `DataRule::name_taken`), then the
octets after the names, and `DataRule::finish` at the end of RDATA.

`Clean` is `plain_byte` taken one octet at a time, with no state before an
octet at a name field; `WalkPath` is the shape of a whole pass over RDATA
in place: clean octets, up to two name fields written in full (read by the
RFC spec with no table, `Dns.decodeName B []`), clean octets, and the rule
accepting at the end. The per-format lemmas show each format's RDATA
written in full takes such a path; `octets_clean` and the pass lemmas turn
a path into what `rdata_check` and `rdata_walk` return. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncWalk

/-- `plain_byte` over the octets of `xs`, the first at offset `a`, each
accepted, from `r` to `r'`; no state before an octet is at a name field or
failed. -/
inductive Clean : dns_message.DataRule → Usize → List U8 → dns_message.DataRule → Prop
  | nil (r : dns_message.DataRule) (a : Usize) : Clean r a [] r
  | cons (r : dns_message.DataRule) (a a1 : Usize) (b : U8) (xs : List U8)
      (r1 r' : dns_message.DataRule)
      (hnf : ∀ e, r ≠ .Failed e)
      (hn : dns_message.DataRule.at_name r = ok false)
      (hp : dns_message.DataRule.plain_byte r b a = ok (.Ok (), r1))
      (ha : a1.val = a.val + 1)
      (h : Clean r1 a1 xs r') : Clean r a (b :: xs) r'

/-- The octets of `bytes` from `a`, `n` of them. -/
def octs (bytes : Slice U8) (a n : Nat) : List U8 := (bytes.val.drop a).take n

/-- Translated octets as the spec's octets. -/
def spec (bytes : Slice U8) : Dns.Bytes := bytes.val.map (fun b : U8 => UInt8.ofBitVec b.bv)

/-- Zero, one or two name fields in a row from `p`, each written in full
(the spec reads it with no table), inside `[p, e)`, the last ending at `q`;
`r` is the rule before them and `r'` after (`name_taken` at each field's
end). -/
inductive NamesPath (bytes : Slice U8) (e : Nat) :
    Nat → dns_message.DataRule → Nat → Nat → dns_message.DataRule → Prop
  | nil (p : Nat) (r : dns_message.DataRule) : NamesPath bytes e 0 r p p r
  | cons (k : Nat) (r r1 r' : dns_message.DataRule) (p p1 q : Nat) (n : Dns.Name) (t : Dns.Table)
      (hat : dns_message.DataRule.at_name r = ok true)
      (hd : Dns.decodeName (spec bytes) [] e p = .ok (n, p1, t))
      (hu : p1 ≤ Usize.max)
      (htk : dns_message.DataRule.name_taken r ⟨BitVec.ofNat _ p1⟩ = ok r1)
      (h : NamesPath bytes e k r1 p1 q r') : NamesPath bytes e (k + 1) r p q r'

/-- A whole pass over RDATA in place `[s, e)` from rule `r0`, the shape
`rdata_check` and `rdata_walk` follow: clean octets up to the first name
field or the end (`p`); `k ≤ 2` name fields from `p`, ending at `q`;
clean octets from `q` to the end; the rule accepts there. The rule is at
no name field after the names when fewer than two were taken
(`rdata_check` asks `at_name` again only then). -/
def WalkPath (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule) : Prop :=
  ∃ (p q k : Nat) (r1 r2 r3 : dns_message.DataRule),
    k ≤ 2 ∧ s ≤ p ∧ q ≤ e ∧
    Clean r0 ⟨BitVec.ofNat _ s⟩ (octs bytes s (p - s)) r1 ∧
    (p = e ∨ dns_message.DataRule.at_name r1 = ok true) ∧
    NamesPath bytes e k r1 p q r2 ∧
    (k < 2 → dns_message.DataRule.at_name r2 = ok false) ∧
    Clean r2 ⟨BitVec.ofNat _ q⟩ (octs bytes q (e - q)) r3 ∧
    dns_message.DataRule.finish r3 = ok (.Ok ())

end DnsEncWalk
