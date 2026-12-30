import Dns.Spec.NameText
import FictionetEngineDns.Groups.names_Name_from_text_loop

/-! # What a DNS name reader must return -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsName.Text

abbrev Reader := Str → Result (core.result.Result names.Name names.NameError)

def octets (bs : List U8) : Dns.Bytes :=
  bs.map (fun b => UInt8.ofBitVec b.bv)

/-- Compare the uncompressed name through the root, excluding unused storage. -/
def wire (nm : names.Name) : Dns.Bytes :=
  octets (nm.wire.val.take nm.len.val)

/-- The reader returns on every input. Each success gives exactly the labels
the text spells, in order and with their original case. Every spelling within
the label and name limits must succeed, so refusal requires a malformed
spelling or a length violation. Which error a refusal carries is unspecified. -/
def Reads (read : Reader) : Prop :=
  ∀ text, ∃ reply, read text = ok reply ∧
    (∀ nm, reply = .Ok nm → ∃ n : Dns.Name,
      Dns.NameText.Spells (octets text.val) n ∧ n.Valid ∧ wire nm = n.flat) ∧
    ∀ n : Dns.Name, Dns.NameText.Spells (octets text.val) n → n.Valid →
      ∃ nm, reply = .Ok nm ∧ wire nm = n.flat

def FromText : Prop := Reads names.Name.from_text

end DnsName.Text
