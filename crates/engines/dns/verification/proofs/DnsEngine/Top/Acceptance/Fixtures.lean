import Dns.Facts.ProtoSpec
import DnsEngine.Record.Build

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsEngineAcceptance

/-! ## Concrete fixtures for witnesses and refutations -/

def sl {T : Type} (l : List T) (h : l.length ≤ Usize.max := by decide) : Slice T :=
  ⟨_, Aeneas.Data.ListN.ListN.fromList l, h⟩

@[simp] theorem sl_val {T : Type} (l : List T) (h : l.length ≤ Usize.max) :
    (sl l h).val = l := by
  simp only [sl, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse]

def addr192 : Address := .V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8] (by decide))

def ep1 : Endpoint := ⟨addr192, 1#u16⟩

/-- A query to the broadcast address of 192.0.2.0/24, port 53. -/
def epBcast : Endpoint :=
  ⟨.V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, 255#u8] (by decide)), 53#u16⟩

/-- A server holding only 192.0.2.1. -/
def ownSl : Slice Address := sl [addr192] (by simp; scalar_tac)

def rootWire : Array U8 255#usize :=
  Array.repeat 255#usize 0#u8

def rootNm : names.Name := { names.Name.ROOT with len := 1#u8, wire := rootWire }

def badExtNm : names.Name :=
  { names.Name.ROOT with
    len := 2#u8
    wire := Array.make 255#usize (64#u8 :: List.replicate 254 0#u8)
      (by rw [List.length_cons, List.length_replicate]; rfl) }

def exLowerList : List U8 := [2#u8, 101#u8, 120#u8, 0#u8]
def exUpperList : List U8 := [2#u8, 69#u8, 88#u8, 0#u8]
def wwwExList : List U8 := [3#u8, 119#u8, 119#u8, 119#u8, 2#u8, 101#u8, 120#u8, 0#u8]

def exLowerSl : Slice U8 := sl exLowerList (by simp [exLowerList]; scalar_tac)
def exUpperSl : Slice U8 := sl exUpperList (by simp [exUpperList]; scalar_tac)
def wwwExSl : Slice U8 := sl wwwExList (by simp [wwwExList]; scalar_tac)

def exLowerN : Dns.Name := [[101, 120]]
def exUpperN : Dns.Name := [[69, 88]]
def wwwExN : Dns.Name := [[119, 119, 119], [101, 120]]

def sampleDnsQ1 : Dns.Question :=
  { qname := [], qtype := ⟨1, by decide⟩, qclass := ⟨1, by decide⟩ }

end DnsEngineAcceptance
