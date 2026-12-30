import DnsName.Top.TextInput
import Dns.Facts.NameBounds
import DnsEngine.Effect.Names.FromText

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text

open DnsEffect.Names

/-- At the next input position, all closed labels and the open label have
been written. The remaining bytes are still zero. -/
structure Written (a : Array U8 255#usize) (start stop pos : Nat)
    (d : Dns.Name) (l : Dns.Label) : Prop where
  opened : Open a start stop
  labels : ∀ label ∈ d, Dns.Label.Valid label
  index : start = (body d).length
  count : stop = start + 1 + l.length
  initial : pos = 0 ↔ d = [] ∧ l = []
  bytes : octets (a.val.take stop) = body d ++ (l.length.toUInt8 :: l)

theorem Written.first : Written (Array.repeat 255#usize 0#u8) 0 1 0 [] [] := by
  refine ⟨Open.first, by simp, rfl, rfl, by simp, ?_⟩
  rw [Array.repeat_val]
  rfl

variable {a : Array U8 255#usize} {start stop pos : Nat} {d : Dns.Name} {l : Dns.Label}

theorem Written.valid (h : Written a start stop pos d l) (ne : l ≠ []) :
    (d ++ [l] : Dns.Name).Valid := by
  have len := h.count
  have short := h.opened.short
  have space := h.opened.room (by have := List.length_pos_iff.mpr ne; omega)
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with m | m
    · exact h.labels _ m
    rw [List.mem_singleton.mp m]
    exact ⟨List.length_pos_iff.mpr ne, by omega⟩
  · rw [size, body_append, List.length_append, ← h.index]
    simp [body]
    omega

theorem Written.close (h : Written a start stop pos d l) (ne : l ≠ []) :
    octets (a.val.take (stop + 1)) = Dns.Name.flat (d ++ [l]) := by
  have space := h.opened.room (by have := List.length_pos_iff.mpr ne; have := h.count; omega)
  rw [List.take_add_one, h.opened.zeros _ (le_refl _) (by omega)]
  change octets (a.val.take stop ++ [0#u8]) = body (d ++ [l]) ++ [0]
  rw [body_append, show octets (a.val.take stop ++ [0#u8]) =
        octets (a.val.take stop) ++ [0] from List.map_append, h.bytes]
  simp [body]

theorem Written.dot (h : Written a start stop pos d l) (ne : l ≠ []) :
    Written a stop (stop + 1) (pos + 1) (d ++ [l]) [] := by
  refine ⟨h.opened.dot ?_, (h.valid ne).1, ?_, rfl, by simp, h.close ne⟩
  · have := List.length_pos_iff.mpr ne
    have := h.count
    omega
  · rw [body_append, List.length_append, ← h.index]
    simp [body]
    have := h.count
    omega

theorem Written.push {grown : Array U8 255#usize} {b tag : U8} {next : Nat}
    (h : Written a start stop pos d l) (ahead : pos < next)
    (short : stop - start ≤ 63) (space : stop + 1 < 255) (num : tag.val = stop - start)
    (write : grown.val = (a.val.set stop b).set start tag) :
    Written grown start (stop + 1) next d (l ++ [byte b]) := by
  have len := h.count
  refine ⟨h.opened.octet short space num write, h.labels, h.index,
    by simp; omega, by simp [show next ≠ 0 by omega], ?_⟩
  have read : grown.val[stop]? = some b := by
    have size : a.val.length = 255 := a.property
    rw [write, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  have tagByte : byte tag = (l ++ [byte b]).length.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp [Nat.toUInt8]
    omega
  rw [List.take_add_one, read, write, List.take_set, List.take_set_of_le (le_refl _)]
  unfold octets
  rw [List.map_append, List.map_set]
  have bytes := h.bytes
  unfold octets at bytes
  rw [bytes, List.set_append_right _ _ h.index.ge, h.index, Nat.sub_self]
  change (body d ++ byte tag :: l) ++ [byte b] = _
  simp [tagByte]

end DnsName.Text
