import DnsName.Top.FromText

/-! # A valid name can be the wrong name

Each reader changes just the answer for `A\046.B`. The first label is
capital A followed by a dot, the second is capital B.
-/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text.Wrong

def input : Str :=
  ⟨_, Data.ListN.ListN.fromList [65#u8, 92#u8, 48#u8, 52#u8, 54#u8, 46#u8, 66#u8], by scalar_tac⟩

def spelling : Spelling :=
  ⟨[[.literal 65, .decimal 46], [.literal 66]], false⟩

private def pack (n : Dns.Name) (fits : n.flat.length ≤ 255) : names.Name where
  len := ⟨n.flat.length.toUInt8.toBitVec⟩
  wire := Array.make 255#usize
    (n.flat.map (fun b => ⟨b.toBitVec⟩) ++ List.replicate (255 - n.flat.length) 0#u8)
    (by rw [List.length_append, List.length_map, List.length_replicate, Nat.add_sub_of_le fits]
        rfl)

def substitute (nm : names.Name) : Reader := fun text =>
  if text.val = input.val then ok (.Ok nm) else names.Name.from_text text

/-- Substituting this valid name for the answer to the sample is enough
to break the statement, even if every other call is unchanged. -/
def Refuted (n : Dns.Name) : Prop :=
  n.Valid ∧ ∃ nm, wire nm = n.flat ∧ ¬ Reads (substitute nm)

private theorem rejects (n : Dns.Name) (valid : n.Valid)
    (diff : n.flat ≠ spelling.name.flat := by decide)
    (fits : n.flat.length ≤ 255 := by decide)
    (bytes : wire (pack n fits) = n.flat := by
      simp only [wire, pack, Array.make_val]
      rfl) : Refuted n := by
  refine ⟨valid, pack n fits, bytes, ?_⟩
  intro h
  obtain ⟨r, hr, _, complete⟩ := h input
  have spelled : Spells (octets input.val) [[65, 46], [66]] := ⟨spelling, rfl, rfl, rfl⟩
  obtain ⟨nm, hr', correct⟩ := complete _ spelled
    (by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength])
  simp only [substitute, ↓reduceIte, hr', ok.injEq] at hr
  cases hr
  exact diff (bytes.symm.trans correct)

theorem leaves_escapes : Refuted (spelling.labels.map (List.flatMap Octet.text)) :=
  rejects [[65, 92, 48, 52, 54], [66]]
    (by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength])

theorem reverses_labels : Refuted spelling.name.reverse :=
  rejects [[66], [65, 46]]
    (by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength])

theorem drops_last : Refuted spelling.name.dropLast :=
  rejects [[65, 46]]
    (by simp [Dns.Name.Valid, Dns.Label.Valid, Dns.Name.wireLength])

end DnsName.Text.Wrong
