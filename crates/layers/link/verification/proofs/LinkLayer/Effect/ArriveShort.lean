import FictionetLayerLink
import Library

/-! # `Link::arrive_short`, the one place proofs read it

A complete short frame on no VLAN, for this station or for a group, goes to
`Link::client`. Any other is dropped, and the link stays as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- Result of `Link::arrive`. -/
abbrev ArriveOut (M A N O N6 R6 D6 Ow OU : Type) :=
  fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
    fictionet_interface_frames.Device ×
  Link M A N O N6 R6 D6 Ow OU

/-- What a short frame gives `Link::client`: its sender, type, destination
kind and data. -/
abbrev ShortRead :=
  Std.Array U8 6#usize × U16 × fictionet_interface_packets.LinkCast × Slice U8

/-- A dropped short frame leaves the link as it was; any other goes to `Link::client`. -/
def shortAnswer (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (s : Link M A N O N6 R6 D6 Ow OU) :
    Option ShortRead → Result (ArriveOut M A N O N6 R6 D6 Ow OU)
  | none => ok (.Done, s)
  | some (source, kind, cast, data) => Link.client mem s source kind cast data

/-- `call` reads the link's station address and nothing else of the link. -/
private def ByAddress (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (address : Std.Array U8 6#usize)
    (call : Link M A N O N6 R6 D6 Ow OU → Result (ArriveOut M A N O N6 R6 D6 Ow OU)) : Prop :=
  ∃ read : Result (Option ShortRead), ∀ s, s.address = address → call s = Std.bind read (shortAnswer mem s)

private theorem ByAddress.bind {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {address : Std.Array U8 6#usize}
    {α : Type} {first : Link M A N O N6 R6 D6 Ow OU → Result α} (value : Result α)
    (same : ∀ s, s.address = address → first s = value)
    {next : α → Link M A N O N6 R6 D6 Ow OU → Result (ArriveOut M A N O N6 R6 D6 Ow OU)}
    (rest : ∀ a, ByAddress mem address (next a)) :
    ByAddress mem address (fun s => Std.bind (first s) fun a => next a s) := by
  choose read reads using rest
  refine ⟨Std.bind value read, fun s own => ?_⟩
  simp only [same s own, fun a => reads a s own]
  exact (Std.bind_assoc ..).symm

private theorem ByAddress.drop {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {address : Std.Array U8 6#usize} :
    ByAddress mem address (fun s => ok (.Done, s)) :=
  ⟨ok none, fun _ _ => by rw [Std.bind_ok]; rfl⟩

private theorem ByAddress.client {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {address : Std.Array U8 6#usize}
    (source : Std.Array U8 6#usize) (kind : U16) (cast : fictionet_interface_packets.LinkCast) (data : Slice U8) :
    ByAddress mem address (fun s => Link.client mem s source kind cast data) :=
  ⟨ok (some (source, kind, cast, data)), fun _ _ => by rw [Std.bind_ok]; rfl⟩

/-- What `Link::arrive_short` hands on depends on the link's station address alone. -/
theorem arrive_short_reads (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (address : Std.Array U8 6#usize)
    (octets : Slice U8) :
    ∃ read : Result (Option ShortRead), ∀ s : Link M A N O N6 R6 D6 Ow OU, s.address = address →
      Link.arrive_short mem s octets = Std.bind read (shortAnswer mem s) := by
  unfold Link.arrive_short
  show ByAddress mem address _
  repeat' first
    | exact ByAddress.drop
    | exact ByAddress.client _ _ _ _
    | refine ByAddress.bind _ (fun _ own => by first | rfl | rw [own]) fun _ => ?_
    | split

private theorem index_read {s : Slice U8} {i : Usize} {v : U8} (run : Slice.index_usize s i = ok v) :
    s.val[i.val]? = some v := by
  unfold Slice.index_usize at run
  rw [Slice.getElem?_Usize_eq] at run
  split at run
  · simp at run
  · rename_i read
    rw [read, Library.ok_inj run]

/-- What `Link::arrive_short` answers: nothing and the link as it was, or
what `Link::client` answers for a frame whose first six octets, its
destination, are a group's address or this station's. -/
theorem arrive_short_outcome {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s : Link M A N O N6 R6 D6 Ow OU} {octets : Slice U8} {res : ArriveOut M A N O N6 R6 D6 Ow OU}
    (run : Link.arrive_short mem s octets = ok res) :
    res = (.Done, s) ∨ ∃ (destination source : Std.Array U8 6#usize) (kind : U16)
      (cast : fictionet_interface_packets.LinkCast) (bytes : Slice U8),
      octets.val.take 6 = destination.val ∧ cast_of destination = ok cast ∧
      (cast = .Unicast → core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
        destination s.address = ok false) ∧
      Link.client mem s source kind cast bytes = ok res := by
  have six {a b c d e f : U8} (r0 : octets.val[0]? = some a) (r1 : octets.val[1]? = some b)
      (r2 : octets.val[2]? = some c) (r3 : octets.val[3]? = some d) (r4 : octets.val[4]? = some e)
      (r5 : octets.val[5]? = some f) :
      octets.val.take 6 = (Std.Array.make 6#usize [a, b, c, d, e, f]).val := by
    change _ = [a, b, c, d, e, f]
    apply List.ext_getElem?
    intro i
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      simp [*]
  unfold Link.arrive_short at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · iterate 7 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · exact Or.inl (Library.ok_inj run).symm
      · iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r0, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r1, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r2, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r3, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r4, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, r5, run⟩ := Library.bind_ok_inv run
        iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨cast, casting, run⟩ := Library.bind_ok_inv run
        obtain ⟨alone, single, run⟩ := Library.bind_ok_inv run
        obtain ⟨away, differs, run⟩ := Library.bind_ok_inv run
        split at run
        · exact Or.inl (Library.ok_inj run).symm
        · rename_i taken
          obtain ⟨bytes, -, run⟩ := Library.bind_ok_inv run
          refine Or.inr ⟨_, _, _, cast, bytes, six (index_read r0) (index_read r1) (index_read r2)
            (index_read r3) (index_read r4) (index_read r5), casting, fun unicast => ?_, run⟩
          subst unicast
          cases Library.ok_inj single
          simpa using (Bool.eq_false_iff.mpr taken) ▸ differs
    · obtain ⟨_, r0, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, r1, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, r2, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, r3, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, r4, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, r5, run⟩ := Library.bind_ok_inv run
      iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨cast, casting, run⟩ := Library.bind_ok_inv run
      obtain ⟨alone, single, run⟩ := Library.bind_ok_inv run
      obtain ⟨away, differs, run⟩ := Library.bind_ok_inv run
      split at run
      · exact Or.inl (Library.ok_inj run).symm
      · rename_i taken
        obtain ⟨bytes, -, run⟩ := Library.bind_ok_inv run
        refine Or.inr ⟨_, _, _, cast, bytes, six (index_read r0) (index_read r1) (index_read r2)
          (index_read r3) (index_read r4) (index_read r5), casting, fun unicast => ?_, run⟩
        subst unicast
        cases Library.ok_inj single
        simpa using (Bool.eq_false_iff.mpr taken) ▸ differs
  · exact Or.inl (Library.ok_inj run).symm

/-- A short frame either goes to the same client as a decoded frame, or
is dropped without changing the link. -/
theorem arrive_short_client_or_drop {mem : memory.Memory M A N O N6 R6 D6 Ow OU}
    {s : Link M A N O N6 R6 D6 Ow OU} {octets : Slice U8} {res : ArriveOut M A N O N6 R6 D6 Ow OU}
    (run : Link.arrive_short mem s octets = ok res) :
    res = (.Done, s) ∨ ∃ source kind cast bytes, Link.client mem s source kind cast bytes = ok res := by
  rcases arrive_short_outcome run with dropped | ⟨_, source, kind, cast, bytes, _, _, _, passed⟩
  · exact Or.inl dropped
  · exact Or.inr ⟨source, kind, cast, bytes, passed⟩

end LinkEffect
