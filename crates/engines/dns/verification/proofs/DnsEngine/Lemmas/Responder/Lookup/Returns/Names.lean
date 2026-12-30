import DnsEngine.Lemmas.Names.Anywhere
import DnsEngine.Lemmas.Responder.Lookup.Built.Follow
import DnsEngine.Lemmas.Responder.Store.SameData
import DnsEngine.Lemmas.Responder.Lookup.Absent.Base

/-! # Reading a valid name returns

The lookup reads names in the stage and in the store's octets. Each function that reads a name returns if a valid name is there. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The valid name `n` is in `x` at `a`, in wire form without compression. -/
structure NameHere (x : Slice U8) (a : Usize) (n : Dns.Name) : Prop where
  valid : n.Valid
  at_ : Dns.Wire.At (wireOf x.val) a.val n.flat

theorem NameHere.starts {x : Slice U8} {a : Usize} {n : Dns.Name} (here : NameHere x a n) :
    ∃ rest, (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest :=
  DnsResponderLookupExact.drop_of_at' here.at_

/-- A name in the staged octets is in the stage. -/
theorem NameHere.staged {st : Slice U8} {k : Nat} {a : Usize} {n : Dns.Name} (valid : n.Valid)
    (at_ : Dns.Wire.At (wireOf (st.val.take k)) a.val n.flat) : NameHere st a n :=
  ⟨valid, at_prefix (List.take_prefix _ _) at_⟩

/-- A name of a store row is in the store's octets. -/
theorem NameHere.stored {s : responder.Server M Z R B O S X} {oc : Slice U8} {limit : Nat} {a length : Usize} {n : Dns.Name}
    (same : octetsOf MI s = wireOf oc.val) (at_ : NameAt (octetsOf MI s) limit a.val length.val n) : NameHere oc a n :=
  ⟨at_.1, by rw [← same]; exact at_of_slice at_.2.2.2⟩

theorem labels_returns {x : Slice U8} {a : Usize} {n : Dns.Name} (here : NameHere x a n) :
    ∃ labels, zones.labels x a = ok labels ∧ labels.val = n.length := by
  obtain ⟨_, starts⟩ := here.starts
  exact DnsEngineNames.zones_labels_rfc x a n _ here.valid starts

/-- Going past `k` of a name's labels gives the place of the rest of the name. -/
theorem skip_returns {x : Slice U8} {a k : Usize} {n : Dns.Name} (here : NameHere x a n) (few : k.val ≤ n.length) :
    ∃ rest, zones.skip x a k = ok rest ∧ NameHere x rest (n.drop k.val) ∧
      rest.val + (Dns.Name.flat (n.drop k.val)).length = a.val + n.flat.length := by
  obtain ⟨after, starts⟩ := here.starts
  obtain ⟨rest, run, at_⟩ := skip_spec x a k n after few here.valid.1 starts
  have before := congrArg List.length starts
  have behind := congrArg List.length at_
  have some := DnsResponderLookupExact.flat_pos n
  have some' := DnsResponderLookupExact.flat_pos (n.drop k.val)
  simp only [List.length_map, List.length_drop, List.length_append] at before behind
  exact ⟨rest, run, ⟨DnsResponderLookupAbsent.valid_drop here.valid _, after, by rw [wireOf, ← List.map_drop]; exact at_⟩, by omega⟩

/-- A name that the lookup staged is in the stage, inside the staged octets. -/
theorem named_here (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {a length : Usize} (named : NameIn MI s rp a length) :
    ∃ st n, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st ∧ NameHere st a n ∧ length.val = n.flat.length ∧
      a.val + length.val ≤ min rp.staged.val st.length := by
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  obtain ⟨n, valid, isLength, at_⟩ := named
  have ends := at_length (at_ st view) (DnsResponderLookupExact.flat_pos n)
  rw [wireOf_length, List.length_take] at ends
  exact ⟨st, n, view, .staged valid (at_ st view), isLength, by rw [isLength]; exact ends⟩

end DnsResponderLookupReturns
