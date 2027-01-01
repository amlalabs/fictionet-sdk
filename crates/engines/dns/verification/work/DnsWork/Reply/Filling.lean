import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData
import DnsEngine.Lemmas.Responder.Lookup.Full.Name
import DnsWork.Reply.Addresses
import FictionetEngineDnsCounted.responder_resolve_Server_additional

/-! # The answer while records are added to it

`additional` looks for the hosts that the records of the answer name. How much work that is depends on their TYPEs. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupSets
open DnsResponderLookupNegative (AInv)
open DnsResponderLookupExact (Cell)
open DnsResponderLookupFrame (Keeps Moves)
open DnsResponderFull (AtName Seats)
open Counted (Bounded)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- Records go in the answer, which began on `start` with `earlier`. Those that name hosts have the TYPEs `kinds`. -/
structure Filling (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (kinds : Finset Nat)
    (earlier : List Dns.RR) (start s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : Prop where
  answer : ∃ answer, earlier <+: answer ∧ AInv MI config held .Answer answer s rp ∧ ∀ x ∈ answer, x.type.val ∈ hostTypes → x.type.val ∈ kinds
  keeps : Keeps MI 0 start s

variable {kinds : Finset Nat} {earlier : List Dns.RR} {start s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

theorem Filling.good (filling : Filling MI config held kinds earlier start s rp) : StoreGood MI config s :=
  let ⟨_, _, inv, _⟩ := filling.answer
  inv.good

/-- The records of zone `z` at the name `n` that a walk `wants` and that name hosts have the TYPEs `kinds`. -/
def HostKinds (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) (n : Dns.Name) (wants : Nat → Prop)
    (kinds : Finset Nat) : Prop :=
  ∀ y ∈ zoneRRs MI s z.val, AtName n wants y → y.type.val ∈ hostTypes → y.type.val ∈ kinds

/-- The record of row `i`, which the walk takes, goes at the end of the answer as `x`. -/
theorem Filling.grow (filling : Filling MI config held kinds earlier start s rp) {answer : List Dns.RR} (grown : earlier <+: answer)
    (types : ∀ x ∈ answer, x.type.val ∈ hostTypes → x.type.val ∈ kinds) {z i : Usize} {n : Dns.Name} {wants : Nat → Prop}
    (hosts : HostKinds MI start z n wants kinds) {row : responder.RecordRow} {inRows : i.val < (recordRows MI s).length} {x y : Dns.RR}
    (cell : Cell MI s z wants n i row true inRows y) (type : x.type = y.type) {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (moves : Moves MI rp.staged.val s rp s' rp') (inv : AInv MI config held .Answer (answer ++ [x]) s' rp') :
    Filling MI config held kinds earlier start s' rp' where
  answer := by
    refine ⟨_, grown.trans (List.prefix_append ..), inv, fun x' mem host => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact types x' mem host
    · obtain rfl := List.mem_singleton.mp mem
      obtain ⟨⟨inRows, zone, rr⟩, taken⟩ := (DnsResponderFull.cell_takes cell).mp rfl
      obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI filling.keeps
      rw [type] at host ⊢
      have same : zoneRRs MI start = zoneRRs MI s := by unfold zoneRRs; rw [rows, octets]
      exact hosts y (same ▸ (mem_zoneRRs MI s _ y).mpr ⟨i.val, inRows, congrArg UScalar.val zone, rr⟩) taken host
  keeps := filling.keeps.trans (moves.keeps.mono (Nat.zero_le _))

theorem Filling.additional_work (hlaw : DnsResponderArena.MemoryLawful MI) (filling : Filling MI config held kinds earlier start s rp) {most : Nat}
    (seats : Seats MI start most) :
    Bounded (Counted.responder.resolve.Server.additional MI s rp) (1810 * (most + 1) + hostWork MI start most kinds.card + 2) := by
  obtain ⟨⟨answer, -, inv, types⟩, keeps⟩ := filling
  obtain ⟨L, rows⟩ := inv.rows
  obtain ⟨noAuthority, -, -⟩ := rows.isOpen
  have all := addresses_work (kinds := kinds) hlaw inv.toInv .All (by simp [rank]) (seats.keeps keeps) rows.built (first := 0#usize)
    (stop := rp.answers) (by rw [noAuthority, List.append_nil, rows.an, inv.answers]) (by rwa [noAuthority, List.append_nil, rows.an])
  rw [hostWork_keeps keeps] at all
  unfold Counted.responder.resolve.Server.additional
  bound_done

end DnsWork
