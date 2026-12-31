import DnsEngine.Effect.Responder.Resolve.AddOnce
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes

/-! # `add_once` adds a record that the answer section has not

It compares the row with each record of the answer section, and adds it when none is the same RR. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderLookupNoDup

variable {M Z R B O S X : Type}

/-- What `add_once` comes to for the row `d`, which holds the RR `y`: nothing changes, or no record of the answer is `y` and `add` runs. -/
inductive AddsOnce (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (L : Secs) (d : Usize)
    (y : Dns.RR) : core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X → responder.write.Reply → Prop
  | present : AddsOnce MI s rp L d y (.Ok ()) s rp
  | added {data : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (new : ∀ x ∈ L.an, ¬ Dns.SameRR x y)
      (add : responder.resolve.Server.add MI s rp .Answer d .Own = ok (.Ok data, s', rp')) : AddsOnce MI s rp L d y (.Ok ()) s' rp'
  | full {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} (new : ∀ x ∈ L.an, ¬ Dns.SameRR x y)
      (add : responder.resolve.Server.add MI s rp .Answer d .Own = ok (.Err (), s', rp')) : AddsOnce MI s rp L d y (.Err ()) s' rp'

theorem add_once_adds {MI : responder.Memory M Z R B O S X} (law : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {L : Secs} (good : StoreGood MI config s) (built : Built MI s rp L)
    {d : Usize} {row : responder.RecordRow} {y : Dns.RR} (read : responder.store.Server.record MI s d = ok row)
    (rowOk : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) {r : core.result.Result Unit responder.resolve.Full}
    (run : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) : AddsOnce MI s rp L d y r s' rp' := by
  obtain ⟨_, rows, at_⟩ := id built
  have answers := at_.answers_len
  cases (add_once_effect ..).mp run with
  | mk read' walk =>
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    -- the records before the row that the walk looks at are other RRs
    suffices ∀ {n : Usize}, AddOnce.Walk MI s rp d row n r s' rp' →
        (∀ j (inUse : j < L.an.length), j < n.val → ¬ Dns.SameRR L.an[j] y) → AddsOnce MI s rp L d y r s' rp' from
      this walk fun j _ before => absurd before (Nat.not_lt_zero j)
    clear walk run
    intro n walk others
    have all_new {n : Usize} (past : rp.answers.val ≤ n.val) (others : ∀ j (inUse : j < L.an.length), j < n.val → ¬ Dns.SameRR L.an[j] y) :
        ∀ x ∈ L.an, ¬ Dns.SameRR x y := fun x mem => by
      obtain ⟨j, inUse, rfl⟩ := List.getElem_of_mem mem
      exact others j inUse (by omega)
    induction walk with
    | present => exact .present
    | @next n _ _ _ _ _ lt read same step _ ih =>
      refine ih fun j inUse before => ?_
      by_cases here : j = n.val
      · subst here
        obtain ⟨inRows, _, flat⟩ := DnsResponderLookupSets.row_of_secs at_.stage_ref at_.sections_ref built n.val (by omega)
        obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans (DnsResponderFinish.row_spec MI s rows at_.sections_ref n inRows))
        rw [List.getElem_append_left inUse] at flat
        exact DnsResponderLookupSets.same_as_row_false MI law good at_.stage_ref flat rowOk same
      · exact others j inUse (by omega)
    | added past add => exact .added (all_new past others) add
    | full past add => exact .full (all_new past others) add

end DnsResponderLookupNoDup
