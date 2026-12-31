import DnsEngine.Lemmas.Responder.Lookup.Returns.AddRow
import DnsEngine.Lemmas.Responder.Lookup.Returns.ReplyRows

/-! # `add_once` returns

It compares the row with each of the answer's first records once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsEffect.Responder.Resolve (AddOnce.Walk add_once_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

theorem add_once_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) {before d : Usize} (few : before.val ≤ rp.answers.val) (inUse : d.val < s.records_len.val) :
    ∃ r s' rp', responder.resolve.Server.add_once MI s rp before d = ok (r, s', rp') := by
  obtain ⟨_, _, read, stored⟩ := row_view MI hlaw (inv.good.toW MI none) d inUse
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, at_⟩ := id rows.built
  have ⟨_, _, _, walk⟩ := DnsEffect.Lib.climb (n := before.val)
    (motive := fun n => ∃ r s' rp', AddOnce.Walk MI s rp before d ((recordRows MI s)[d.val]) n r s' rp') (by scalar_tac)
    (fun _ past => by
      obtain ⟨r, _, _, add, -⟩ := add_row_returns hlaw inv .Answer le_rfl inUse (addrRow_low _ (by simp [rank])) .Own [] nofun
      cases r with
      | Err => exact ⟨_, _, _, .full past add⟩
      | Ok => exact ⟨_, _, _, .added past add⟩)
    (fun n next lt succ ⟨_, _, _, rest⟩ => by
      obtain ⟨_, _, read, flat⟩ := reply_row rows.built at_.stage_ref (n := n) (.inl (by omega))
      obtain ⟨same, isSame⟩ := same_as_row_returns hlaw inv.good at_.stage_ref flat stored
      cases same with
      | false => exact ⟨_, _, _, .next lt read isSame succ rest⟩
      | true => exact ⟨_, _, _, .present lt read isSame⟩) 0#usize
  exact ⟨_, _, _, (add_once_effect ..).mpr (.mk read walk)⟩

end DnsResponderLookupReturns
