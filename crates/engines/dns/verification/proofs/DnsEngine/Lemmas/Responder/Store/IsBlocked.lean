import DnsEngine.Lemmas.Responder.Store.Rows1
import DnsEngine.Lemmas.Responder.Store.SameRoom

/-! # A name is blocked when it is at or below one of the names to block -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

theorem is_blocked_iff {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {w : Option Nat} (good : StoreGoodW MI w config s) {x : Slice U8} {a : Usize}
    {n : Dns.Name} {rest : Dns.Bytes} {blocked : Bool} (valid : n.Valid)
    (here : (x.val.drop a.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = n.flat ++ rest)
    (isBlocked : responder.store.Server.is_blocked MI s x a = ok blocked) :
    blocked = true ↔ ∃ m ∈ blockedNames MI s, Dns.Name.AtOrBelow n m := by
  obtain ⟨_, run, clear⟩ := is_blocked_spec MI hlaw good x a n rest valid here
  obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans isBlocked)
  rw [← Bool.not_eq_false, clear]
  simp only [not_forall, not_not, mem_blockedNames MI good]
  exact ⟨fun ⟨row, mem, m, named, below⟩ => ⟨m, ⟨row, mem, named⟩, below⟩, fun ⟨m, ⟨row, mem, named⟩, below⟩ => ⟨row, mem, m, named, below⟩⟩

end DnsResponderStore
