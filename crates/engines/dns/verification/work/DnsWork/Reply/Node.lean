import DnsWork.Reply.Goes
import DnsWork.Reply.Kinds
import DnsWork.Reply.NodeRows
import DnsWork.Scans.FirstAt
import FictionetEngineDnsCounted.responder_resolve_Server_node

/-! # The work of a name that has records -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupExact (StagedName)
open DnsResponderLookupNegative (AInv)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open Counted (Bounded Goes)

set_option autoImplicit false

namespace fictionet_engine_dns.Counted
open _root_.Counted

counted_work responder.resolve.Server.beside_answers
  (named : ∀ stage, MemoryInst.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok stage → DnsWork.Ends stage «at».val 255)
counted_work responder.resolve.Server.answered_type
  (named : ∀ stage, MemoryInst.coreconvertAsRefSelf_StageSliceU8Inst.as_ref self.arenas.stage = ok stage → DnsWork.Ends stage «at».val 255)

end fictionet_engine_dns.Counted

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {answer : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- What a name costs more when it is the last: its records are compared with those of the names before it, and hosts are looked for. -/
noncomputable def lastSteps (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (most : Nat) :
    Nat :=
  s.records_len.val * (2610 * rp.answers.val) + hostWork MI s most (mostKinds rp.qtype rp.any)

/-- The answer before a name: the aliases that led to it. -/
theorem Filling.start (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) (kinds : Finset Nat) :
    Filling MI config held kinds answer s s rp where
  answer := ⟨answer, List.prefix_rfl, inv, fun x mem host => by
    rcases led x mem with type | type <;> simp [type, hostTypes, Dns.RRType.cname] at host⟩
  keeps := .refl MI 0 s

theorem node_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) {z : Usize}
    (isZone : z.val < s.zones_len.val) {at_ : Usize} {n : Dns.Name} (valid : n.Valid) (staged : StagedName MI s rp at_ n) (len : Usize) (all : Bool) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.node MI s rp z at_ len))
      (71_100 * s.records_len.val + 1810 * most + 2800 + if all then lastSteps MI s rp most else 0) := by
  have good := inv.good
  have named stage view := (NameHere.staged valid (staged stage view)).ends
  have rows := rows_copied hlaw good
  have chosen {r c wanted} (answered : (Counted.responder.resolve.Server.answered_type MI s rp z at_).run = ok (r, c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue wanted)) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.node_rows MI s rp z at_ wanted))
        (67_200 * s.records_len.val + 1810 * most + 2721 + if all then lastSteps MI s rp most else 0) := by
    obtain ⟨kinds, few, hosts⟩ := answered_kinds good (DnsResponderLookupExact.answered_type_spec MI hlaw good z at_ n valid staged
      (goes_on more ▸ (Counted.responder.resolve.Server.answered_type.erase ..).mpr ⟨_, answered⟩))
    have turns := node_rows_loop_work hlaw wanted (.start inv led kinds) seats led inv.answers.ge isZone valid staged hosts 0#i32 0#usize le_rfl
        le_rfl
    refine (Bounded.stops all (Bounded.bind_le .tick (fun _ => turns) le_rfl) fun r c run => ?_).mono ?_
    · exact (DnsEffect.Responder.Resolve.Node.to_walk ((Counted.responder.resolve.Server.node_rows.erase ..).mpr ⟨_, run⟩)).not_next
    · have := hostWork_mono (MI := MI) (s := s) most few
      split
      · rw [lastSteps, show (0#usize).val = 0 from rfl, Nat.sub_zero]
        linarith
      · exact Nat.zero_le _
  have found {stage kind c k} (first : (Counted.responder.store.Server.first_at MI s z stage at_ kind).run = ok (some c, k)) : c < s.records_len :=
    DnsResponderLookupFrame.first_at_lt MI s z _ _ _ ((Counted.responder.store.Server.first_at.erase ..).mpr ⟨_, first⟩)
  have short {stage kind c k} (first : (Counted.responder.store.Server.first_at MI s z stage at_ kind).run = ok (some c, k)) row c' :=
    rows.row c row c' (found first)
  unfold Counted.responder.resolve.Server.node
  generalize (if all then lastSteps MI s rp most else 0) = last at chosen ⊢
  ending_done

end DnsWork
