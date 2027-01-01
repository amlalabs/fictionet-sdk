import DnsWork.Names.Labels
import DnsWork.Names.Skip
import DnsWork.Reply.Closest
import FictionetEngineDnsCounted.responder_resolve_Server_absent_loop

/-! # The work of a name that does not exist

Each ancestor of the name is compared with the owner of every record. The higher the ancestor, the shorter it is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (AInv NameIs)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open Counted (Bounded Goes uscalar_add_ok)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {answer : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- The steps to look for ancestors among `rows` records when `labels` more can be tried. -/
def ancestorSteps (rows labels : Nat) : Nat := rows * (6 * labels * labels + 396 * labels) + 260 * labels

theorem ancestorSteps_next (rows labels : Nat) :
    ancestorSteps rows labels + (rows * (11 * labels + 401) + 260) ≤ ancestorSteps rows (labels + 1) := by
  unfold ancestorSteps
  nlinarith [Nat.zero_le (rows * labels)]

theorem absent_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) {z : Usize}
    (isZone : z.val < s.zones_len.val) {at_ len : Usize} {n : Dns.Name} (named : NameIs MI s rp at_ len n) (ask : responder.Ask) (all : Bool) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.absent MI s rp z at_ len ask))
      (218_800 * s.records_len.val + 1796 * s.blocked_len.val + 34_900 + if all then starSteps MI s rp most else 0) := by
  have tables := names_end hlaw inv.good
  have rows := rows_copied hlaw inv.good
  have ends stage view := (NameHere.staged named.1 (named.2.2 stage view)).ends
  have none := Counted.responder.resolve.Server.nxdomain.work MI s rp tables rows (z := z) isZone len ask ends |>.ending (p := Goes all)
  have climb {stage : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) {labels : Usize} {c : Nat}
      (count : (Counted.zones.labels stage at_).run = ok (labels, c)) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
        s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch rp z at_ len ask stage
        labels 1#usize))
        (218_766 * s.records_len.val + 1796 * s.blocked_len.val + 34_620 + if all then starSteps MI s rp most else 0) := by
    have here : NameHere stage at_ n := .staged named.1 (named.2.2 stage view)
    have run := (Counted.zones.labels.erase ..).mpr ⟨_, count⟩
    have isLength : labels.val = n.length := by
      obtain ⟨_, run', isLength⟩ := DnsResponderLookupReturns.labels_returns here
      rwa [DnsEffect.Lib.ok_inj (run'.symm.trans run)] at isLength
    have few := labels_le here.ends run
    have closest {k ancestor c} (up : 0 < k.val) (few : k.val ≤ n.length) (skip : (Counted.zones.skip stage at_ k).run = ok (ancestor, c)) :=
      closest_work hlaw inv led seats isZone named view up few ((Counted.zones.skip.erase ..).mpr ⟨_, skip⟩) ask all
    have short {k ancestor c} (few : k.val ≤ n.length) (skip : (Counted.zones.skip stage at_ k).run = ok (ancestor, c)) :
        Ends stage ancestor.val (255 - 2 * k.val) := by
      obtain ⟨_, skipped, above, -⟩ := DnsResponderLookupReturns.skip_returns here few
      obtain rfl := DnsEffect.Lib.ok_inj (((Counted.zones.skip.erase ..).mpr ⟨_, skip⟩).symm.trans skipped)
      obtain ⟨_, starts⟩ := above.starts
      exact ends_of_flat above.valid.1 starts (by have := drop_short here.valid.1 few; have := here.valid.2; omega)
    generalize (if all then starSteps MI s rp _ else 0) = last at closest ⊢
    suffices turns : ∀ tried (k : Usize), 0 < k.val → tried = 128 - k.val →
        Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
          s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections s.scratch rp z at_ len ask stage
          labels k))
          (ancestorSteps s.records_len.val tried + (71_700 * s.records_len.val + 1796 * s.blocked_len.val + 1600 + last)) from
      (turns 127 1#usize (by scalar_tac) rfl).mono (by unfold ancestorSteps; omega)
    intro tried
    induction tried with
    | zero =>
      intro k up is
      have past : ¬ k ≤ labels := by scalar_tac
      rw [Counted.responder.resolve.Server.absent_loop.eq_def, ite_eq_right past]
      ending_done
    | succ tried ih =>
      intro k up is
      by_cases inside : k ≤ labels
      · have go next (step : k + 1#usize = ok next) :=
          have := uscalar_add_ok step
          ih next (by scalar_tac) (by scalar_tac)
        have few : k.val ≤ n.length := by scalar_tac
        have short {ancestor c} := (short (ancestor := ancestor) (c := c) few)
        obtain ⟨each, cost, next⟩ : ∃ each, (765 + 11 * (255 - 2 * k.val)) / 2 + 13 = each ∧
            ancestorSteps s.records_len.val tried + ((s.records_len.val - (0#usize).val) * each + 260) ≤
              ancestorSteps s.records_len.val (tried + 1) :=
          ⟨_, by omega, ancestorSteps_next ..⟩
        rw [Counted.responder.resolve.Server.absent_loop.eq_def, ite_eq_left inside]
        clear ih
        ending_walk
        all_goals try rw [cost]
        all_goals generalize ancestorSteps _ tried = after, ancestorSteps _ (tried + 1) = before at next ⊢
        all_goals clear go closest cost
        all_goals bound_prep
        all_goals scalar_tac
      · rw [Counted.responder.resolve.Server.absent_loop.eq_def, ite_eq_right inside]
        ending_done
  generalize (if all then starSteps MI s rp _ else 0) = last at climb ⊢
  unfold Counted.responder.resolve.Server.absent
  ending_done

end DnsWork
