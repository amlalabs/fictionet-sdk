import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsWork.Names.NameEnd
import DnsWork.Reply.Nxdomain
import DnsWork.Reply.Wildcard
import DnsWork.Scans.NameExists
import FictionetEngineDnsCounted.responder_resolve_Server_closest

/-! # The work of the closest encloser

The name of the wildcard is made and looked for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupAbsent (StarStaged)
open DnsResponderLookupNegative (AInv NameIs)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open Counted (Bounded Goes)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {answer : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- What a name without records of its own costs more when it is the last. -/
noncomputable def starSteps (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (most : Nat) :
    Nat :=
  1810 * most + 2720 + hostWork MI s most (mostKinds rp.qtype rp.any)

theorem closest_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) {z : Usize}
    (isZone : z.val < s.zones_len.val) {at_ len : Usize} {n : Dns.Name} (named : NameIs MI s rp at_ len n) {stage : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) {k ancestor : Usize} (up : 0 < k.val)
    (few : k.val ≤ n.length) (skip : zones.skip stage at_ k = ok ancestor) (ask : responder.Ask) (all : Bool) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.closest MI s rp z (at_, len) ancestor ask))
      (71_700 * s.records_len.val + 1796 * s.blocked_len.val + 1600 + if all then starSteps MI s rp most else 0) := by
  have here : NameHere stage at_ n := .staged named.1 (named.2.2 stage view)
  obtain ⟨after, starts⟩ := here.starts
  obtain ⟨_, skipped, ancestorStarts⟩ := skip_spec stage at_ k n after few here.valid.1 starts
  obtain ⟨_, skipped', ancestorHere, ends⟩ := DnsResponderLookupReturns.skip_returns here few
  obtain rfl := DnsEffect.Lib.ok_inj (skip.symm.trans skipped)
  obtain rfl := DnsEffect.Lib.ok_inj (skip.symm.trans skipped')
  have ancestorEnds := ancestorHere.ends
  have valid := (DnsResponderLookupAbsent.valid_star named.1 up few).1
  have size {e c} (nameEnd : (Counted.zones.name_end stage ancestor).run = ok (e, c)) : e.val ≤ ancestor.val + 255 := by
    rw [DnsResponderLookupAbsent.name_end_flat stage _ ancestor e ancestorHere.valid.1 ancestorHere.at_
        ((Counted.zones.name_end.erase ..).mpr ⟨_, nameEnd⟩),
      Dns.Wire.length_flat]
    exact Nat.add_le_add_left ancestorHere.valid.2 _
  have starred {e rest label o s₁ rp₁ o' s₂ rp₂ c c₁ c₂} (nameEnd : (Counted.zones.name_end stage ancestor).run = ok (e, c))
      (less : e - ancestor = ok rest)
      (isLabel : Std.lift DnsEffect.Responder.Resolve.starLabel = ok label)
      (star : (Counted.responder.write.Server.stage MI s rp label 0#usize 2#usize).run = ok ((o, s₁, rp₁), c₁))
      (some : ¬ core.option.Option.is_none o = true)
      (again : (Counted.responder.write.Server.stage_again MI s₁ rp₁ ancestor rest).run = ok ((o', s₂, rp₂), c₂))
      (some' : ¬ core.option.Option.is_none o' = true) :
      StarStaged MI config held answer s rp at_ len n (Dns.wildcardLabel :: n.drop k.val) s₂ rp₂ := by
    obtain rfl := DnsEffect.Lib.ok_inj isLabel
    obtain ⟨_, rfl⟩ := Option.ne_none_iff_exists'.mp (by simpa using some)
    obtain ⟨_, rfl⟩ := Option.ne_none_iff_exists'.mp (by simpa using some')
    exact DnsResponderLookupAbsent.closest_staged MI hlaw inv at_ len n named k.val up few stage view after starts ancestor ancestorStarts
      (.staged view ((Counted.zones.name_end.erase ..).mpr ⟨_, nameEnd⟩) (by have := Counted.uscalar_sub_ok less; scalar_tac)
        ((Counted.responder.write.Server.stage.erase ..).mpr ⟨_, star⟩) ((Counted.responder.write.Server.stage_again.erase ..).mpr ⟨_, again⟩))
  have wild {s₂ rp₂} (star : StarStaged MI config held answer s rp at_ len n (Dns.wildcardLabel :: n.drop k.val) s₂ rp₂) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.wildcard MI s₂ rp₂ z at_ len rp.staged))
        (69_800 * s.records_len.val + 50 + if all then starSteps MI s rp most else 0) := by
    have work := wildcard_work hlaw star.inv led (seats.keeps star.moves.keeps) (by obtain ⟨_, rfl⟩ := star.stage; exact isZone)
        star.named valid star.star all
    obtain ⟨_, rfl⟩ := star.stage
    obtain ⟨_, rfl, -⟩ := star.staged
    exact work
  have none {s₂ rp₂} (star : StarStaged MI config held answer s rp at_ len n (Dns.wildcardLabel :: n.drop k.val) s₂ rp₂) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.nxdomain MI s₂ { rp₂ with staged := rp.staged } z at_ len ask))
        (s.blocked_len.val * 1796 + 910) := by
    have good := star.inv.good
    have work := Counted.responder.resolve.Server.nxdomain.work MI s₂ { rp₂ with staged := rp.staged } (names_end hlaw good) (rows_copied hlaw good)
      (z := z) (by obtain ⟨_, rfl⟩ := star.stage; exact isZone) len ask fun st view => (NameHere.staged named.1 (star.named.2.2 st view)).ends
    obtain ⟨_, rfl⟩ := star.stage
    exact work.ending
  unfold Counted.responder.resolve.Server.closest
  generalize starSteps MI s rp most = last at wild ⊢
  ending_walk
  all_goals try have star := starred (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  all_goals try exact names_end hlaw star.inv.good
  all_goals try exact (NameHere.staged valid (star.star _ (by assumption))).ends
  all_goals try have same := (DnsResponderLookupExact.keeps_rows MI star.moves.keeps).2.2.1
  all_goals clear wild none starred
  all_goals bound_prep
  all_goals scalar_tac

end DnsWork
