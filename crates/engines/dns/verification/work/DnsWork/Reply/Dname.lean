import DnsWork.Reply.Node
import FictionetEngineDnsCounted.responder_resolve_Server_dname

/-! # The work of a name below a DNAME record

The DNAME record is compared with the records of the names before, and copied. Then a CNAME record is made. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupExact (StagedName)
open DnsResponderLookupNegative (AInv)
open DnsResponderLookupReturns (NameHere)
open Counted (Bounded)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {answer : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

theorem dname_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {d : Usize} (inUse : d < s.records_len) {at_ : Usize} {n : Dns.Name}
    (valid : n.Valid) (staged : StagedName MI s rp at_ n) (len : Usize) :
    Bounded (Counted.responder.resolve.Server.dname MI s rp d at_ len) (2610 * rp.answers.val + 68_000) := by
  have tables := names_end hlaw inv.good
  have short row c := (rows_copied hlaw inv.good).row d row c inUse
  have aliases n r c (lt : n < rp.answers) (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c)) : IsAlias r.kind :=
    (Filling.start inv led ∅).aliases hlaw led (inv.answers ▸ lt) ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
  have added {r s' rp' c d'} (run : (Counted.responder.resolve.Server.add_once MI s rp rp.answers d).run = ok ((r, s', rp'), c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d')) :
        StoreGood MI config s' ∧ StagedName MI s' rp' at_ n ∧ d < s'.records_len := by
    obtain ⟨-, moves, added⟩ := DnsResponderLookupExact.add_once_ainv MI hlaw inv inv.answers.ge d inUse
      ((Counted.responder.resolve.Server.add_once.erase ..).mpr ⟨_, run⟩)
    obtain ⟨_, _, _, kept⟩ := added (goes_on more)
    exact ⟨kept.elim (·.1.good) (·.good), staged.moves MI hlaw moves, (DnsResponderLookupExact.keeps_rows MI moves.keeps).2.2.1 ▸ inUse⟩
  have named {r s' rp' c d'} (run : (Counted.responder.resolve.Server.add_once MI s rp rp.answers d).run = ok ((r, s', rp'), c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d')) stage view :=
    (NameHere.staged valid ((added run more).2.1 stage view)).ends
  have owner {r s' rp' c d' row c' o c''} (run : (Counted.responder.resolve.Server.add_once MI s rp rp.answers d).run = ok ((r, s', rp'), c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d')) :=
    (names_end hlaw (added run more).1).owner d row c' o c'' (added run more).2.2
  have max : responder.names.NAME_MAX.val = 255 := DnsEffect.Responder.Names.NAME_MAX_val
  have few {r s' rp' c d' stage count c'} (run : (Counted.responder.resolve.Server.add_once MI s rp rp.answers d).run = ok ((r, s', rp'), c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d'))
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok stage)
      (labels : (Counted.zones.labels stage at_).run = ok (count, c')) :
      2 * count.val ≤ 255 := labels_le (named run more stage view) ((Counted.zones.labels.erase ..).mpr ⟨_, labels⟩)
  unfold Counted.responder.resolve.Server.dname
  bound_walk
  all_goals try have few := few (by assumption) (by assumption) (by assumption) (by assumption)
  bound_prep
  all_goals scalar_tac

end DnsWork
